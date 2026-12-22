module

public import Shufflemath.FiniteDeck.ProjectionTVExclusion
public import Shufflemath.TotalVariation
public import Shufflemath.GSR
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Per-card support-growth lower bound (B1)

This module formalizes the **additive per-card support lower bound** for
human-time optimal shuffling, per
`docs/planning/proof-strategies/2026-12-22-per-card-support-lower-bound.md`.

## Core theorem

**Support growth bound.** After `t` riffle actions (each riffle supported on
a range of at most `cap` positions), the support of one fixed card's
position distribution has cardinality at most `1 + (cap - 1) * t`.

**Minimum riffle count.** Reaching total-variation distance `ε` from uniform
on a deck of size `N` forces at least

`rMin N cap ε = ceil (((1 - ε) * N - 1) / (cap - 1))`

riffle actions, by the TV support-exclusion bound `TV >= 1 - |S|/N`.

**Headline arithmetic (verified below).**
- `rMin 500 50 (1/1000) = rMin 500 50 (1/100) = 11` (so `>= 110` riffles,
  `L >= 330 s` at 3 s/riffle);
- `rMin 1000 50 (1/1000) = rMin 1000 50 (1/100) = 21`;
- `rMin 503 47 (1/1000) = 11`; `rMin 100 50 (1/1000) = 3`, `rMin 100 50 (1/100) = 2`.

## Contents

1. `tv_ge_one_sub_card_ratio` — TV support exclusion (via
   `vectorTV_sum_le_positive_set` / `vectorTV_eq_positive_set`).
2. `PosAction`, `riffCount`, `riffleSupportStep`, `supportTrack` and their
   cardinality bounds.
3. `rMin` with its specification `rMin_le_of_support_bound`.
4. Headline scalar computations by `norm_num`.
5. `participation_double_count` — the abstract double-counting lemma
   `N * rMin <= cap * A` for a card/riffle incidence relation.
6. Kernel-level support-transfer semantics (`IsRangeRiffleKernel`,
   `evolveStep`) that the deck-grammar bridge must instantiate.

The deck-grammar bridge (constructing range-riffle kernels from
`singleRiffleLaw`, composing them along grammar action lists, and closing the
touching-vs-actual-participation gap) is the explicitly scoped next increment.
-/

open Finset
open scoped BigOperators

namespace Shufflemath.FiniteDeck.PerCardSupport

variable {N : Nat}

/-! ## 1. Total-variation support exclusion

For any distribution on `Fin N` and any set `S` containing its support,
`TV(ν, uniform) ≥ 1 - |S|/N`: the signed excess mass on `S` is at most the
positive sum, which equals the TV distance for probability vectors.
-/

/-- **TV support exclusion.** If `S` contains the support of `ν`, then
`1 - |S|/N ≤ TV(ν, uniform)`. Contrapositively (`card_ge_of_tv_le`),
`TV ≤ ε` forces every support-containing set `S` to have `|S| ≥ (1 - ε) * N`. -/
theorem tv_ge_one_sub_card_ratio
    [Nonempty (Fin N)]
    (ν : Dist (Fin N))
    (S : Finset (Fin N))
    (hS : ∀ y : Fin N, y ∉ S → Dist.mass ν y = 0) :
    1 - (S.card : Rat) / (N : Rat) ≤ Dist.tv ν (GSR.uniformDist (Fin N)) := by
  -- The signed excess mass on `S` is at most the positive sum.
  have hpos_sum :
      Finset.sum S (fun x => Dist.mass ν x - Dist.mass (GSR.uniformDist (Fin N)) x)
        ≤ positiveSum (Dist.mass ν) (Dist.mass (GSR.uniformDist (Fin N))) :=
    vectorTV_sum_le_positive_set _ _
      (fun x => Dist.mass_nonneg ν x)
      (fun x => Dist.mass_nonneg (GSR.uniformDist (Fin N)) x)
      (Dist.sum_mass ν)
      (Dist.sum_mass (GSR.uniformDist (Fin N)))
      S
  -- For probability vectors the positive sum is the TV distance.
  have hTV_eq :
      positiveSum (Dist.mass ν) (Dist.mass (GSR.uniformDist (Fin N)))
        = Dist.tv ν (GSR.uniformDist (Fin N)) := by
    rw [Dist.tv]
    symm
    exact vectorTV_eq_positive_set _ _
      (fun x => Dist.mass_nonneg ν x)
      (fun x => Dist.mass_nonneg (GSR.uniformDist (Fin N)) x)
      (Dist.sum_mass ν)
      (Dist.sum_mass (GSR.uniformDist (Fin N)))
  -- The excess mass on `S` is `1 - |S|/N`: `ν` has full mass on `S`, and
  -- uniform contributes `1/N` per point of `S`.
  have hLHS :
      Finset.sum S (fun x => Dist.mass ν x - Dist.mass (GSR.uniformDist (Fin N)) x)
        = 1 - (S.card : Rat) / (N : Rat) := by
    have hν_sum : Finset.sum S (fun x => Dist.mass ν x) = 1 := by
      have hzero : Finset.sum (Finset.univ \ S) (fun x => Dist.mass ν x) = 0 :=
        Finset.sum_eq_zero (fun x hx => hS x (Finset.mem_sdiff.mp hx).2)
      have hsplit : Finset.sum (Finset.univ : Finset (Fin N)) (fun x => Dist.mass ν x)
          = Finset.sum S (fun x => Dist.mass ν x) := by
        have h := Finset.sum_sdiff (Finset.subset_univ S)
          (f := fun x => Dist.mass ν x)
        rw [hzero, zero_add] at h
        exact h.symm
      rw [← hsplit]
      exact Dist.sum_mass ν
    have hU_sum :
        Finset.sum S (fun x => Dist.mass (GSR.uniformDist (Fin N)) x)
          = (S.card : Rat) / (N : Rat) := by
      have hconst : ∀ x : Fin N,
          Dist.mass (GSR.uniformDist (Fin N)) x = (N : Rat)⁻¹ := by
        intro x
        rw [mass_uniformDist]
        simp
      rw [Finset.sum_congr rfl (fun x _ => hconst x), Finset.sum_const,
        nsmul_eq_mul, div_eq_mul_inv]
    rw [Finset.sum_sub_distrib, hν_sum, hU_sum]
  calc
    1 - (S.card : Rat) / (N : Rat)
        = Finset.sum S (fun x => Dist.mass ν x - Dist.mass (GSR.uniformDist (Fin N)) x) := by
          rw [hLHS]
    _ ≤ positiveSum (Dist.mass ν) (Dist.mass (GSR.uniformDist (Fin N))) := hpos_sum
    _ = Dist.tv ν (GSR.uniformDist (Fin N)) := hTV_eq

/-- **TV support exclusion, contrapositive form.** If `TV(ν, uniform) ≤ ε`
and `S` contains the support of `ν`, then `(1 - ε) * N ≤ |S|`. -/
theorem card_ge_of_tv_le
    [Nonempty (Fin N)]
    (ν : Dist (Fin N))
    (S : Finset (Fin N))
    (hS : ∀ y : Fin N, y ∉ S → Dist.mass ν y = 0)
    {ε : Rat}
    (htv : Dist.tv ν (GSR.uniformDist (Fin N)) ≤ ε) :
    (1 - ε) * (N : Rat) ≤ (S.card : Rat) := by
  have h1 : 1 - (S.card : Rat) / (N : Rat) ≤ ε :=
    le_trans (tv_ge_one_sub_card_ratio ν S hS) htv
  have hN0 : (0 : Rat) < (N : Rat) := by
    have hpos : 0 < Fintype.card (Fin N) := Fintype.card_pos
    rw [Fintype.card_fin] at hpos
    exact_mod_cast hpos
  have h2 : (N : Rat) - (S.card : Rat) ≤ ε * (N : Rat) := by
    have hN0' : (N : Rat) ≠ 0 := ne_of_gt hN0
    calc
      (N : Rat) - (S.card : Rat)
          = (N : Rat) * (1 - (S.card : Rat) / (N : Rat)) := by
            field_simp
      _ ≤ (N : Rat) * ε :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε * (N : Rat) := by ring
  nlinarith

/-! ## 2. Position actions and riffle-count tracking -/

/-- A position-level action: a deterministic permutation of positions, or a
riffle specified by its (contiguous) range of positions. -/
inductive PosAction (N : Nat) where
  /-- A deterministic permutation of positions (cut, stack, move: a position
  permutation of the deck). -/
  | det (σ : Equiv.Perm (Fin N))
  /-- A riffle supported on a range of positions. -/
  | riff (R : Finset (Fin N))
  deriving DecidableEq

/-- Number of riffle actions in a list of position actions. -/
def riffCount : List (PosAction N) → Nat
  | [] => 0
  | PosAction.det _ :: rest => riffCount rest
  | PosAction.riff _ :: rest => 1 + riffCount rest

@[simp] theorem riffCount_nil : riffCount ([] : List (PosAction N)) = 0 := rfl
@[simp] theorem riffCount_det (σ : Equiv.Perm (Fin N)) (rest : List (PosAction N)) :
    riffCount (PosAction.det σ :: rest) = riffCount rest := rfl
@[simp] theorem riffCount_riff (R : Finset (Fin N)) (rest : List (PosAction N)) :
    riffCount (PosAction.riff R :: rest) = 1 + riffCount rest := rfl

/-! ## 3. Support-track combinatorics -/

/-- The support step of one riffle: if the current support `S` meets the riff
range `R`, the new support is contained in `R ∪ (S \ R)`; if disjoint, it is
unchanged. (`support_subset_riffleSupportStep_evolveStep` below shows this is
exactly the transfer rule of any range-riffle kernel with the deterministic
zero pattern.) -/
def riffleSupportStep (S R : Finset (Fin N)) : Finset (Fin N) :=
  if (S ∩ R).Nonempty then R ∪ (S \ R) else S

/-- Track a support set through a list of position actions: deterministic
actions act by permutation, riffles by `riffleSupportStep`. -/
def supportTrack : List (PosAction N) → Finset (Fin N) → Finset (Fin N)
  | [], S => S
  | PosAction.det σ :: rest, S => supportTrack rest (image (σ : Fin N → Fin N) S)
  | PosAction.riff R :: rest, S => supportTrack rest (riffleSupportStep S R)

@[simp] theorem supportTrack_nil (S : Finset (Fin N)) :
    supportTrack ([] : List (PosAction N)) S = S := rfl
@[simp] theorem supportTrack_det (σ : Equiv.Perm (Fin N)) (rest : List (PosAction N))
    (S : Finset (Fin N)) :
    supportTrack (PosAction.det σ :: rest) S
      = supportTrack rest (image (σ : Fin N → Fin N) S) := rfl
@[simp] theorem supportTrack_riff (R : Finset (Fin N)) (rest : List (PosAction N))
    (S : Finset (Fin N)) :
    supportTrack (PosAction.riff R :: rest) S
      = supportTrack rest (riffleSupportStep S R) := rfl

/-- **One riffle grows the support by at most `cap - 1`.** If the riff range
`R` has `|R| ≤ cap` and `cap ≥ 1`, then `|riffleSupportStep S R| ≤ |S| + (cap - 1)`.
Touching case: `|R ∪ (S \ R)| ≤ |R| + |S| - |S ∩ R| ≤ cap + |S| - 1`.
Disjoint case: unchanged. -/
theorem riffleSupportStep_card_le
    (S R : Finset (Fin N)) (cap : Nat)
    (hcap : 1 ≤ cap)
    (hR : R.card ≤ cap) :
    (riffleSupportStep S R).card ≤ S.card + (cap - 1) := by
  by_cases htouch : (S ∩ R).Nonempty
  · have hstep : riffleSupportStep S R = R ∪ (S \ R) := ite_eq_left htouch
    rw [hstep]
    have hRS : (R ∩ S).Nonempty := by
      obtain ⟨x, hx⟩ := htouch
      have hx' : x ∈ S ∧ x ∈ R := Finset.mem_inter.mp hx
      exact ⟨x, Finset.mem_inter.mpr ⟨hx'.2, hx'.1⟩⟩
    calc
      (R ∪ (S \ R)).card ≤ R.card + (S \ R).card := Finset.card_union_le _ _
      _ = R.card + (S.card - (R ∩ S).card) := by rw [Finset.card_sdiff]
      _ ≤ cap + (S.card - (R ∩ S).card) := Nat.add_le_add_right hR _
      _ ≤ S.card + (cap - 1) := by
          have h1 : 1 ≤ (R ∩ S).card := Finset.one_le_card.mpr hRS
          have h2 : (R ∩ S).card ≤ S.card :=
            Finset.card_le_card (Finset.inter_subset_right : R ∩ S ⊆ S)
          omega
  · have hstep : riffleSupportStep S R = S := ite_eq_right htouch
    rw [hstep]
    exact Nat.le_add_right _ _

/-- **Support-track growth bound.** A track of `acts` starting from `S`, where
every riffle action has range of size at most `cap` (`cap ≥ 1`), ends with
cardinality at most `|S| + (cap - 1) * riffCount acts`. -/
theorem supportTrack_card_le
    (cap : Nat) :
    ∀ (acts : List (PosAction N)) (S : Finset (Fin N)),
      (∀ a ∈ acts, ∀ R : Finset (Fin N), a = PosAction.riff R → R.card ≤ cap) →
      1 ≤ cap →
      (supportTrack acts S).card ≤ S.card + (cap - 1) * riffCount acts := by
  intro acts
  induction acts with
  | nil =>
      intro S _ hcap
      simp
  | cons a rest ih =>
      intro S hR hcap
      cases a with
      | det σ =>
          have hIH := ih (image (σ : Fin N → Fin N) S)
            (fun b hb R hbeq => hR b (List.mem_cons_of_mem _ hb) R hbeq) hcap
          have himage : (image (σ : Fin N → Fin N) S).card = S.card :=
            Finset.card_image_of_injective S σ.injective
          rw [himage] at hIH
          simpa using hIH
      | riff R =>
          have hRIFF : R.card ≤ cap :=
            hR (PosAction.riff R)
              (by simp : PosAction.riff R ∈ (PosAction.riff R :: rest)) R rfl
          have hstep_card : (riffleSupportStep S R).card ≤ S.card + (cap - 1) :=
            riffleSupportStep_card_le S R cap hcap hRIFF
          have hIH := ih (riffleSupportStep S R)
            (fun b hb R' hbeq => hR b (List.mem_cons_of_mem _ hb) R' hbeq) hcap
          calc
            (supportTrack (PosAction.riff R :: rest) S).card
                = (supportTrack rest (riffleSupportStep S R)).card := rfl
            _ ≤ (riffleSupportStep S R).card + (cap - 1) * riffCount rest := hIH
            _ ≤ (S.card + (cap - 1)) + (cap - 1) * riffCount rest :=
                Nat.add_le_add_right hstep_card _
            _ = S.card + (cap - 1) * (1 + riffCount rest) := by ring

/-! ## 4. Minimum riffle count -/

/-- **Minimum riffle count.** `rMin N cap ε` is the ceiling of
`((1 - ε) * N - 1) / (cap - 1)`: the least number of `≤ cap`-range riffle
actions whose support growth `1 + (cap - 1) * t` can cover the target
`(1 - ε) * N` positions forced by TV `≤ ε`. -/
def rMin (N cap : Nat) (ε : Rat) : Nat :=
  Int.toNat ⌈((1 - ε) * (N : Rat) - 1) / ((cap : Rat) - 1)⌉

/-- **`rMin` specification.** If `1 + (cap - 1) * t ≥ (1 - ε) * N` (the
support-growth bound reaching the TV target after `t` riffles), then
`rMin N cap ε ≤ t`. -/
theorem rMin_le_of_support_bound
    (N cap : Nat)
    (ε : Rat)
    (t : Nat)
    (hcap : 2 ≤ cap)
    (htarget : 1 + (cap - 1 : Rat) * (t : Rat) ≥ (1 - ε) * (N : Rat)) :
    rMin N cap ε ≤ t := by
  unfold rMin
  have hceil : ⌈((1 - ε) * (N : Rat) - 1) / ((cap : Rat) - 1)⌉ ≤ (t : Int) := by
    rw [Int.ceil_le]
    have hcap_pos : (0 : Rat) < (cap : Rat) - 1 := by
      have : (2 : Rat) ≤ (cap : Rat) := by exact_mod_cast hcap
      linarith
    have hdiv : ((1 - ε) * (N : Rat) - 1) / ((cap : Rat) - 1) ≤ (t : Rat) := by
      rw [div_le_iff₀ hcap_pos]
      linarith
    exact_mod_cast hdiv
  omega

/-- **Combined support/riffle-count bound.** If a track of `acts` starting
from a singleton reaches a set of cardinality `≥ (1 - ε) * N` (as TV `≤ ε`
forces), then it contains at least `rMin N cap ε` riffle actions. -/
theorem rMin_le_riffCount_of_card
    (cap : Nat) (acts : List (PosAction N)) (ε : Rat)
    (hR : ∀ a ∈ acts, ∀ R : Finset (Fin N), a = PosAction.riff R → R.card ≤ cap)
    (hcap : 2 ≤ cap)
    {S : Finset (Fin N)}
    (htarget : (1 - ε) * (N : Rat) ≤ (supportTrack acts S).card)
    (hS : S.card = 1) :
    rMin N cap ε ≤ riffCount acts := by
  have h1 : (supportTrack acts S).card
      ≤ S.card + (cap - 1) * riffCount acts :=
    supportTrack_card_le cap acts S hR (by omega)
  have hcast : ((S.card + (cap - 1) * riffCount acts : Nat) : Rat)
      = (S.card : Rat) + ((cap : Rat) - 1) * (riffCount acts : Rat) := by
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ cap)]
    norm_num
  have h2 : (1 - ε) * (N : Rat)
      ≤ (1 : Rat) + ((cap : Rat) - 1) * (riffCount acts : Rat) := by
    calc
      (1 - ε) * (N : Rat) ≤ (supportTrack acts S).card := htarget
      _ ≤ ((S.card + (cap - 1) * riffCount acts : Nat) : Rat) := by
          exact_mod_cast h1
      _ = (S.card : Rat) + ((cap : Rat) - 1) * (riffCount acts : Rat) := hcast
      _ = (1 : Rat) + ((cap : Rat) - 1) * (riffCount acts : Rat) := by rw [hS]; norm_num
  exact rMin_le_of_support_bound N cap ε (riffCount acts) hcap h2

/-! ## 5. Headline arithmetic -/

theorem rMin_500_50_eps1000 : rMin 500 50 (1/1000) = 11 := by norm_num [rMin]
theorem rMin_500_50_eps100 : rMin 500 50 (1/100) = 11 := by norm_num [rMin]
theorem rMin_1000_50_eps1000 : rMin 1000 50 (1/1000) = 21 := by norm_num [rMin]
theorem rMin_1000_50_eps100 : rMin 1000 50 (1/100) = 21 := by norm_num [rMin]
theorem rMin_503_47_eps1000 : rMin 503 47 (1/1000) = 11 := by norm_num [rMin]
theorem rMin_503_47_eps100 : rMin 503 47 (1/100) = 11 := by norm_num [rMin]
theorem rMin_100_50_eps1000 : rMin 100 50 (1/1000) = 3 := by norm_num [rMin]
theorem rMin_100_50_eps100 : rMin 100 50 (1/100) = 2 := by norm_num [rMin]

/-- Riffle-count consequences of the headline `rMin` values: the participation
count `N * rMin / cap` at the headline sizes. -/
theorem riffles_500_eps1000 : 500 * rMin 500 50 (1/1000) / 50 = 110 := by
  norm_num [rMin_500_50_eps1000]
theorem riffles_1000_eps1000 : 1000 * rMin 1000 50 (1/1000) / 50 = 420 := by
  norm_num [rMin_1000_50_eps1000]

/-! ## 6. Participation double-counting

Abstract incidence counting: if every card meets at least `rMin` riffles and
every riffle meets at most `cap` cards, then `N * rMin ≤ cap * A`. This is
the exact double-counting identity underlying the participation step
`A ≥ N * rMin / cap` of the lower bound (the bridge from the per-card
support bound to actual riffle participation is the scoped next increment).
-/

/-- **Participation double-counting.** For a decidable card/riff incidence
`inc : Fin N → Fin A → Prop` with every riffle meeting at most `cap` cards
and every card meeting at least `rMin` riffles, `N * rMin ≤ cap * A`. -/
theorem participation_double_count
    (N cap rMin A : Nat)
    (inc : Fin N → Fin A → Prop)
    [DecidableRel inc]
    (hcard : ∀ j : Fin A, (univ.filter (fun c : Fin N => inc c j)).card ≤ cap)
    (hpart : ∀ c : Fin N, rMin ≤ (univ.filter (fun j : Fin A => inc c j)).card) :
    N * rMin ≤ cap * A := by
  have hcard_eq : ∀ (c : Fin N), (univ.filter (fun j : Fin A => inc c j)).card
      = ∑ j : Fin A, if inc c j then (1 : Nat) else 0 := fun c => by
    have h := Finset.natCast_card_filter (fun j : Fin A => inc c j)
      (Finset.univ : Finset (Fin A)) (R := Nat)
    exact_mod_cast h
  have hcard_eq' : ∀ (j : Fin A), (univ.filter (fun c : Fin N => inc c j)).card
      = ∑ c : Fin N, if inc c j then (1 : Nat) else 0 := fun j => by
    have h := Finset.natCast_card_filter (fun c : Fin N => inc c j)
      (Finset.univ : Finset (Fin N)) (R := Nat)
    exact_mod_cast h
  have hid : ∑ c : Fin N, (univ.filter (fun j : Fin A => inc c j)).card
      = ∑ j : Fin A, (univ.filter (fun c : Fin N => inc c j)).card := by
    simp only [hcard_eq, hcard_eq']
    exact Finset.sum_comm
  calc
    N * rMin = ∑ c : Fin N, rMin := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact_mod_cast rfl
    _ ≤ ∑ c : Fin N, (univ.filter (fun j : Fin A => inc c j)).card :=
        Finset.sum_le_sum (fun c _ => hpart c)
    _ = ∑ j : Fin A, (univ.filter (fun c : Fin N => inc c j)).card := hid
    _ ≤ ∑ _j : Fin A, cap := Finset.sum_le_sum (fun j _ => hcard j)
    _ = cap * A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.mul_comm]
        exact_mod_cast rfl

/-! ## 7. Kernel-level support transfer (zero-pattern semantics)

The support-track bound above is combinatorial. This section states the exact
bridge semantics: a position kernel with the range-riffle zero pattern
(mass can only move within the riff range, or stay put outside it) transfers
support along `riffleSupportStep`, and a permutation kernel transfers support
along the permuted set. These are the transfer rules the deck-grammar bridge
must instantiate from `singleRiffleLaw`-based range-riffle kernels.
-/

/-- The deterministic zero pattern of a range-riffle position kernel: mass at
`x` can reach `y` only if `y` is in the riff range `R`, or `y = x` (the card
is untouched). -/
def IsRangeRiffleKernel (K : Matrix (Fin N) (Fin N) Rat) (R : Finset (Fin N)) : Prop :=
  ∀ x y : Fin N, K x y ≠ 0 → (x ∈ R ∧ y ∈ R) ∨ (x ∉ R ∧ y = x)

/-- One step of mass evolution under a position kernel. -/
def evolveStep (K : Matrix (Fin N) (Fin N) Rat) (v : Fin N → Rat) : Fin N → Rat :=
  fun y => ∑ x : Fin N, v x * K x y

/-- **Permutation step transfers support.** If `v` is supported on `S`, then
`evolveStep` of the permutation matrix of `σ` is supported on `σ '' S`. -/
theorem support_subset_image_evolveStep
    (σ : Equiv.Perm (Fin N)) (v : Fin N → Rat) (S : Finset (Fin N))
    (hv : ∀ y : Fin N, y ∉ S → v y = 0) :
    ∀ y : Fin N, y ∉ image (σ : Fin N → Fin N) S →
      evolveStep (fun x y => if σ x = y then (1 : Rat) else 0) v y = 0 := by
  intro y hy
  apply Finset.sum_eq_zero
  intro x _
  by_cases h : σ x = y
  · have hxS : x ∉ S := by
      intro hxS
      exact hy (Finset.mem_image.mpr ⟨x, hxS, h⟩)
    have hvx : v x = 0 := hv x hxS
    simp [h, hvx]
  · simp [h]

/-- **Riffle step transfers support.** If `v` is supported on `S` and `K` has
the range-riffle zero pattern on `R`, then `evolveStep K v` is supported on
`riffleSupportStep S R`. -/
theorem support_subset_riffleSupportStep_evolveStep
    (K : Matrix (Fin N) (Fin N) Rat) (R : Finset (Fin N))
    (hK : IsRangeRiffleKernel K R)
    (v : Fin N → Rat) (S : Finset (Fin N))
    (hv : ∀ y : Fin N, y ∉ S → v y = 0) :
    ∀ y : Fin N, y ∉ riffleSupportStep S R → evolveStep K v y = 0 := by
  intro y hy
  by_cases htouch : (S ∩ R).Nonempty
  · have hstep : riffleSupportStep S R = R ∪ (S \ R) := ite_eq_left htouch
    rw [hstep] at hy
    apply Finset.sum_eq_zero
    intro x _
    by_cases hvx : v x = 0
    · simp [hvx]
    · by_cases hKxy : K x y = 0
      · simp [hKxy]
      · have hxS : x ∈ S := by
          by_contra hxS
          exact hvx (hv x hxS)
        rcases hK x y hKxy with ⟨hxR, hyR⟩ | ⟨hxRn, hxy⟩
        · exact False.elim (hy (Finset.mem_union.mpr (Or.inl hyR)))
        · have hyS : y ∈ S := by rw [hxy]; exact hxS
          have hyRn : y ∉ R := by rw [hxy]; exact hxRn
          exact False.elim
            (hy (Finset.mem_union.mpr
              (Or.inr (Finset.mem_sdiff.mpr ⟨hyS, hyRn⟩))))
  · have hstep : riffleSupportStep S R = S := ite_eq_right htouch
    rw [hstep] at hy
    apply Finset.sum_eq_zero
    intro x _
    by_cases hvx : v x = 0
    · simp [hvx]
    · by_cases hKxy : K x y = 0
      · simp [hKxy]
      · have hxS : x ∈ S := by
          by_contra hxS
          exact hvx (hv x hxS)
        rcases hK x y hKxy with ⟨hxR, _⟩ | ⟨_, hxy⟩
        · exact False.elim (htouch ⟨x, Finset.mem_inter.mpr ⟨hxS, hxR⟩⟩)
        · exact False.elim (hy (by rw [hxy]; exact hxS))

end Shufflemath.FiniteDeck.PerCardSupport

end