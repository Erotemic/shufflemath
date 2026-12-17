module

public import Shufflemath.FiniteDeck.ActionConvolution
public import Shufflemath.FiniteDeck.SingleRiffleMarginal
public import Shufflemath.FiniteDeck.WordRiffleEuler
public import Mathlib.Tactic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Position-transition kernels of random deck permutations

For a distribution `μ` on `Equiv.Perm α`, the position kernel `posMatrix μ` is
the `α × α` rational matrix

`posMatrix μ x y = Dist.mass (μ.map (fun σ => σ x)) y`,

the probability that a card starting at position `x` finishes at position `y`
when the deck is shuffled by `μ`. The representation has `N²` entries, not
`N!`: it is the exact projection of the permutation law onto single-card
position marginals, and it scales structurally to arbitrary deck sizes without
enumerating permutations.

**Composition law.** For the repo convolution `convOf μ ν` (the law of `a * b`
with `a ~ μ` and `b ~ ν` independent; in the repo's `act` convention
`act p d = p.trans d`, the `μ`-sample acts on the deck first),

`posMatrix (convOf μ ν) = posMatrix ν * posMatrix μ`

(Mathlib matrix product, `(M * N) x y = ∑ w, M x w * N w y`). The order
reversal comes from the group element `a * b` acting on positions as
`x ↦ a (b x)`: as a forward position map the right factor `b` (sampled from
`ν`) applies first, then the left factor `a` (sampled from `μ`). Reading the
matrix product left to right, this is "ν's kernel first, then μ's kernel."
For i.i.d. iteration (`convOfPow W t`, `powConv W t`) the factor order is
irrelevant and the kernel iterates as `posMatrix W ^ t`.

**Contents.**
- `posMatrix_row_sum`: every row sums to 1 (a stochastic matrix).
- `posMatrix_convOf` / `posMatrix_conv`: the composition law.
- `posMatrix_convOfPow`: t-fold iteration `posMatrix (convOfPow W t) = posMatrix W ^ t`.
- `posMatrix_pointMass`: deterministic operations (cuts, routing, transfers,
  recombinations, modeled as point masses on permutations) act as 0-1 matrices.
- `posMatrix_of_forall_mass_fixes`: support-localization lemma — if every
  permutation in the support of `μ` fixes all positions outside `S` and
  `x ∉ S`, the kernel row is the identity at `x`; the structural seed for
  embedded local shuffles (riffles acting within a block of positions).
- `posMatrix_singleRiffleLaw`: the single-riffle closed form, inherited from
  `singleRiffleLaw_singleCard_position_marginal`.
- `posMatrix_powConv_singleRiffleLaw`: repeated riffles as a COROLLARY of the
  general composition theorem, not isolated machinery:
  `posMatrix (powConv (singleRiffleLaw s) t) = posMatrix (singleRiffleLaw s) ^ t`.
- `posMatrix_gsrPermutationLaw_pow`: production-protocol correspondence — via
  `powConv_singleRiffleLaw_eq_gsrPermutationLaw`, the position kernel of
  `PermutationLaw.gsrPermutationLaw s (2^t)` (the exact t-pass riffle law)
  equals `M ^ t` for `M` the single-riffle closed-form kernel.

**Limitation (by design).** Single-card marginals cannot detect full-deck
mixing: a cyclic rotation has uniform position marginals but total variation
distance `1 - 1/(N-1)!` from uniform. This kernel is the base layer of the
projection hierarchy (planner roadmap increment 1): it supplies necessary
conditions and candidate exclusions for the human-time lower-bound program,
not a complete mixing certificate.
-/

open Finset
open scoped BigOperators

namespace Shufflemath.FiniteDeck

variable {α : Type*}

noncomputable def posMatrix (μ : Dist (Equiv.Perm α)) : Matrix α α Rat :=
  fun x y => Dist.mass (μ.map (fun σ => σ x)) y

theorem posMatrix_row_sum [Fintype α] (μ : Dist (Equiv.Perm α)) (x : α) :
    ∑ y : α, posMatrix μ x y = 1 := by
  simp only [posMatrix]; exact Dist.sum_mass _

theorem posMatrix_perm_mul_apply (f g : Equiv.Perm α) (x : α) :
    (f * g) x = f (g x) := rfl

theorem posMatrix_fubini [Fintype α] [DecidableEq α]
    (μ ν : Dist (Equiv.Perm α)) (x y : α) :
    (∑ a : Equiv.Perm α, ∑ b : Equiv.Perm α,
        if a (b x) = y then Dist.mass μ a * Dist.mass ν b else 0)
    = ∑ w : α, (∑ b : Equiv.Perm α, if b x = w then Dist.mass ν b else 0)
        * (∑ a : Equiv.Perm α, if a w = y then Dist.mass μ a else 0) := by
  have ht1 : ∀ a b : Equiv.Perm α,
      (if a (b x) = y then Dist.mass μ a * Dist.mass ν b else 0)
      = (if a (b x) = y then Dist.mass μ a else 0) * Dist.mass ν b := by
    intro a b
    by_cases h : a (b x) = y <;> simp [h]
  have ht2 : ∀ b : Equiv.Perm α,
      (∑ a : Equiv.Perm α, if a (b x) = y then Dist.mass μ a else 0)
      = ∑ w : α, if w = b x
          then (∑ a : Equiv.Perm α, if a w = y then Dist.mass μ a else 0) else 0 := by
    intro b
    rw [Finset.sum_eq_single (b x)]
    · simp
    · intro w _ hw
      simp [hw]
    · intro hneg
      exact absurd (Finset.mem_univ (b x)) hneg
  calc (∑ a : Equiv.Perm α, ∑ b : Equiv.Perm α,
        if a (b x) = y then Dist.mass μ a * Dist.mass ν b else 0)
      = ∑ a : Equiv.Perm α, ∑ b : Equiv.Perm α,
        (if a (b x) = y then Dist.mass μ a else 0) * Dist.mass ν b := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        refine Finset.sum_congr rfl (fun b _ => ?_)
        exact ht1 a b
    _ = ∑ b : Equiv.Perm α, ∑ a : Equiv.Perm α,
        (if a (b x) = y then Dist.mass μ a else 0) * Dist.mass ν b := Finset.sum_comm
    _ = ∑ b : Equiv.Perm α, ∑ a : Equiv.Perm α,
        Dist.mass ν b * (if a (b x) = y then Dist.mass μ a else 0) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        refine Finset.sum_congr rfl (fun a _ => ?_)
        ring
    _ = ∑ b : Equiv.Perm α,
        Dist.mass ν b * ∑ a : Equiv.Perm α, (if a (b x) = y then Dist.mass μ a else 0) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [← Finset.mul_sum]
    _ = ∑ b : Equiv.Perm α,
        Dist.mass ν b * ∑ w : α, if w = b x
          then (∑ a : Equiv.Perm α, if a w = y then Dist.mass μ a else 0) else 0 := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [ht2 b]
    _ = ∑ b : Equiv.Perm α, ∑ w : α,
        Dist.mass ν b * if w = b x
          then (∑ a : Equiv.Perm α, if a w = y then Dist.mass μ a else 0) else 0 := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ w : α, ∑ b : Equiv.Perm α,
        Dist.mass ν b * if w = b x
          then (∑ a : Equiv.Perm α, if a w = y then Dist.mass μ a else 0) else 0 :=
        Finset.sum_comm
    _ = ∑ w : α, ∑ b : Equiv.Perm α,
        (∑ a : Equiv.Perm α, if a w = y then Dist.mass μ a else 0)
        * if w = b x then Dist.mass ν b else 0 := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        refine Finset.sum_congr rfl (fun b _ => ?_)
        by_cases h : w = b x
        · simp [h]
          ring
        · simp [h]
    _ = ∑ w : α, (∑ a : Equiv.Perm α, if a w = y then Dist.mass μ a else 0)
        * ∑ b : Equiv.Perm α, if w = b x then Dist.mass ν b else 0 := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [← Finset.mul_sum]
    _ = ∑ w : α, (∑ b : Equiv.Perm α, if w = b x then Dist.mass ν b else 0)
        * (∑ a : Equiv.Perm α, if a w = y then Dist.mass μ a else 0) := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        ring
    _ = ∑ w : α, (∑ b : Equiv.Perm α, if b x = w then Dist.mass ν b else 0)
        * (∑ a : Equiv.Perm α, if a w = y then Dist.mass μ a else 0) := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        congr 1
        refine Finset.sum_congr rfl (fun b _ => ?_)
        by_cases h : w = b x
        · simp [h]
        · have h' : ¬(b x = w) := fun hh => h hh.symm
          simp [h, h']

theorem posMatrix_convOf [Fintype α] [DecidableEq α]
    (μ ν : Dist (Equiv.Perm α)) :
    posMatrix (convOf μ ν) = posMatrix ν * posMatrix μ := by
  ext x y
  rw [Matrix.mul_apply]
  have h1 : posMatrix (convOf μ ν) x y
      = ∑ z : Equiv.Perm α × Equiv.Perm α,
          if z.1 (z.2 x) = y then Dist.mass μ z.1 * Dist.mass ν z.2 else 0 := by
    simp only [posMatrix, convOf, Convexity.StdSimplex.map_map,
      Dist.map_mass_eq_univ_fiber, posMatrix_perm_mul_apply]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hmass : Dist.mass (distProductFinsupp μ ν) z
        = Dist.mass μ z.1 * Dist.mass ν z.2 := distProductFinsupp_mass μ ν z.1 z.2
    by_cases h : z.1 (z.2 x) = y <;> simp [h, hmass]
  have h2 : (∑ z : Equiv.Perm α × Equiv.Perm α,
        if z.1 (z.2 x) = y then Dist.mass μ z.1 * Dist.mass ν z.2 else 0)
      = ∑ a : Equiv.Perm α, ∑ b : Equiv.Perm α,
          if a (b x) = y then Dist.mass μ a * Dist.mass ν b else 0 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [h1, h2, posMatrix_fubini μ ν x y]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  congr 1
  · simp only [posMatrix, Dist.map_mass_eq_univ_fiber]
  · simp only [posMatrix, Dist.map_mass_eq_univ_fiber]

theorem posMatrix_conv {N : Nat} (μ ν : Dist (Deck N)) :
    posMatrix (conv μ ν) = posMatrix ν * posMatrix μ := posMatrix_convOf μ ν

theorem posMatrix_pointMass_one [DecidableEq α] :
    posMatrix (Dist.pointMass (1 : Equiv.Perm α)) = 1 := by
  have h1e : (1 : Equiv.Perm α) = Equiv.refl α := rfl
  rw [h1e]
  ext x y
  have hm : posMatrix (Dist.pointMass (Equiv.refl α)) x y = if y = x then (1 : Rat) else 0 := by
    simp only [posMatrix, pointMassMap, Dist.mass_pointMass, Equiv.refl_apply]
  rw [hm, Matrix.one_apply]
  by_cases h : x = y
  · simp [h]
  · have h' : ¬(y = x) := fun hh => h hh.symm
    simp [h, h']

theorem posMatrix_convOfPow [Fintype α] [DecidableEq α]
    (W : Dist (Equiv.Perm α)) (t : Nat) :
    posMatrix (convOfPow W t) = posMatrix W ^ t := by
  induction t with
  | zero =>
    have h0 : convOfPow W 0 = Dist.pointMass (1 : Equiv.Perm α) := rfl
    rw [h0, posMatrix_pointMass_one, pow_zero]
  | succ t ih =>
    have h1 : convOfPow W (t + 1) = convOf (convOfPow W t) W := rfl
    rw [h1, posMatrix_convOf, ih, pow_succ']

theorem posMatrix_pointMass [DecidableEq α] (σ : Equiv.Perm α) (x y : α) :
    posMatrix (Dist.pointMass σ) x y = if σ x = y then 1 else 0 := by
  simp only [posMatrix, pointMassMap, Dist.mass_pointMass]
  by_cases h : σ x = y
  · simp [h]
  · have h' : ¬(y = σ x) := fun hh => h hh.symm
    simp [h, h']

theorem posMatrix_of_forall_mass_fixes [Fintype α] [DecidableEq α]
    {μ : Dist (Equiv.Perm α)} {S : Finset α}
    (hfix : ∀ σ : Equiv.Perm α, Dist.mass μ σ ≠ 0 → ∀ a : α, a ∉ S → σ a = a)
    {x : α} (hx : x ∉ S) (y : α) :
    posMatrix μ x y = if y = x then 1 else 0 := by
  have hzero : ∀ z : α, z ≠ x → posMatrix μ x z = 0 := by
    intro z hz
    simp only [posMatrix, Dist.map_mass_eq_univ_fiber]
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    by_cases h : σ x = z
    · by_cases hm : Dist.mass μ σ = 0
      · simp [h, hm]
      · exfalso
        exact hz ((hfix σ hm x hx).symm.trans h).symm
    · simp [h]
  by_cases hy : y = x
  · rw [hy]
    have hrow : ∑ z : α, posMatrix μ x z = 1 := posMatrix_row_sum μ x
    rw [Finset.sum_eq_single x (fun z _ hz => hzero z hz)
      (fun hneg => absurd (Finset.mem_univ x) hneg)] at hrow
    have hite : (if x = x then (1 : Rat) else 0) = 1 := by simp
    rw [hite]
    exact hrow
  · simp [hy]
    exact hzero y hy

theorem posMatrix_singleRiffleLaw (s : Nat) (x y : Fin s) :
    posMatrix (singleRiffleLaw s) x y
      = (Nat.choose x.val y.val : Rat) / 2 ^ (x.val + 1)
        + (Nat.choose (s - 1 - x.val) (s - 1 - y.val) : Rat) / 2 ^ (s - x.val) := by
  simp only [posMatrix]
  exact singleRiffleLaw_singleCard_position_marginal s x y

theorem posMatrix_powConv_singleRiffleLaw (s t : Nat) :
    posMatrix (powConv (singleRiffleLaw s) t) = posMatrix (singleRiffleLaw s) ^ t := by
  induction t with
  | zero =>
    have h0 : powConv (singleRiffleLaw s) 0 = Dist.pointMass (Equiv.refl (Fin s)) := rfl
    have h1e : (Equiv.refl (Fin s) : Equiv.Perm (Fin s)) = (1 : Equiv.Perm (Fin s)) := rfl
    rw [h0, h1e, posMatrix_pointMass_one, pow_zero]
  | succ t ih =>
    have h1 : powConv (singleRiffleLaw s) (t + 1)
        = conv (powConv (singleRiffleLaw s) t) (singleRiffleLaw s) := rfl
    rw [h1, posMatrix_conv, ih, pow_succ']

theorem posMatrix_gsrPermutationLaw_pow (s t : Nat) (hn : 0 < s) :
    posMatrix (PermutationLaw.gsrPermutationLaw s (2 ^ t) (by positivity) hn)
      = posMatrix (singleRiffleLaw s) ^ t := by
  have hc : powConv (singleRiffleLaw s) t
      = PermutationLaw.gsrPermutationLaw s (2 ^ t) (by positivity) hn :=
    powConv_singleRiffleLaw_eq_gsrPermutationLaw s hn t
  rw [← hc]
  exact posMatrix_powConv_singleRiffleLaw s t

end Shufflemath.FiniteDeck