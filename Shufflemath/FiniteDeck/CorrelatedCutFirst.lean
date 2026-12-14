/-
Copyright (c) 2026 Jon Crall.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Shufflemath.Finite
public import Shufflemath.GSR
public import Shufflemath.TotalVariation
public import Shufflemath.FiniteDeck.TwoPile
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
## Obligation O2: correlated physical cut-first (forced-tail) word law and
ordered-deck kernel

This module instantiates the finite-model obligation from goal
`20261203162023-wiz03m` §4 and finish guide §4 "Correlated physical
cut-first".  The protocol draws a cut-first word from a two-parameter source
(first step LEFT probability `p`, repeat probability `q`), with forced tails:
when a pile exhausts, the remaining cards come from the other pile with
probability one.  The reference row instead uses left probability `l/(l+r)` on
REMAINING counts, so every complete legal interleaving has reference path
probability `1/C(l+r,l)`.

The word law `cutFirstWordLaw` is the forced-tail source law on binary words;
`uniformInterleavingWordLaw` is the uniform fixed-cut interleaving reference.
The ordered-deck kernels `cutFirstKernel` and `referenceKernel` interleave the
LEFT packet (positions `0..l-1`) and RIGHT packet (positions `l..l+r-1`) of a
start deck according to a drawn word.  All numeric pins are oracle-confirmed
at 2+2, `p=1/2`, `q=3/4`.
-/

/-- The first-step / repeat probability of the cut-first source, given the last
drawn source: `p` at the start, `q` to repeat a LEFT, `1-q` to repeat a RIGHT. -/
def cfPl (last : Option (Fin 2)) (p q : Rat) : Rat :=
  match last with
  | none => p
  | some i => if (i : Nat) = 0 then 1 - q else q

/-- Drop the head bit of a nonempty word. -/
def dropHead (n : Nat) (hn : 0 < n) (w : Fin n → Fin 2) : Fin (n - 1) → Fin 2 :=
  fun j => w ⟨j.val + 1, by have := j.isLt; omega⟩

def allZero (n : Nat) : Fin n → Fin 2 := fun _ => 0
def allOne (n : Nat) : Fin n → Fin 2 := fun _ => 1

/-- The correlated cut-first word mass: the probability that the forced-tail
source draws the word `w`, with `l` LEFT (`1`) cards among `n` total, first-step
probability `p`, repeat probability `q`, and `last` the most recent source.
Defined by well-founded recursion on the word length. -/
def cfWordMass (n l : Nat) (last : Option (Fin 2)) (p q : Rat) :
    (Fin n → Fin 2) → Rat :=
  if hn : n = 0 then
    fun w => if l = 0 then 1 else 0
  else if hl0 : l = 0 then
    fun w => if w = allZero n then 1 else 0
  else if hln : l = n then
    fun w => if w = allOne n then 1 else 0
  else
    fun w =>
      if w ⟨0, by omega⟩ = 1 then
        cfPl last p q * cfWordMass (n - 1) (l - 1) (some 1) p q (dropHead n (by omega) w)
      else
        (1 - cfPl last p q) * cfWordMass (n - 1) l (some 0) p q (dropHead n (by omega) w)
termination_by n
decreasing_by
  · exact Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos
  · exact Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos

theorem cfWordMass_succ (m l : Nat) (hl0 : ¬l = 0) (hln : ¬l = m + 1)
    (last : Option (Fin 2)) (p q : Rat) (w : Fin (m + 1) → Fin 2) :
    cfWordMass (m + 1) l last p q w =
      if w ⟨0, by omega⟩ = 1 then
        cfPl last p q * cfWordMass m (l - 1) (some 1) p q (dropHead (m + 1) (by omega) w)
      else
        (1 - cfPl last p q) * cfWordMass m l (some 0) p q (dropHead (m + 1) (by omega) w) := by
  by_cases hw : w ⟨0, by omega⟩ = 1
  · conv_lhs => unfold cfWordMass
    split
    · omega
    · simp only []
      rw [ite_eq_left hw]
      rfl
  · conv_lhs => unfold cfWordMass
    split
    · omega
    · simp only []
      rw [ite_eq_right hw]
      rfl

theorem cfWordMass_lzero (m : Nat) (last : Option (Fin 2)) (p q : Rat)
    (w : Fin (m + 1) → Fin 2) :
    cfWordMass (m + 1) 0 last p q w = if w = allZero (m + 1) then 1 else 0 := by
  unfold cfWordMass
  simp

theorem cfWordMass_lfull (m : Nat) (last : Option (Fin 2)) (p q : Rat)
    (w : Fin (m + 1) → Fin 2) :
    cfWordMass (m + 1) (m + 1) last p q w = if w = allOne (m + 1) then 1 else 0 := by
  unfold cfWordMass
  simp

theorem dropHead_cons (m : Nat) (c : Fin 2) (t : Fin m → Fin 2) (h : 0 < m + 1) :
    dropHead (m + 1) h (Fin.cons c t) = t := by
  funext j
  simp only [dropHead]
  have hidx : ∀ (p : j.val + 1 < m + 1),
      (⟨j.val + 1, p⟩ : Fin (m + 1)) = Fin.succ ⟨j.val, Nat.lt_of_succ_lt_succ p⟩ := by
    intro p
    apply Fin.ext
    simp [Fin.val_succ]
  rw [hidx, Fin.cons_succ]
  congr 1

theorem sum_split_head (m : Nat) (f : (Fin (m + 1) → Fin 2) → Rat) :
    ∑ w : Fin (m + 1) → Fin 2, f w =
      ∑ c : Fin 2, ∑ t : Fin m → Fin 2, f (Fin.cons c t) := by
  have h1 : ∑ w : Fin (m + 1) → Fin 2, f w
      = ∑ x : Fin 2 × (Fin m → Fin 2),
        f (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 2) x) :=
    (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 2)) f).symm
  rw [h1, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro t _
  rw [Fin.consEquiv_apply]

theorem cons_head_any (m : Nat) (c : Fin 2) (t : Fin m → Fin 2) (h : 0 < m + 1) :
    Fin.cons (α := fun _ : Fin (m + 1) => Fin 2) c t ⟨0, h⟩ = c := by
  have h0 : (⟨0, h⟩ : Fin (m + 1)) = 0 := by
    apply Fin.ext
    simp
  rw [h0, Fin.cons_zero]

theorem sum_indicator (n : Nat) (a : Fin n → Fin 2) :
    ∑ w : Fin n → Fin 2, (if w = a then (1:Rat) else 0) = 1 := by
  have hfilter : (Finset.univ.filter (fun w : Fin n → Fin 2 => w = a)) = {a} := by
    ext w
    simp
  calc
    ∑ w : Fin n → Fin 2, (if w = a then (1:Rat) else 0)
        = (Finset.univ.filter (fun w => w = a)).sum (fun _ => (1:Rat)) := by
      rw [← Finset.sum_filter]
    _ = ({a} : Finset (Fin n → Fin 2)).sum (fun _ => (1:Rat)) := by rw [hfilter]
    _ = 1 := by simp

theorem cfWordMass_cons_zero (m l : Nat) (hl0 : ¬l = 0) (hln : ¬l = m + 1)
    (last : Option (Fin 2)) (p q : Rat) (t : Fin m → Fin 2) :
    cfWordMass (m + 1) l last p q (Fin.cons 0 t)
      = (1 - cfPl last p q) * cfWordMass m l (some 0) p q t := by
  rw [cfWordMass_succ m l hl0 hln last p q (Fin.cons 0 t)]
  have hne : ¬ ((Fin.cons (α := fun _ : Fin (m + 1) => Fin 2) (0 : Fin 2) t)
      ⟨0, by omega⟩ = (1 : Fin 2)) := by
    rw [cons_head_any]
    decide
  rw [ite_eq_right hne]
  rw [dropHead_cons m 0 t]

theorem cfWordMass_cons_one (m l : Nat) (hl0 : ¬l = 0) (hln : ¬l = m + 1)
    (last : Option (Fin 2)) (p q : Rat) (t : Fin m → Fin 2) :
    cfWordMass (m + 1) l last p q (Fin.cons 1 t)
      = cfPl last p q * cfWordMass m (l - 1) (some 1) p q t := by
  rw [cfWordMass_succ m l hl0 hln last p q (Fin.cons 1 t)]
  have hpos : ((Fin.cons (α := fun _ : Fin (m + 1) => Fin 2) (1 : Fin 2) t)
      ⟨0, by omega⟩ = (1 : Fin 2)) := by
    rw [cons_head_any]
  rw [ite_eq_left hpos]
  rw [dropHead_cons m 1 t]

theorem sum_cons_zero (m l : Nat) (hl0 : ¬l = 0) (hln : ¬l = m + 1)
    (last : Option (Fin 2)) (p q : Rat) :
    ∑ t : Fin m → Fin 2, cfWordMass (m + 1) l last p q (Fin.cons 0 t)
      = (1 - cfPl last p q) * ∑ t : Fin m → Fin 2, cfWordMass m l (some 0) p q t := by
  calc
    ∑ t : Fin m → Fin 2, cfWordMass (m + 1) l last p q (Fin.cons 0 t)
        = ∑ t : Fin m → Fin 2, (1 - cfPl last p q) * cfWordMass m l (some 0) p q t := by
      apply Finset.sum_congr rfl
      intro t _
      exact cfWordMass_cons_zero m l hl0 hln last p q t
    _ = (1 - cfPl last p q) * ∑ t : Fin m → Fin 2, cfWordMass m l (some 0) p q t := by
      rw [← Finset.mul_sum]

theorem sum_cons_one (m l : Nat) (hl0 : ¬l = 0) (hln : ¬l = m + 1)
    (last : Option (Fin 2)) (p q : Rat) :
    ∑ t : Fin m → Fin 2, cfWordMass (m + 1) l last p q (Fin.cons 1 t)
      = cfPl last p q * ∑ t : Fin m → Fin 2, cfWordMass m (l - 1) (some 1) p q t := by
  calc
    ∑ t : Fin m → Fin 2, cfWordMass (m + 1) l last p q (Fin.cons 1 t)
        = ∑ t : Fin m → Fin 2, cfPl last p q * cfWordMass m (l - 1) (some 1) p q t := by
      apply Finset.sum_congr rfl
      intro t _
      exact cfWordMass_cons_one m l hl0 hln last p q t
    _ = cfPl last p q * ∑ t : Fin m → Fin 2, cfWordMass m (l - 1) (some 1) p q t := by
      rw [← Finset.mul_sum]

theorem cfWordMass_sum (p q : Rat) :
    ∀ (n lcount : Nat), lcount ≤ n → ∀ (last : Option (Fin 2)),
      ∑ w : Fin n → Fin 2, cfWordMass n lcount last p q w = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lcount hle last
    cases n with
    | zero =>
      have hl : lcount = 0 := Nat.le_zero.mp hle
      rw [hl]
      have hcf : cfWordMass 0 0 last p q = fun _ => (1:Rat) := by
        funext w
        unfold cfWordMass
        simp
      calc
        ∑ w : Fin 0 → Fin 2, cfWordMass 0 0 last p q w
            = ∑ w : Fin 0 → Fin 2, (1:Rat) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [hcf]
        _ = 1 := by simp
    | succ m =>
      by_cases hl0 : lcount = 0
      · have hcf : ∀ w : Fin (m + 1) → Fin 2,
            cfWordMass (m + 1) lcount last p q w = if w = allZero (m + 1) then (1:Rat) else 0 := by
          intro w
          rw [hl0]
          exact cfWordMass_lzero m last p q w
        calc
          ∑ w : Fin (m + 1) → Fin 2, cfWordMass (m + 1) lcount last p q w
              = ∑ w : Fin (m + 1) → Fin 2, (if w = allZero (m + 1) then (1:Rat) else 0) := by
            apply Finset.sum_congr rfl
            intro w _
            exact hcf w
          _ = 1 := sum_indicator (m + 1) (allZero (m + 1))
      · by_cases hln : lcount = m + 1
        · have hcf : ∀ w : Fin (m + 1) → Fin 2,
              cfWordMass (m + 1) lcount last p q w = if w = allOne (m + 1) then (1:Rat) else 0 := by
            intro w
            rw [hln]
            exact cfWordMass_lfull m last p q w
          calc
            ∑ w : Fin (m + 1) → Fin 2, cfWordMass (m + 1) lcount last p q w
                = ∑ w : Fin (m + 1) → Fin 2, (if w = allOne (m + 1) then (1:Rat) else 0) := by
              apply Finset.sum_congr rfl
              intro w _
              exact hcf w
            _ = 1 := sum_indicator (m + 1) (allOne (m + 1))
        · have ihL : ∑ t : Fin m → Fin 2, cfWordMass m lcount (some 0) p q t = 1 :=
            ih m (by omega) lcount (by omega) (some 0)
          have ihR : ∑ t : Fin m → Fin 2, cfWordMass m (lcount - 1) (some 1) p q t = 1 :=
            ih m (by omega) (lcount - 1) (by omega) (some 1)
          calc
            ∑ w : Fin (m + 1) → Fin 2, cfWordMass (m + 1) lcount last p q w
                = ∑ c : Fin 2, ∑ t : Fin m → Fin 2,
                  cfWordMass (m + 1) lcount last p q (Fin.cons c t) := by
              rw [sum_split_head]
            _ = (∑ t : Fin m → Fin 2, cfWordMass (m + 1) lcount last p q (Fin.cons 0 t))
                + (∑ t : Fin m → Fin 2, cfWordMass (m + 1) lcount last p q (Fin.cons 1 t)) := by
              rw [Fin.sum_univ_two]
            _ = (1 - cfPl last p q) * ∑ t : Fin m → Fin 2, cfWordMass m lcount (some 0) p q t
                + cfPl last p q * ∑ t : Fin m → Fin 2, cfWordMass m (lcount - 1) (some 1) p q t := by
              rw [sum_cons_zero m lcount hl0 hln last p q,
                  sum_cons_one m lcount hl0 hln last p q]
            _ = (1 - cfPl last p q) * 1 + cfPl last p q * 1 := by rw [ihL, ihR]
            _ = 1 := by ring

/-- `cfPl last p q` lies in `[0,1]` when `p,q ∈ [0,1]`. -/
theorem cfPl_mem (last : Option (Fin 2)) (p q : Rat)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ cfPl last p q ∧ cfPl last p q ≤ 1 := by
  cases last with
  | none => exact ⟨hp0, hp1⟩
  | some i =>
    have heq : cfPl (some i) p q = if (i : Nat) = 0 then 1 - q else q := rfl
    rw [heq]
    split
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨hq0, hq1⟩

/-- Every `cfWordMass` value is nonnegative. -/
theorem cfWordMass_nonneg (p q : Rat) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ (n lcount : Nat), lcount ≤ n → ∀ (last : Option (Fin 2)) (w : Fin n → Fin 2),
      0 ≤ cfWordMass n lcount last p q w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lcount hle last w
    cases n with
    | zero =>
      have heq : cfWordMass 0 lcount last p q w = if lcount = 0 then (1:Rat) else 0 := by
        unfold cfWordMass
        simp
      rw [heq]
      split <;> norm_num
    | succ m =>
      by_cases hl0 : lcount = 0
      · have heq : cfWordMass (m + 1) lcount last p q w
            = if w = allZero (m + 1) then (1:Rat) else 0 := by
          rw [hl0]
          exact cfWordMass_lzero m last p q w
        rw [heq]
        split <;> norm_num
      · by_cases hln : lcount = m + 1
        · have heq : cfWordMass (m + 1) lcount last p q w
              = if w = allOne (m + 1) then (1:Rat) else 0 := by
            rw [hln]
            exact cfWordMass_lfull m last p q w
          rw [heq]
          split <;> norm_num
        · rw [cfWordMass_succ m lcount hl0 hln last p q w]
          split
          · apply mul_nonneg
            · exact (cfPl_mem last p q hp0 hp1 hq0 hq1).1
            · exact ih m (by omega) (lcount - 1) (by omega) (some 1)
                (dropHead (m + 1) (by omega) w)
          · have hmem := cfPl_mem last p q hp0 hp1 hq0 hq1
            have h1 : 0 ≤ 1 - cfPl last p q := by linarith
            apply mul_nonneg h1
            exact ih m (by omega) lcount (by omega) (some 0)
              (dropHead (m + 1) (by omega) w)

/-- **Computable** exact-distribution constructor: the compiling twin of the
noncomputable `Dist.ofFun`.  The weights Finsupp carries the explicit support
`Finset.univ.filter (fun a => f a ≠ 0)` — a computable `Finset` for any
`Fintype α`, with no classical support extraction — so definitions built from
it compile.  Mass reduces by `rfl`. -/
def distOfFun [Fintype α] (f : α → Rat)
    (hnonneg : ∀ x, 0 ≤ f x) (htotal : ∑ x : α, f x = 1) : Dist α where
  weights :=
    { support := Finset.univ.filter (fun a => f a ≠ 0)
      toFun := f
      mem_support_toFun := fun a => by simp }
  nonneg := fun x => by simpa using hnonneg x
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using htotal

/-- The correlated cut-first word law as a distribution on binary words.
Computable: the row masses are the forced-tail recursion `cfWordMass`. -/
def cutFirstWordLaw (l r : Nat) (p q : Rat)
    (_hl : 0 < l) (_hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Dist (Fin (l + r) → Fin 2) :=
  distOfFun (cfWordMass (l + r) l none p q)
    (fun w => cfWordMass_nonneg p q hp0 hp1 hq0 hq1 (l + r) l (Nat.le_add_right l r) none w)
    (cfWordMass_sum p q (l + r) l (Nat.le_add_right l r) none)

/-- A word is legal for the `l`/`r` split when it has exactly `l` LEFT (`1`)
bits.  Reducible so `Decidable` instance synthesis and `native_decide` can see
the underlying computable `Nat` equality. -/
@[reducible]
def legalWord (l r : Nat) (w : Fin (l + r) → Fin 2) : Prop :=
  (Finset.univ.filter (fun i => w i = 1)).card = l

theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  have hv : x.val = 0 ∨ x.val = 1 := by
    have := x.isLt
    omega
  rcases hv with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

/-- The number of legal `l`/`r` words is `C(l+r,l)`. -/
theorem card_legalWords (l r : Nat) :
    (Finset.univ.filter (fun w : Fin (l + r) → Fin 2 => legalWord l r w)).card
      = Nat.choose (l + r) l := by
  have hbij : (Finset.univ.filter (fun w : Fin (l + r) → Fin 2 => legalWord l r w)).card
      = (Finset.powersetCard l (Finset.univ : Finset (Fin (l + r)))).card := by
    apply Finset.card_bij (fun (w : Fin (l + r) → Fin 2) _ =>
      Finset.univ.filter (fun i => w i = 1))
    · intro w hw
      rw [Finset.mem_powersetCard]
      refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
      exact (Finset.mem_filter.mp hw).2
    · intro a₁ ha₁ a₂ ha₂ hab
      have hab' : Finset.univ.filter (fun i => a₁ i = 1)
          = Finset.univ.filter (fun i => a₂ i = 1) := hab
      funext i
      have h1 : a₁ i = 0 ∨ a₁ i = 1 := fin2_eq_zero_or_one (a₁ i)
      have h2 : a₂ i = 0 ∨ a₂ i = 1 := fin2_eq_zero_or_one (a₂ i)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [h1, h2]
      · exfalso
        have hi2 : i ∈ Finset.univ.filter (fun k => a₂ k = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩
        rw [← hab'] at hi2
        have h := (Finset.mem_filter.mp hi2).2
        rw [h1] at h
        exact absurd h (by decide)
      · exfalso
        have hi1 : i ∈ Finset.univ.filter (fun k => a₁ k = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
        rw [hab'] at hi1
        have h := (Finset.mem_filter.mp hi1).2
        rw [h2] at h
        exact absurd h (by decide)
      · rw [h1, h2]
    · intro S hS
      have hS' : S ⊆ Finset.univ ∧ S.card = l := Finset.mem_powersetCard.mp hS
      have hfilter : (Finset.univ.filter
          (fun i : Fin (l + r) => (if i ∈ S then (1 : Fin 2) else 0) = 1)) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          by_cases hi : i ∈ S
          · exact hi
          · rw [ite_eq_right hi] at h
            exact absurd h (by decide)
        · intro h
          rw [ite_eq_left h]
      refine ⟨fun i => if i ∈ S then (1 : Fin 2) else 0, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show (Finset.univ.filter
            (fun i : Fin (l + r) => (if i ∈ S then (1 : Fin 2) else 0) = 1)).card = l
        rw [hfilter]
        exact hS'.2
      · show (Finset.univ.filter
          (fun i : Fin (l + r) => (if i ∈ S then (1 : Fin 2) else 0) = 1)) = S
        exact hfilter
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The uniform reference word law sums to one. -/
theorem sum_legalWord_invChoose (l r : Nat) :
    ∑ w : Fin (l + r) → Fin 2,
      (if legalWord l r w then (1 : Rat) / (Nat.choose (l + r) l : Rat) else 0) = 1 := by
  have key (w : Fin (l + r) → Fin 2) :
      (if legalWord l r w then (1 : Rat) / (Nat.choose (l + r) l : Rat) else 0)
      = ((1 : Rat) / (Nat.choose (l + r) l : Rat)) * (if legalWord l r w then (1 : Rat) else 0) := by
    split
    · ring
    · ring
  have hsum : ∑ w : Fin (l + r) → Fin 2,
      (if legalWord l r w then (1 : Rat) else 0)
      = ((Finset.univ.filter (fun w : Fin (l + r) → Fin 2 => legalWord l r w)).card : Rat) := by
    rw [← Finset.sum_filter]
    simp
  calc
    ∑ w : Fin (l + r) → Fin 2,
      (if legalWord l r w then (1 : Rat) / (Nat.choose (l + r) l : Rat) else 0)
        = ∑ w : Fin (l + r) → Fin 2,
          ((1 : Rat) / (Nat.choose (l + r) l : Rat))
            * (if legalWord l r w then (1 : Rat) else 0) := by
      apply Finset.sum_congr rfl
      intro w _
      exact key w
    _ = ((1 : Rat) / (Nat.choose (l + r) l : Rat))
        * ∑ w : Fin (l + r) → Fin 2, (if legalWord l r w then (1 : Rat) else 0) := by
      rw [← Finset.mul_sum]
    _ = ((1 : Rat) / (Nat.choose (l + r) l : Rat))
        * ((Finset.univ.filter
          (fun w : Fin (l + r) → Fin 2 => legalWord l r w)).card : Rat) := by
      rw [hsum]
    _ = ((1 : Rat) / (Nat.choose (l + r) l : Rat)) * (Nat.choose (l + r) l : Rat) := by
      rw [card_legalWords l r]
    _ = 1 := by
      have hpos : 0 < Nat.choose (l + r) l := Nat.choose_pos (Nat.le_add_right l r)
      have hne : (Nat.choose (l + r) l : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp

/-- The uniform fixed-cut interleaving reference word law. -/
noncomputable def uniformInterleavingWordLaw (l r : Nat) (_hl : 0 < l) (_hr : 0 < r) :
    Dist (Fin (l + r) → Fin 2) :=
  Dist.ofFun (fun w => if legalWord l r w then (1 : Rat) / (Nat.choose (l + r) l : Rat) else 0)
    (fun w => by
      split
      · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      · exact le_refl 0)
    (sum_legalWord_invChoose l r)

/-- Every complete legal interleaving has reference path probability
`1/C(l+r,l)`. -/
theorem reference_path_prob (l r : Nat) (hl : 0 < l) (hr : 0 < r)
    (w : Fin (l + r) → Fin 2)
    (hw : (Finset.univ.filter (fun i => w i = 1)).card = l) :
    Dist.mass (uniformInterleavingWordLaw l r hl hr) w =
      1 / (Nat.choose (l + r) l : Rat) := by
  show (if legalWord l r w then (1 : Rat) / (Nat.choose (l + r) l : Rat) else 0)
      = 1 / (Nat.choose (l + r) l : Rat)
  exact ite_eq_left hw

/-- The six legal 2+2 words as `Fin 4 → Fin 2` (bit 1 = LEFT).  Named with the
`cf22` prefix so the frozen acceptance consumer can define its own bare
`w1100`, …, at the root without name clash after `open FiniteDeck`. -/
def cf22w1100 : Fin 4 → Fin 2 := fun i => if i.val < 2 then 1 else 0
def cf22w0011 : Fin 4 → Fin 2 := fun i => if i.val < 2 then 0 else 1
def cf22w1001 : Fin 4 → Fin 2 := fun i => if i.val = 0 ∨ i.val = 3 then 1 else 0
def cf22w0110 : Fin 4 → Fin 2 := fun i => if i.val = 1 ∨ i.val = 2 then 1 else 0
def cf22w1010 : Fin 4 → Fin 2 := fun i => if i.val % 2 = 0 then 1 else 0
def cf22w0101 : Fin 4 → Fin 2 := fun i => if i.val % 2 = 1 then 1 else 0

/-- The 2+2 instance of the correlated cut-first word law (computable). -/
def cutFirstLaw22 : Dist (Fin 4 → Fin 2) :=
  cutFirstWordLaw 2 2 (1 / 2) (3 / 4) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **O2 — oracle word pins.**  The six legal words carry exactly the
oracle-confirmed masses and every other word has mass zero. -/
theorem cutFirst_word_pins22 :
    Dist.mass cutFirstLaw22 cf22w1100 = 3 / 8 ∧
    Dist.mass cutFirstLaw22 cf22w0011 = 3 / 8 ∧
    Dist.mass cutFirstLaw22 cf22w1001 = 3 / 32 ∧
    Dist.mass cutFirstLaw22 cf22w0110 = 3 / 32 ∧
    Dist.mass cutFirstLaw22 cf22w1010 = 1 / 32 ∧
    Dist.mass cutFirstLaw22 cf22w0101 = 1 / 32 ∧
    ∀ w : Fin 4 → Fin 2,
      w ∉ ({cf22w1100, cf22w0011, cf22w1001, cf22w0110, cf22w1010,
        cf22w0101} : Finset (Fin 4 → Fin 2)) →
      Dist.mass cutFirstLaw22 w = 0 := by
  have hmass : ∀ w : Fin 4 → Fin 2,
      Dist.mass cutFirstLaw22 w = cfWordMass 4 2 none (1 / 2) (3 / 4) w := fun _ => rfl
  simp only [hmass]
  native_decide

/-- **O2 — TV to the uniform fixed-cut interleaving** `= 5/12` (oracle pin). -/
theorem cutFirst_tv_to_interleaving22 :
    Dist.tv cutFirstLaw22 (uniformInterleavingWordLaw 2 2 (by decide) (by decide)) = 5 / 12 := by
  rw [Dist.tv_eq_one_sub_overlap]
  have h1 : ∀ w : Fin 4 → Fin 2,
      Dist.mass cutFirstLaw22 w = cfWordMass 4 2 none (1 / 2) (3 / 4) w := fun _ => rfl
  have h2 : ∀ w : Fin 4 → Fin 2,
      Dist.mass (uniformInterleavingWordLaw 2 2 (by decide) (by decide)) w
      = (if legalWord 2 2 w then (1 : Rat) / (Nat.choose 4 2 : Rat) else 0) := fun _ => rfl
  simp only [h1, h2]
  have key : ∑ w : Fin 4 → Fin 2,
      min (cfWordMass 4 2 none (1 / 2) (3 / 4) w)
        (if legalWord 2 2 w then (1 : Rat) / (Nat.choose 4 2 : Rat) else 0) = 7 / 12 := by
    native_decide
  rw [key]
  norm_num

/-! ### The ordered-deck kernels

A word `w` (bit `1` = LEFT) determines a position map `posMap w` sending the
`k`-th output slot to the index of `k` among the LEFT slots when `w k = 1`,
and among the RIGHT slots otherwise; the output deck is `x ∘ posMap w`, i.e.
the start deck's LEFT packet (positions `0..l-1`) and RIGHT packet
(positions `l..l+r-1`) interleaved according to `w`.  For legal words
`posMap w` is a bijection, hence so is `x ∘ posMap w`, which makes each
kernel row a well-defined distribution. -/

/-- The number of positions before `k` carrying the LEFT bit `1`. -/
def onesBefore (l r : Nat) (w : Fin (l + r) → Fin 2) (k : Fin (l + r)) : Nat :=
  (Finset.univ.filter (fun i : Fin (l + r) => i < k ∧ w i = 1)).card

/-- The number of positions before `k` carrying the RIGHT bit `0`. -/
def zerosBefore (l r : Nat) (w : Fin (l + r) → Fin 2) (k : Fin (l + r)) : Nat :=
  (Finset.univ.filter (fun i : Fin (l + r) => i < k ∧ w i = 0)).card

/-- A legal word has exactly `r` RIGHT (`0`) bits. -/
theorem zerosCard (l r : Nat) (w : Fin (l + r) → Fin 2) (hw : legalWord l r w) :
    (Finset.univ.filter (fun i : Fin (l + r) => w i = 0)).card = r := by
  have hunion : (Finset.univ.filter (fun i : Fin (l + r) => w i = 1)) ∪
      (Finset.univ.filter (fun i : Fin (l + r) => w i = 0)) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Or.symm (fin2_eq_zero_or_one (w i)))
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (l + r) => w i = 1))
      (Finset.univ.filter (fun i : Fin (l + r) => w i = 0)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi0
    have h1 : w i = 1 := (Finset.mem_filter.mp hi1).2
    have h0 : w i = 0 := (Finset.mem_filter.mp hi0).2
    rw [h1] at h0
    exact absurd h0 (by decide)
  have h1 := Finset.card_union_of_disjoint hdisj
  rw [hunion] at h1
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have hwl : (Finset.univ.filter (fun i : Fin (l + r) => w i = 1)).card = l := hw
  rw [hwl] at h1
  omega

/-- At a LEFT (`1`) position of a legal word, fewer than `l` LEFT bits precede
`k`. -/
theorem onesBefore_lt_of_one (l r : Nat) (w : Fin (l + r) → Fin 2) (k : Fin (l + r))
    (hw : legalWord l r w) (hk : w k = 1) : onesBefore l r w k < l := by
  have hsub : (Finset.univ.filter (fun i : Fin (l + r) => i < k ∧ w i = 1))
      ⊆ (Finset.univ.filter (fun i : Fin (l + r) => w i = 1)) :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
  have hkB : k ∈ Finset.univ.filter (fun i : Fin (l + r) => w i = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  have hkA : ¬ k ∈ Finset.univ.filter (fun i : Fin (l + r) => i < k ∧ w i = 1) :=
    fun hh => lt_irrefl k ((Finset.mem_filter.mp hh).2.1)
  have hss : (Finset.univ.filter (fun i : Fin (l + r) => i < k ∧ w i = 1))
      ⊂ (Finset.univ.filter (fun i : Fin (l + r) => w i = 1)) :=
    Finset.ssubset_iff.mpr ⟨k, hkA, fun b hb => by
      rcases Finset.mem_insert.mp hb with hb' | hb''
      · rw [hb']; exact hkB
      · exact hsub hb''⟩
  have hcard := Finset.card_lt_card hss
  have hwl : (Finset.univ.filter (fun i : Fin (l + r) => w i = 1)).card = l := hw
  rw [hwl] at hcard
  exact hcard

/-- At a RIGHT (`0`) position of a legal word, fewer than `r` RIGHT bits
precede `k`. -/
theorem zerosBefore_lt_of_zero (l r : Nat) (w : Fin (l + r) → Fin 2) (k : Fin (l + r))
    (hw : legalWord l r w) (hk : w k = 0) : zerosBefore l r w k < r := by
  have hz : (Finset.univ.filter (fun i : Fin (l + r) => w i = 0)).card = r :=
    zerosCard l r w hw
  have hsub : (Finset.univ.filter (fun i : Fin (l + r) => i < k ∧ w i = 0))
      ⊆ (Finset.univ.filter (fun i : Fin (l + r) => w i = 0)) :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
  have hkB : k ∈ Finset.univ.filter (fun i : Fin (l + r) => w i = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  have hkA : ¬ k ∈ Finset.univ.filter (fun i : Fin (l + r) => i < k ∧ w i = 0) :=
    fun hh => lt_irrefl k ((Finset.mem_filter.mp hh).2.1)
  have hss : (Finset.univ.filter (fun i : Fin (l + r) => i < k ∧ w i = 0))
      ⊂ (Finset.univ.filter (fun i : Fin (l + r) => w i = 0)) :=
    Finset.ssubset_iff.mpr ⟨k, hkA, fun b hb => by
      rcases Finset.mem_insert.mp hb with hb' | hb''
      · rw [hb']; exact hkB
      · exact hsub hb''⟩
  have hcard := Finset.card_lt_card hss
  rw [hz] at hcard
  exact hcard

/-- `onesBefore` is strictly monotone along LEFT (`1`) positions. -/
theorem onesBefore_lt_of_lt (l r : Nat) (w : Fin (l + r) → Fin 2) (k1 k2 : Fin (l + r))
    (hlt : k1 < k2) (h1 : w k1 = 1) (_h2 : w k2 = 1) :
    onesBefore l r w k1 < onesBefore l r w k2 := by
  have hss : (Finset.univ.filter (fun i : Fin (l + r) => i < k1 ∧ w i = 1))
      ⊂ (Finset.univ.filter (fun i : Fin (l + r) => i < k2 ∧ w i = 1)) :=
    Finset.ssubset_iff.mpr ⟨k1, fun hh => lt_irrefl k1 ((Finset.mem_filter.mp hh).2.1),
      fun b hb => by
        rcases Finset.mem_insert.mp hb with hb' | hb''
        · rw [hb']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k1,
            ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt), h1⟩⟩
        · have hA' := Finset.mem_filter.mp hb''
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
            ⟨Fin.lt_def.mpr (Nat.lt_trans (Fin.lt_def.mp hA'.2.1) (Fin.lt_def.mp hlt)),
              hA'.2.2⟩⟩⟩
  exact Finset.card_lt_card hss

/-- `zerosBefore` is strictly monotone along RIGHT (`0`) positions. -/
theorem zerosBefore_lt_of_lt (l r : Nat) (w : Fin (l + r) → Fin 2) (k1 k2 : Fin (l + r))
    (hlt : k1 < k2) (h1 : w k1 = 0) (_h2 : w k2 = 0) :
    zerosBefore l r w k1 < zerosBefore l r w k2 := by
  have hss : (Finset.univ.filter (fun i : Fin (l + r) => i < k1 ∧ w i = 0))
      ⊂ (Finset.univ.filter (fun i : Fin (l + r) => i < k2 ∧ w i = 0)) :=
    Finset.ssubset_iff.mpr ⟨k1, fun hh => lt_irrefl k1 ((Finset.mem_filter.mp hh).2.1),
      fun b hb => by
        rcases Finset.mem_insert.mp hb with hb' | hb''
        · rw [hb']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k1,
            ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt), h1⟩⟩
        · have hA' := Finset.mem_filter.mp hb''
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
            ⟨Fin.lt_def.mpr (Nat.lt_trans (Fin.lt_def.mp hA'.2.1) (Fin.lt_def.mp hlt)),
              hA'.2.2⟩⟩⟩
  exact Finset.card_lt_card hss

/-- The position map of a word: LEFT (`1`) slots are packed into `0..l-1` in
word order, RIGHT (`0`) slots into `l..l+r-1`.  The `if ... < r` guard keeps
the codomain well-formed for arbitrary words; on legal words it is inert. -/
def posMap (l r : Nat) (_hl : 0 < l) (w : Fin (l + r) → Fin 2) :
    Fin (l + r) → Fin (l + r) :=
  fun k =>
    if w k = 1 then
      ⟨onesBefore l r w k, by
        have hss : (Finset.univ.filter (fun i : Fin (l + r) => i < k ∧ w i = 1))
            ⊂ Finset.univ :=
          Finset.ssubset_iff.mpr ⟨k, fun hh => lt_irrefl k ((Finset.mem_filter.mp hh).2.1),
            fun _ _ => Finset.mem_univ _⟩
        have hcard := Finset.card_lt_card hss
        have huniv : (Finset.univ : Finset (Fin (l + r))).card = l + r := by
          rw [Finset.card_univ, Fintype.card_fin]
        have hd : onesBefore l r w k
            = (Finset.univ.filter (fun i : Fin (l + r) => i < k ∧ w i = 1)).card := rfl
        omega⟩
    else
      ⟨if h : zerosBefore l r w k < r then l + zerosBefore l r w k else 0,
        by split <;> omega⟩

/-- On a LEFT (`1`) slot, `posMap` reads the LEFT-prefix count. -/
theorem posMap_val_of_one (l r : Nat) (hl : 0 < l) (w : Fin (l + r) → Fin 2)
    (k : Fin (l + r)) (hk : w k = 1) :
    (posMap l r hl w k).val = onesBefore l r w k := by
  simp only [posMap, ite_eq_left hk]

/-- On a RIGHT (`0`) slot of a legal word, `posMap` reads `l` plus the
RIGHT-prefix count. -/
theorem posMap_val_of_zero (l r : Nat) (hl : 0 < l) (w : Fin (l + r) → Fin 2)
    (hw : legalWord l r w) (k : Fin (l + r)) (hk : w k = 0) :
    (posMap l r hl w k).val = l + zerosBefore l r w k := by
  have hn : ¬(w k = 1) := by rw [hk]; decide
  have hz : zerosBefore l r w k < r := zerosBefore_lt_of_zero l r w k hw hk
  simp only [posMap, ite_eq_right hn, dite_eq_left hz]

/-- `posMap` is injective on legal words: LEFT slots land below `l`, RIGHT
slots land at or above `l`, and each family is strictly monotone along its
own positions. -/
theorem posMap_injective (l r : Nat) (hl : 0 < l) (w : Fin (l + r) → Fin 2)
    (hw : legalWord l r w) : Function.Injective (posMap l r hl w) := by
  intro k1 k2 h
  have hv : (posMap l r hl w k1).val = (posMap l r hl w k2).val := congrArg Fin.val h
  by_cases h1 : w k1 = 1
  · by_cases h2 : w k2 = 1
    · rw [posMap_val_of_one l r hl w k1 h1, posMap_val_of_one l r hl w k2 h2] at hv
      by_contra hne
      rcases lt_trichotomy k1 k2 with hlt | hEQ | hlt'
      · exact absurd hv (Nat.ne_of_lt (onesBefore_lt_of_lt l r w k1 k2 hlt h1 h2))
      · exact hne hEQ
      · exact absurd hv (Nat.ne_of_gt (onesBefore_lt_of_lt l r w k2 k1 hlt' h2 h1))
    · have h2' : w k2 = 0 := by
        rcases fin2_eq_zero_or_one (w k2) with hz | hz
        · exact hz
        · exact absurd hz h2
      rw [posMap_val_of_one l r hl w k1 h1,
        posMap_val_of_zero l r hl w hw k2 h2'] at hv
      have hlb : onesBefore l r w k1 < l := onesBefore_lt_of_one l r w k1 hw h1
      omega
  · have h1' : w k1 = 0 := by
      rcases fin2_eq_zero_or_one (w k1) with hz | hz
      · exact hz
      · exact absurd hz h1
    rw [posMap_val_of_zero l r hl w hw k1 h1'] at hv
    by_cases h2 : w k2 = 1
    · rw [posMap_val_of_one l r hl w k2 h2] at hv
      have hlb : onesBefore l r w k2 < l := onesBefore_lt_of_one l r w k2 hw h2
      omega
    · have h2' : w k2 = 0 := by
        rcases fin2_eq_zero_or_one (w k2) with hz | hz
        · exact hz
        · exact absurd hz h2
      rw [posMap_val_of_zero l r hl w hw k2 h2'] at hv
      by_contra hne
      rcases lt_trichotomy k1 k2 with hlt | hEQ | hlt'
      · have hzlt := zerosBefore_lt_of_lt l r w k1 k2 hlt h1' h2'
        omega
      · exact hne hEQ
      · have hzlt := zerosBefore_lt_of_lt l r w k2 k1 hlt' h2' h1'
        omega

/-- `posMap` is a bijection on legal words (injective endomap of a finite
type). -/
theorem posMap_bijective (l r : Nat) (hl : 0 < l) (w : Fin (l + r) → Fin 2)
    (hw : legalWord l r w) : Function.Bijective (posMap l r hl w) :=
  ⟨posMap_injective l r hl w hw,
   Finite.surjective_of_injective (posMap_injective l r hl w hw)⟩

/-- The ordered-deck interleaving map: the output deck `x ∘ posMap w` reads
the start deck at the word-determined position. -/
def interleaveFun (l r : Nat) (hl : 0 < l) (x : Deck (l + r))
    (w : Fin (l + r) → Fin 2) : Fin (l + r) → Fin (l + r) :=
  fun k => x (posMap l r hl w k)

/-- For legal words the interleaving map is a bijection of the deck. -/
theorem interleaveFun_bijective (l r : Nat) (hl : 0 < l) (x : Deck (l + r))
    (w : Fin (l + r) → Fin 2) (hw : legalWord l r w) :
    Function.Bijective (interleaveFun l r hl x w) :=
  Function.Bijective.comp x.bijective (posMap_bijective l r hl w hw)

/-- **Fiber identity.**  For a legal word, the interleaving map is hit by
exactly one deck, so the indicator-weighted sum over all decks collapses to
the word's mass. -/
theorem sum_fiber_interleave (l r : Nat) (hl : 0 < l) (x : Deck (l + r))
    (w : Fin (l + r) → Fin 2) (hw : legalWord l r w) (m : Rat) :
    ∑ z : Deck (l + r), (if interleaveFun l r hl x w = ⇑z then m else 0) = m := by
  have hbi : Function.Bijective (interleaveFun l r hl x w) :=
    interleaveFun_bijective l r hl x w hw
  have key : ∀ z : Deck (l + r),
      (interleaveFun l r hl x w = ⇑z)
        ↔ z = Equiv.ofBijective (interleaveFun l r hl x w) hbi := by
    intro z
    constructor
    · intro h
      apply Equiv.ext
      intro i
      rw [Equiv.coe_ofBijective]
      exact (congrFun h i).symm
    · intro h
      rw [h, Equiv.coe_ofBijective]
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun z : Deck (l + r) => interleaveFun l r hl x w = ⇑z)
      = {Equiv.ofBijective (interleaveFun l r hl x w) hbi} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, key]
  rw [hfilter]
  simp

/-- Dropping the head bit commutes with `Fin.succ`. -/
theorem dropHead_eq_succ (m : Nat) (w : Fin (m + 1) → Fin 2) (j : Fin m) :
    dropHead (m + 1) (by omega) w j = w (Fin.succ j) := by
  show w ⟨j.val + 1, by omega⟩ = w (Fin.succ j)
  congr 1

/-- The LEFT-count of a word splits across its head bit and tail. -/
theorem onesCount_split_head (m : Nat) (w : Fin (m + 1) → Fin 2) :
    (Finset.univ.filter (fun i : Fin (m + 1) => w i = 1)).card
      = (Finset.univ.filter (fun j : Fin m => w (Fin.succ j) = 1)).card
        + (if w 0 = 1 then 1 else 0) := by
  have h1 : (Finset.univ.filter (fun i : Fin (m + 1) => w i = 1)).card
      = ∑ i : Fin (m + 1), (if w i = 1 then (1:Nat) else 0) := by
    rw [Finset.card_filter]
  have h2 : ∑ i : Fin (m + 1), (if w i = 1 then (1:Nat) else 0)
      = (if w 0 = 1 then (1:Nat) else 0)
        + ∑ j : Fin m, (if w (Fin.succ j) = 1 then (1:Nat) else 0) := by
    rw [Fin.sum_univ_succ]
  have h3 : ∑ j : Fin m, (if w (Fin.succ j) = 1 then (1:Nat) else 0)
      = (Finset.univ.filter (fun j : Fin m => w (Fin.succ j) = 1)).card := by
    rw [← Finset.card_filter]
  rw [h1, h2, h3]
  omega

/-- **Pointwise vanishing.**  `cfWordMass` assigns zero to every word whose
LEFT-bit count differs from `lcount`; the forced-tail recursion only ever
contributes along count-matching heads. -/
theorem cfWordMass_eq_zero_of_onesCount_ne (p q : Rat) :
    ∀ (n lcount : Nat), lcount ≤ n → ∀ (last : Option (Fin 2)),
      ∀ w : Fin n → Fin 2,
        (Finset.univ.filter (fun i : Fin n => w i = 1)).card ≠ lcount →
        cfWordMass n lcount last p q w = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lcount hle last w hne
    cases n with
    | zero =>
      exfalso
      apply hne
      have h0 : (Finset.univ.filter (fun i : Fin 0 => w i = 1)).card = 0 := by
        simp
      have hl : lcount = 0 := Nat.le_zero.mp hle
      omega
    | succ m =>
      by_cases hl0 : lcount = 0
      · subst hl0
        by_cases hw : w = allZero (m + 1)
        · exfalso
          apply hne
          rw [hw]
          simp [allZero]
        · rw [cfWordMass_lzero m last p q w]
          exact ite_eq_right hw
      · by_cases hln : lcount = m + 1
        · subst hln
          by_cases hw : w = allOne (m + 1)
          · exfalso
            apply hne
            rw [hw]
            have hcard :
                (Finset.univ.filter (fun i : Fin (m + 1) => allOne (m + 1) i = 1)).card
                  = m + 1 := by
              simp [allOne]
            omega
          · rw [cfWordMass_lfull m last p q w]
            exact ite_eq_right hw
        · have hpos : 0 < lcount := Nat.pos_of_ne_zero hl0
          rw [cfWordMass_succ m lcount hl0 hln last p q w]
          by_cases hw0 : w ⟨0, by omega⟩ = 1
          · rw [ite_eq_left hw0]
            have hz :
                cfWordMass m (lcount - 1) (some 1) p q (dropHead (m + 1) (by omega) w) = 0 := by
              refine ih m (by omega) (lcount - 1) (by omega) (some 1)
                (dropHead (m + 1) (by omega) w) ?_
              have hfeq : Finset.univ.filter
                    (fun j : Fin m => dropHead (m + 1) (by omega) w j = 1)
                  = Finset.univ.filter (fun j : Fin m => w (Fin.succ j) = 1) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rw [dropHead_eq_succ m w j]
              rw [hfeq]
              intro hcontra
              have hsplit := onesCount_split_head m w
              have hw0' : w (0 : Fin (m + 1)) = 1 := by
                have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := by
                  apply Fin.ext
                  simp
                rw [h0] at hw0
                exact hw0
              have hite : (if w (0 : Fin (m + 1)) = 1 then (1:Nat) else 0) = 1 :=
                ite_eq_left hw0'
              rw [hite] at hsplit
              omega
            rw [hz]
            simp
          · rw [ite_eq_right hw0]
            have hz :
                cfWordMass m lcount (some 0) p q (dropHead (m + 1) (by omega) w) = 0 := by
              refine ih m (by omega) lcount (by omega) (some 0)
                (dropHead (m + 1) (by omega) w) ?_
              have hfeq : Finset.univ.filter
                    (fun j : Fin m => dropHead (m + 1) (by omega) w j = 1)
                  = Finset.univ.filter (fun j : Fin m => w (Fin.succ j) = 1) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rw [dropHead_eq_succ m w j]
              rw [hfeq]
              intro hcontra
              have hsplit := onesCount_split_head m w
              have hw0' : w (0 : Fin (m + 1)) = 0 := by
                have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := by
                  apply Fin.ext
                  simp
                rw [h0] at hw0
                rcases fin2_eq_zero_or_one (w 0) with hz | hz
                · exact hz
                · exact absurd hz hw0
              have hite : (if w (0 : Fin (m + 1)) = 1 then (1:Nat) else 0) = 0 :=
                ite_eq_right (by rw [hw0']; decide)
              rw [hite] at hsplit
              omega
            rw [hz]
            simp

/-- The legal-word-restricted cut-first masses still sum to one (illegal
words carry zero mass anyway). -/
theorem sum_legalWord_cfWordMass (l r : Nat) (p q : Rat) :
    ∑ w : Fin (l + r) → Fin 2,
      (if legalWord l r w then cfWordMass (l + r) l none p q w else 0) = 1 := by
  calc ∑ w : Fin (l + r) → Fin 2,
        (if legalWord l r w then cfWordMass (l + r) l none p q w else 0)
      = ∑ w : Fin (l + r) → Fin 2, cfWordMass (l + r) l none p q w := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : legalWord l r w
        · rw [ite_eq_left hw]
        · rw [ite_eq_right hw]
          exact (cfWordMass_eq_zero_of_onesCount_ne p q (l + r) l (Nat.le_add_right l r)
            none w hw).symm
    _ = 1 := cfWordMass_sum p q (l + r) l (Nat.le_add_right l r) none

/-- **The uniform fixed-cut interleaving kernel on ordered decks.**  From a
start deck `x`, draw a legal word uniformly and output `x ∘ posMap w`.  Each
row is a distribution by the fiber identity, and the rows sum to one because
every legal word has reference path probability `1/C(l+r,l)`. -/
noncomputable def referenceKernel (l r : Nat) (hl : 0 < l) (_hr : 0 < r) :
    FiniteKernel (Deck (l + r)) (Deck (l + r)) :=
  fun x => Dist.ofFun
    (fun z => ∑ w : Fin (l + r) → Fin 2,
      if interleaveFun l r hl x w = ⇑z
        then (if legalWord l r w then (1 : Rat) / (Nat.choose (l + r) l : Rat) else 0)
        else 0)
    (fun _ => Finset.sum_nonneg (fun w _ => by
      split
      · split
        · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
        · exact le_refl 0
      · exact le_refl 0))
    (by
      rw [Finset.sum_comm]
      have inner : ∀ w : Fin (l + r) → Fin 2,
          ∑ z : Deck (l + r),
            (if interleaveFun l r hl x w = ⇑z
              then (if legalWord l r w
                then (1 : Rat) / (Nat.choose (l + r) l : Rat) else 0)
              else 0)
          = (if legalWord l r w
            then (1 : Rat) / (Nat.choose (l + r) l : Rat) else 0) := by
        intro w
        by_cases hw : legalWord l r w
        · rw [ite_eq_left hw]
          exact sum_fiber_interleave l r hl x w hw _
        · have h0 : (if legalWord l r w
              then (1 : Rat) / (Nat.choose (l + r) l : Rat) else (0:Rat)) = 0 :=
            ite_eq_right hw
          rw [h0]
          exact Finset.sum_eq_zero (fun _ _ => by split <;> rfl)
      simp only [inner]
      exact sum_legalWord_invChoose l r)

/-- **The correlated physical cut-first ordered-deck kernel.**  From a start
deck `x`, draw a word from the forced-tail source (`p` first step, `q`
repeat) and output `x ∘ posMap w`; illegal words carry zero mass, so the row
is supported on legal interleavings.  Computable: built from the computable
`distOfFun` and the recursive mass function. -/
def cutFirstKernel (l r : Nat) (p q : Rat) (hl : 0 < l) (_hr : 0 < r)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    FiniteKernel (Deck (l + r)) (Deck (l + r)) :=
  fun x => distOfFun
    (fun z => ∑ w : Fin (l + r) → Fin 2,
      if interleaveFun l r hl x w = ⇑z
        then (if legalWord l r w then cfWordMass (l + r) l none p q w else 0)
        else 0)
    (fun _ => Finset.sum_nonneg (fun w _ => by
      split
      · split
        · exact cfWordMass_nonneg p q hp0 hp1 hq0 hq1 (l + r) l
            (Nat.le_add_right l r) none w
        · exact le_refl 0
      · exact le_refl 0))
    (by
      rw [Finset.sum_comm]
      have inner : ∀ w : Fin (l + r) → Fin 2,
          ∑ z : Deck (l + r),
            (if interleaveFun l r hl x w = ⇑z
              then (if legalWord l r w then cfWordMass (l + r) l none p q w else 0)
              else 0)
          = (if legalWord l r w then cfWordMass (l + r) l none p q w else 0) := by
        intro w
        by_cases hw : legalWord l r w
        · rw [ite_eq_left hw]
          exact sum_fiber_interleave l r hl x w hw _
        · have h0 : (if legalWord l r w
              then cfWordMass (l + r) l none p q w else (0:Rat)) = 0 :=
            ite_eq_right hw
          rw [h0]
          exact Finset.sum_eq_zero (fun _ _ => by split <;> rfl)
      simp only [inner]
      exact sum_legalWord_cfWordMass l r p q)

/-- **O2 — the reference kernel is not uniform on S4.**  From every start,
the uniform fixed-cut interleaving kernel has total variation `3/4` to the
full uniform distribution on `Deck 4` (overlap `1/4`, oracle pin). -/
theorem reference_tv_to_fullUniform22 :
    ∀ x : Deck 4,
      Dist.tv (Dist.apply (Dist.pointMass x) (referenceKernel 2 2 (by decide) (by decide)))
          (GSR.uniformDist (Deck 4)) = 3 / 4 := by
  intro x
  simp only [FiniteKernel.apply_pointMass]
  rw [Dist.tv_eq_one_sub_overlap]
  have h1 : ∀ z : Deck 4,
      Dist.mass (referenceKernel 2 2 (by decide) (by decide) x) z
      = ∑ w : Fin 4 → Fin 2,
        (if interleaveFun 2 2 (by decide) x w = ⇑z
          then (if legalWord 2 2 w then (1 : Rat) / (Nat.choose 4 2 : Rat) else 0)
          else 0) := fun _ => rfl
  have h2 : ∀ z : Deck 4,
      Dist.mass (GSR.uniformDist (Deck 4)) z = (Fintype.card (Deck 4) : Rat)⁻¹ :=
    fun z => GSR.mass_uniformDist z
  simp only [h1, h2]
  have key : ∀ x : Deck 4,
      ∑ z : Deck 4,
        min (∑ w : Fin 4 → Fin 2,
          (if interleaveFun 2 2 (by decide) x w = ⇑z
            then (if legalWord 2 2 w then (1 : Rat) / (Nat.choose 4 2 : Rat) else 0)
            else 0))
          (Fintype.card (Deck 4) : Rat)⁻¹ = 1 / 4 := by
    native_decide
  rw [key]
  norm_num

/-- **O2 — the actual cut-first kernel, actual TV.**  From every start, the
correlated cut-first ordered-deck kernel at `p=1/2`, `q=3/4` has total
variation `37/48` to the full uniform distribution on `Deck 4` (overlap
`11/48`), pinned directly rather than chained through the word laws. -/
theorem cutFirst_kernel_tv_to_fullUniform22 :
    ∀ x : Deck 4,
      Dist.tv (Dist.apply (Dist.pointMass x)
        (cutFirstKernel 2 2 (1 / 2) (3 / 4) (by decide) (by decide)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
          (GSR.uniformDist (Deck 4)) = 37 / 48 := by
  intro x
  simp only [FiniteKernel.apply_pointMass]
  rw [Dist.tv_eq_one_sub_overlap]
  have h1 : ∀ z : Deck 4,
      Dist.mass (cutFirstKernel 2 2 (1 / 2) (3 / 4) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) x) z
      = ∑ w : Fin 4 → Fin 2,
        (if interleaveFun 2 2 (by decide) x w = ⇑z
          then (if legalWord 2 2 w then cfWordMass 4 2 none (1 / 2) (3 / 4) w else 0)
          else 0) := fun _ => rfl
  have h2 : ∀ z : Deck 4,
      Dist.mass (GSR.uniformDist (Deck 4)) z = (Fintype.card (Deck 4) : Rat)⁻¹ :=
    fun z => GSR.mass_uniformDist z
  simp only [h1, h2]
  have key : ∀ x : Deck 4,
      ∑ z : Deck 4,
        min (∑ w : Fin 4 → Fin 2,
          (if interleaveFun 2 2 (by decide) x w = ⇑z
            then (if legalWord 2 2 w then cfWordMass 4 2 none (1 / 2) (3 / 4) w else 0)
            else 0))
          (Fintype.card (Deck 4) : Rat)⁻¹ = 11 / 48 := by
    native_decide
  rw [key]
  norm_num

/-! ### The sequential remaining-count reference process (O2 connection)

The uniform fixed-cut interleaving reference word law used above is stated
*explicitly*: every legal word carries `1/C(l+r,l)`.  This section connects it
to the **sequential remaining-count reference process** — the forced-tail
reference source that, with `l'` LEFT and `r'` RIGHT cards remaining, draws
LEFT with probability `l'/(l'+r')` (never a constant `p`).  The main theorem
`refWordMass_eq` evaluates the process fold in closed form: every word whose
LEFT count is `lcount` gets mass `lcount!·(n-lcount)!/n! = 1/C(n,lcount)`,
and every count-mismatched word gets mass `0`.  Then
`refWordLaw_eq_uniformInterleaving` and
`referenceProcessKernel_eq_referenceKernel` identify the resulting word law
and ordered-deck kernel with the explicit uniform fixed-cut reference
objects. -/

/-- The sequential remaining-count reference source probability: with `lp`
LEFT and `rp` RIGHT cards remaining, draw LEFT with probability
`lp/(lp+rp)`. -/
def refPl (lp rp : Nat) : Rat := (lp : Rat) / ((lp + rp : Nat) : Rat)

/-- `refPl` lies in `[0,1]`. -/
theorem refPl_mem (lp rp : Nat) : 0 ≤ refPl lp rp ∧ refPl lp rp ≤ 1 := by
  by_cases h : lp + rp = 0
  · have h0 : refPl lp rp = 0 := by
      simp only [refPl, h, Nat.cast_zero, div_zero]
    rw [h0]
    exact ⟨by norm_num, by norm_num⟩
  · have hpos : (0 : Rat) < ((lp + rp : Nat) : Rat) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    constructor
    · simp only [refPl]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos)
    · simp only [refPl]
      rw [div_le_one hpos]
      exact_mod_cast Nat.le_add_right lp rp

/-- With `l ≤ n` cards total, the remaining-count LEFT probability is
`l/n`. -/
theorem refPl_eq (l n : Nat) (hl : l ≤ n) : refPl l (n - l) = (l : Rat) / (n : Rat) := by
  rw [refPl, show l + (n - l) = n from Nat.add_sub_of_le hl]

/-- The sequential remaining-count reference word mass: the forced-tail
recursion with remaining-count LEFT probability `l'/(l'+r')`, defined by
well-founded recursion on the word length. -/
def refWordMass (n l : Nat) : (Fin n → Fin 2) → Rat :=
  if hn : n = 0 then
    fun w => if l = 0 then 1 else 0
  else if hl0 : l = 0 then
    fun w => if w = allZero n then 1 else 0
  else if hln : l = n then
    fun w => if w = allOne n then 1 else 0
  else
    fun w =>
      if w ⟨0, by omega⟩ = 1 then
        refPl l (n - l) * refWordMass (n - 1) (l - 1) (dropHead n (by omega) w)
      else
        (1 - refPl l (n - l)) * refWordMass (n - 1) l (dropHead n (by omega) w)
termination_by n
decreasing_by
  · exact Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos
  · exact Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos

theorem refWordMass_succ (m l : Nat) (hl0 : ¬l = 0) (hln : ¬l = m + 1)
    (w : Fin (m + 1) → Fin 2) :
    refWordMass (m + 1) l w =
      if w ⟨0, by omega⟩ = 1 then
        refPl l (m + 1 - l) * refWordMass m (l - 1) (dropHead (m + 1) (by omega) w)
      else
        (1 - refPl l (m + 1 - l)) * refWordMass m l (dropHead (m + 1) (by omega) w) := by
  by_cases hw : w ⟨0, by omega⟩ = 1
  · conv_lhs => unfold refWordMass
    split
    · omega
    · simp only []
      rw [ite_eq_left hw]
      rfl
  · conv_lhs => unfold refWordMass
    split
    · omega
    · simp only []
      rw [ite_eq_right hw]
      rfl

theorem refWordMass_lzero (m : Nat) (w : Fin (m + 1) → Fin 2) :
    refWordMass (m + 1) 0 w = if w = allZero (m + 1) then 1 else 0 := by
  unfold refWordMass
  simp

theorem refWordMass_lfull (m : Nat) (w : Fin (m + 1) → Fin 2) :
    refWordMass (m + 1) (m + 1) w = if w = allOne (m + 1) then 1 else 0 := by
  unfold refWordMass
  simp

/-- A word with zero LEFT (`1`) bits is all-zero. -/
theorem allZero_of_card_filter_eq_zero (n : Nat) (v : Fin n → Fin 2)
    (hc : (Finset.univ.filter (fun i : Fin n => v i = 1)).card = 0) :
    v = allZero n := by
  funext i
  have hi : v i ≠ 1 := by
    intro h1
    have hpos : 0 < (Finset.univ.filter (fun i : Fin n => v i = 1)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩⟩
    omega
  rcases fin2_eq_zero_or_one (v i) with h | h
  · exact h
  · exact absurd h hi

/-- A word whose LEFT-bit count is the full length is all-one. -/
theorem allOne_of_card_filter_eq (n : Nat) (v : Fin n → Fin 2)
    (hc : (Finset.univ.filter (fun i : Fin n => v i = 1)).card = n) :
    v = allOne n := by
  cases n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ k =>
    funext i
    by_contra hne
    have hi0 : v i = 0 := by
      rcases fin2_eq_zero_or_one (v i) with h | h
      · exact h
      · exact absurd h hne
    have hsub : (Finset.univ.filter (fun j : Fin (k + 1) => v j = 1))
        ⊆ Finset.univ.erase i := by
      intro j hj
      have hj1 : v j = 1 := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_erase]
      exact ⟨fun hji => by
        have hvi1 : v i = 1 := by rw [← hji]; exact hj1
        rw [hi0] at hvi1
        exact absurd hvi1 (by decide), Finset.mem_univ j⟩
    have hle : (Finset.univ.filter (fun j : Fin (k + 1) => v j = 1)).card
        ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
    have herase : (Finset.univ.erase i).card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    omega

/-- The reference path probability identity: `l!·r!/(l+r)! = 1/C(l+r,l)`. -/
theorem ref_factorial_eq_invChoose (l r : Nat) :
    (Nat.factorial l : Rat) * (Nat.factorial r : Rat) / (Nat.factorial (l + r) : Rat)
      = 1 / (Nat.choose (l + r) l : Rat) := by
  have hcm : Nat.choose (l + r) l * Nat.factorial l * Nat.factorial r = Nat.factorial (l + r) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right l r)
    have hsub : l + r - l = r := Nat.add_sub_cancel_left l r
    rw [hsub] at h
    exact h
  have hneC : (Nat.choose (l + r) l : Rat) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (Nat.le_add_right l r)))
  have hneF : (Nat.factorial (l + r) : Rat) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_div_iff hneF hneC]
  have hcmR : (Nat.factorial l : Rat) * (Nat.factorial r : Rat) * (Nat.choose (l + r) l : Rat)
      = (Nat.factorial (l + r) : Rat) := by
    have h' : ((Nat.choose (l + r) l * Nat.factorial l * Nat.factorial r : Nat) : Rat)
        = ((Nat.factorial (l + r) : Nat) : Rat) := by exact_mod_cast hcm
    push_cast at h'
    have hre : (Nat.factorial l : Rat) * (Nat.factorial r : Rat) * (Nat.choose (l + r) l : Rat)
        = (Nat.choose (l + r) l : Rat) * (Nat.factorial l : Rat) * (Nat.factorial r : Rat) := by
      ring
    rw [hre, h']
  rw [hcmR]
  ring

/-- **Closed form of the sequential remaining-count reference process.**  With
`lcount` LEFT cards among `n`, the process assigns each word whose LEFT count
is `lcount` the mass `lcount!·(n-lcount)!/n!` — the reference path
probability `1/C(n,lcount)` — and every count-mismatched word mass `0`. -/
theorem refWordMass_eq :
    ∀ (n lcount : Nat), lcount ≤ n → ∀ (w : Fin n → Fin 2),
      refWordMass n lcount w =
        if (Finset.univ.filter (fun i : Fin n => w i = 1)).card = lcount
          then (Nat.factorial lcount : Rat) * (Nat.factorial (n - lcount) : Rat)
            / (Nat.factorial n : Rat)
          else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lcount hle w
    cases n with
    | zero =>
      have hl : lcount = 0 := Nat.le_zero.mp hle
      subst hl
      have heq : refWordMass 0 0 w = if (0 : Nat) = 0 then (1:Rat) else 0 := by
        unfold refWordMass
        simp
      have hcount : (Finset.univ.filter (fun i : Fin 0 => w i = 1)).card = 0 := by
        simp
      rw [heq, hcount]
      simp
    | succ m =>
      by_cases hl0 : lcount = 0
      · subst hl0
        rw [refWordMass_lzero m w]
        by_cases hw : w = allZero (m + 1)
        · rw [ite_eq_left hw]
          have h0 : (Finset.univ.filter (fun i : Fin (m + 1) => w i = 1)).card = 0 := by
            rw [hw]
            simp [allZero]
          rw [ite_eq_left h0]
          have hne : (Nat.factorial (m + 1) : Rat) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have h01 : (Nat.factorial 0 : Rat) = 1 := by simp
          have hsub0 : m + 1 - 0 = m + 1 := by omega
          rw [h01, hsub0, one_mul]
          exact (div_self hne).symm
        · rw [ite_eq_right hw]
          have hne : (Finset.univ.filter (fun i : Fin (m + 1) => w i = 1)).card ≠ 0 := by
            intro h
            apply hw
            exact allZero_of_card_filter_eq_zero (m + 1) w h
          rw [ite_eq_right hne]
      · by_cases hln : lcount = m + 1
        · subst hln
          rw [refWordMass_lfull m w]
          by_cases hw : w = allOne (m + 1)
          · rw [ite_eq_left hw]
            have h1 : (Finset.univ.filter (fun i : Fin (m + 1) => w i = 1)).card = m + 1 := by
              rw [hw]
              simp [allOne]
            rw [ite_eq_left h1]
            have hne : (Nat.factorial (m + 1) : Rat) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hsub : m + 1 - (m + 1) = 0 := by omega
            have h01 : (Nat.factorial 0 : Rat) = 1 := by simp
            rw [hsub, h01, mul_one]
            exact (div_self hne).symm
          · rw [ite_eq_right hw]
            have hne : (Finset.univ.filter (fun i : Fin (m + 1) => w i = 1)).card ≠ m + 1 := by
              intro h
              apply hw
              exact allOne_of_card_filter_eq (m + 1) w h
            rw [ite_eq_right hne]
        · -- generic case: `0 < lcount < m + 1`; recurse on the tail word
          have hpos : 0 < lcount := Nat.pos_of_ne_zero hl0
          rw [refWordMass_succ m lcount hl0 hln w]
          have hfeq : Finset.univ.filter (fun j : Fin m => dropHead (m + 1) (by omega) w j = 1)
              = Finset.univ.filter (fun j : Fin m => w (Fin.succ j) = 1) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dropHead_eq_succ m w j]
          have hsplit := onesCount_split_head m w
          have hm1 : ((m + 1 : Nat) : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          by_cases hw0 : w ⟨0, by omega⟩ = 1
          · -- head LEFT: draw probability `lcount/(m+1)`, tail count `lcount - 1`
            have hw0' : w (0 : Fin (m + 1)) = 1 := by
              have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := by
                apply Fin.ext
                simp
              rw [h0] at hw0
              exact hw0
            have hite : (if w (0 : Fin (m + 1)) = 1 then (1:Nat) else 0) = 1 :=
              ite_eq_left hw0'
            rw [hite] at hsplit
            rw [← hfeq] at hsplit
            rw [ite_eq_left hw0]
            rw [refPl_eq lcount (m + 1) (by omega)]
            have ihL := ih m (by omega) (lcount - 1) (by omega)
              (dropHead (m + 1) (by omega) w)
            rw [ihL]
            by_cases hw : (Finset.univ.filter (fun i : Fin (m + 1) => w i = 1)).card = lcount
            · have hct :
                  (Finset.univ.filter
                    (fun j : Fin m => dropHead (m + 1) (by omega) w j = 1)).card
                    = lcount - 1 := by omega
              rw [ite_eq_left hct, ite_eq_left hw]
              -- algebra: `(lcount/(m+1)) · ((lcount-1)!·(m-(lcount-1))!/m!)`
              --        = `(lcount!·(m+1-lcount)!)/(m+1)!`
              have h1 : (Nat.factorial lcount : Rat)
                  = (lcount : Rat) * (Nat.factorial (lcount - 1) : Rat) := by
                cases lcount with
                | zero => omega
                | succ k =>
                  have hf : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k :=
                    Nat.factorial_succ k
                  have hsub : k + 1 - 1 = k := by omega
                  rw [hsub, hf, ← Nat.cast_mul]
              have h2 : (Nat.factorial (m + 1) : Rat)
                  = ((m + 1 : Nat) : Rat) * (Nat.factorial m : Rat) := by
                rw [Nat.factorial_succ, ← Nat.cast_mul]
              have hexp : m + 1 - lcount = m - (lcount - 1) := by omega
              have hmfact : (Nat.factorial m : Rat) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
              rw [hexp, h1, h2]
              field_simp
            · have hct :
                  (Finset.univ.filter
                    (fun j : Fin m => dropHead (m + 1) (by omega) w j = 1)).card
                    ≠ lcount - 1 := by omega
              rw [ite_eq_right hct, ite_eq_right hw]
              simp
          · -- head RIGHT: draw probability `(m+1-lcount)/(m+1)`, tail count `lcount`
            rw [ite_eq_right hw0]
            rw [refPl_eq lcount (m + 1) (by omega)]
            have ihR := ih m (by omega) lcount (by omega)
              (dropHead (m + 1) (by omega) w)
            rw [ihR]
            have hw0' : w (0 : Fin (m + 1)) = 0 := by
              have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := by
                apply Fin.ext
                simp
              rw [h0] at hw0
              rcases fin2_eq_zero_or_one (w 0) with hz | hz
              · exact hz
              · exact absurd hz hw0
            have hite : (if w (0 : Fin (m + 1)) = 1 then (1:Nat) else 0) = 0 :=
              ite_eq_right (by rw [hw0']; decide)
            rw [hite] at hsplit
            rw [← hfeq] at hsplit
            by_cases hw : (Finset.univ.filter (fun i : Fin (m + 1) => w i = 1)).card = lcount
            · have hct :
                  (Finset.univ.filter
                    (fun j : Fin m => dropHead (m + 1) (by omega) w j = 1)).card
                    = lcount := by omega
              rw [ite_eq_left hct, ite_eq_left hw]
              -- algebra: `((m+1-lcount)/(m+1)) · (lcount!·(m-lcount)!/m!)`
              --        = `(lcount!·(m+1-lcount)!)/(m+1)!`
              have hcast : ((m + 1 - lcount : Nat) : Rat)
                  = ((m + 1 : Nat) : Rat) - (lcount : Rat) := by
                have h1 : lcount + (m + 1 - lcount) = m + 1 := by
                  have := Nat.sub_add_cancel (show lcount ≤ m + 1 by omega)
                  omega
                have h2 : ((lcount : Rat) + ((m + 1 - lcount : Nat) : Rat))
                    = ((m + 1 : Nat) : Rat) := by
                  exact_mod_cast h1
                linarith
              have hsub : (1 : Rat) - (lcount : Rat) / ((m + 1 : Nat) : Rat)
                  = ((m + 1 - lcount : Nat) : Rat) / ((m + 1 : Nat) : Rat) := by
                rw [hcast, sub_div, div_self hm1]
              have hfac : (Nat.factorial (m + 1 - lcount) : Rat)
                  = ((m + 1 - lcount : Nat) : Rat) * (Nat.factorial (m - lcount) : Rat) := by
                have hmx : m + 1 - lcount = (m - lcount) + 1 := by omega
                rw [hmx, Nat.factorial_succ, ← Nat.cast_mul]
              have h2 : (Nat.factorial (m + 1) : Rat)
                  = ((m + 1 : Nat) : Rat) * (Nat.factorial m : Rat) := by
                rw [Nat.factorial_succ, ← Nat.cast_mul]
              have hmfact : (Nat.factorial m : Rat) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
              rw [hsub, hfac, h2]
              field_simp
            · have hct :
                  (Finset.univ.filter
                    (fun j : Fin m => dropHead (m + 1) (by omega) w j = 1)).card
                    ≠ lcount := by omega
              rw [ite_eq_right hct, ite_eq_right hw]
              simp

/-- Every `refWordMass` value is nonnegative. -/
theorem refWordMass_nonneg (n l : Nat) (hle : l ≤ n) (w : Fin n → Fin 2) :
    0 ≤ refWordMass n l w := by
  rw [refWordMass_eq n l hle w]
  split <;> positivity

/-- The sequential remaining-count reference word masses sum to one. -/
theorem refWordMass_sum (l r : Nat) :
    ∑ w : Fin (l + r) → Fin 2, refWordMass (l + r) l w = 1 := by
  have hconv : ∀ w : Fin (l + r) → Fin 2,
      refWordMass (l + r) l w
        = (if legalWord l r w
            then (Nat.factorial l : Rat) * (Nat.factorial r : Rat)
              / (Nat.factorial (l + r) : Rat)
            else 0) := by
    intro w
    by_cases hw : legalWord l r w
    · rw [ite_eq_left hw]
      have hcard : (Finset.univ.filter (fun i : Fin (l + r) => w i = 1)).card = l := hw
      rw [refWordMass_eq (l + r) l (Nat.le_add_right l r) w, ite_eq_left hcard,
        Nat.add_sub_cancel_left]
    · rw [ite_eq_right hw]
      have hcard : (Finset.univ.filter (fun i : Fin (l + r) => w i = 1)).card ≠ l := hw
      rw [refWordMass_eq (l + r) l (Nat.le_add_right l r) w, ite_eq_right hcard]
  calc ∑ w : Fin (l + r) → Fin 2, refWordMass (l + r) l w
      = ∑ w : Fin (l + r) → Fin 2,
          (if legalWord l r w
            then (Nat.factorial l : Rat) * (Nat.factorial r : Rat)
              / (Nat.factorial (l + r) : Rat)
            else 0) := by
        apply Finset.sum_congr rfl
        intro w _
        exact hconv w
  _ = ((Finset.univ.filter (fun w : Fin (l + r) → Fin 2 => legalWord l r w)).card : Rat)
      * ((Nat.factorial l : Rat) * (Nat.factorial r : Rat) / (Nat.factorial (l + r) : Rat)) := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
  _ = (Nat.choose (l + r) l : Rat)
      * ((Nat.factorial l : Rat) * (Nat.factorial r : Rat) / (Nat.factorial (l + r) : Rat)) := by
    rw [card_legalWords l r]
  _ = 1 := by
    have hneC : (Nat.choose (l + r) l : Rat) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (Nat.le_add_right l r)))
    rw [ref_factorial_eq_invChoose l r]
    field_simp

/-- The legal-word-restricted sequential reference masses still sum to one
(illegal words carry zero mass anyway). -/
theorem sum_legalWord_refWordMass (l r : Nat) :
    ∑ w : Fin (l + r) → Fin 2,
      (if legalWord l r w then refWordMass (l + r) l w else 0) = 1 := by
  calc ∑ w : Fin (l + r) → Fin 2,
        (if legalWord l r w then refWordMass (l + r) l w else 0)
      = ∑ w : Fin (l + r) → Fin 2, refWordMass (l + r) l w := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : legalWord l r w
        · rw [ite_eq_left hw]
        · rw [ite_eq_right hw]
          have hcard : (Finset.univ.filter (fun i : Fin (l + r) => w i = 1)).card ≠ l := hw
          rw [refWordMass_eq (l + r) l (Nat.le_add_right l r) w, ite_eq_right hcard]
    _ = 1 := refWordMass_sum l r

/-- The sequential remaining-count reference word law (computable): the
forced-tail process with remaining-count LEFT probability. -/
def refWordLaw (l r : Nat) (_hl : 0 < l) (_hr : 0 < r) :
    Dist (Fin (l + r) → Fin 2) :=
  distOfFun (refWordMass (l + r) l)
    (fun w => refWordMass_nonneg (l + r) l (Nat.le_add_right l r) w)
    (refWordMass_sum l r)

/-- The mass function of the sequential reference word law. -/
theorem refWordLaw_mass (l r : Nat) (hl : 0 < l) (hr : 0 < r)
    (w : Fin (l + r) → Fin 2) :
    Dist.mass (refWordLaw l r hl hr) w =
      if legalWord l r w then (1 : Rat) / (Nat.choose (l + r) l : Rat) else 0 := by
  show refWordMass (l + r) l w =
      if legalWord l r w then (1 : Rat) / (Nat.choose (l + r) l : Rat) else 0
  by_cases hw : legalWord l r w
  · rw [ite_eq_left hw]
    have hcard : (Finset.univ.filter (fun i : Fin (l + r) => w i = 1)).card = l := hw
    rw [refWordMass_eq (l + r) l (Nat.le_add_right l r) w, ite_eq_left hcard,
      Nat.add_sub_cancel_left]
    exact ref_factorial_eq_invChoose l r
  · rw [ite_eq_right hw]
    have hcard : (Finset.univ.filter (fun i : Fin (l + r) => w i = 1)).card ≠ l := hw
    rw [refWordMass_eq (l + r) l (Nat.le_add_right l r) w, ite_eq_right hcard]

/-- **The O2 connection.**  The sequential remaining-count reference process
generates exactly the uniform fixed-cut interleaving reference word law: with
remaining-count LEFT probability `l'/(l'+r')`, every complete legal
interleaving has probability `1/C(l+r,l)`, matching the explicit uniform
fixed-cut reference. -/
theorem refWordLaw_eq_uniformInterleaving (l r : Nat) (hl : 0 < l) (hr : 0 < r) :
    refWordLaw l r hl hr = uniformInterleavingWordLaw l r hl hr := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro w
  show Dist.mass (refWordLaw l r hl hr) w =
      Dist.mass (uniformInterleavingWordLaw l r hl hr) w
  rw [refWordLaw_mass l r hl hr w]
  rfl

/-- **The sequential remaining-count reference ordered-deck kernel.**  From a
start deck `x`, draw a word from the sequential remaining-count reference
process and output `x ∘ posMap w`; the process assigns zero mass to every
count-mismatched word, so each row is supported on legal interleavings. -/
def referenceProcessKernel (l r : Nat) (hl : 0 < l) (_hr : 0 < r) :
    FiniteKernel (Deck (l + r)) (Deck (l + r)) :=
  fun x => distOfFun
    (fun z => ∑ w : Fin (l + r) → Fin 2,
      if interleaveFun l r hl x w = ⇑z
        then (if legalWord l r w then refWordMass (l + r) l w else 0)
        else 0)
    (fun _ => Finset.sum_nonneg (fun w _ => by
      split
      · split
        · exact refWordMass_nonneg (l + r) l (Nat.le_add_right l r) w
        · exact le_refl 0
      · exact le_refl 0))
    (by
      rw [Finset.sum_comm]
      have inner : ∀ w : Fin (l + r) → Fin 2,
          ∑ z : Deck (l + r),
            (if interleaveFun l r hl x w = ⇑z
              then (if legalWord l r w then refWordMass (l + r) l w else 0)
              else 0)
          = (if legalWord l r w then refWordMass (l + r) l w else 0) := by
        intro w
        by_cases hw : legalWord l r w
        · rw [ite_eq_left hw]
          exact sum_fiber_interleave l r hl x w hw _
        · have h0 : (if legalWord l r w
              then refWordMass (l + r) l w else (0:Rat)) = 0 :=
            ite_eq_right hw
          rw [h0]
          exact Finset.sum_eq_zero (fun _ _ => by split <;> rfl)
      simp only [inner]
      exact sum_legalWord_refWordMass l r)

/-- **The sequential reference kernel is the uniform fixed-cut reference
kernel.**  The remaining-count reference process and the explicit uniform
fixed-cut interleaving kernel are the same ordered-deck kernel: each legal
word carries `1/C(l+r,l)` under both, and every illegal word carries zero. -/
theorem referenceProcessKernel_eq_referenceKernel (l r : Nat) (hl : 0 < l) (hr : 0 < r) :
    referenceProcessKernel l r hl hr = referenceKernel l r hl hr := by
  funext x
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro z
  show (∑ w : Fin (l + r) → Fin 2,
        if interleaveFun l r hl x w = ⇑z
          then (if legalWord l r w then refWordMass (l + r) l w else 0)
          else 0)
      = (∑ w : Fin (l + r) → Fin 2,
        if interleaveFun l r hl x w = ⇑z
          then (if legalWord l r w then (1 : Rat) / (Nat.choose (l + r) l : Rat) else 0)
          else 0)
  apply Finset.sum_congr rfl
  intro w _
  by_cases hz : interleaveFun l r hl x w = ⇑z
  · rw [ite_eq_left hz, ite_eq_left hz]
    by_cases hw : legalWord l r w
    · rw [ite_eq_left hw, ite_eq_left hw]
      have hcard : (Finset.univ.filter (fun i : Fin (l + r) => w i = 1)).card = l := hw
      rw [refWordMass_eq (l + r) l (Nat.le_add_right l r) w, ite_eq_left hcard,
        Nat.add_sub_cancel_left]
      exact ref_factorial_eq_invChoose l r
    · rw [ite_eq_right hw, ite_eq_right hw]
  · rw [ite_eq_right hz, ite_eq_right hz]

/-- **2+2 sanity pin (computable).**  The sequential remaining-count process
at `l = r = 2` assigns each of the six legal words mass `1/6 = 1/C(4,2)`, and
zero to count-mismatched words. -/
theorem ref_word_pin22 :
    refWordMass 4 2 cf22w1100 = 1 / 6 ∧
    refWordMass 4 2 cf22w0011 = 1 / 6 ∧
    refWordMass 4 2 cf22w1001 = 1 / 6 ∧
    refWordMass 4 2 cf22w0110 = 1 / 6 ∧
    refWordMass 4 2 cf22w1010 = 1 / 6 ∧
    refWordMass 4 2 cf22w0101 = 1 / 6 ∧
    refWordMass 4 2 (fun _ => 0) = 0 ∧
    refWordMass 4 2 (allOne 4) = 0 := by
  native_decide

end FiniteDeck
end Shufflemath