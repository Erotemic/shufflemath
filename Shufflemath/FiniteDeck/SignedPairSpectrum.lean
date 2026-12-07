module

public import Shufflemath.FiniteDeck.SubsetExchange
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# Signed-pair eigenfunctions for the Bernoulli–Laplace exchange

This module begins the signed-pair route to the complete higher-mode spectrum
of the two-pile `k`-exchange (see
`docs/planning/proof-strategies/2026-12-05-signed-pair-spectrum-after-2313c7d.md`).

Fix `j ≤ d = min(m, N-m, r, N-r)` disjoint ordered pairs of cards
`(a_i, b_i)`, `i : Fin j`, with `a_i` marked and `b_i` unmarked.  Because the
marked set is the first `r` cards, the canonical choice is
`a_i = i` and `b_i = r + i`, valid under `j ≤ r` and `r + j ≤ N`.

The signed mode function is the exact rational function

```
signedMode S = ∏_{i : Fin j} ( 1[a_i ∈ S] - 1[b_i ∈ S] ),
```

which is `0` unless every selected pair is split across the two piles, and
otherwise `±1`.  These are the microscopic eigenfunctions of the exchange
kernel: the eigenvalue for mode `j` is the Johnson-form sum
`blEigenvalue N m k j` (in `Shufflemath.BernoulliLaplaceSpectrum`).

This file establishes the algebraic foundation: the pairing, the mode function,
and its exact vanishing criterion.  The eigenfunction identity itself is the
next step.
-/

/-- The `i`-th marked partner of the signed pairing: card `i` (one of the first
`r` cards).  Valid as a `Fin N` card under `j ≤ r ≤ N`. -/
def pairA (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (i : Fin j) : Fin N :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans hj hr)⟩

/-- The `i`-th unmarked partner of the signed pairing: card `r + i` (one of the
cards after the first `r`).  Valid as a `Fin N` card under `r + j ≤ N`. -/
def pairB (N r j : Nat) (hjN : r + j ≤ N) (i : Fin j) : Fin N :=
  ⟨r + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt r) hjN⟩

/-- The signed-pair factor at index `i`: the signed difference of the pile
membership indicators of the two partners `pairA i`, `pairB i`.  Each factor is
`1`, `-1`, or `0`. -/
def signedModeFactor (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) (i : Fin j) : Rat :=
  (if (pairA N r j hr hj i) ∈ S then (1 : Rat) else 0) -
    (if (pairB N r j hjN i) ∈ S then (1 : Rat) else 0)

/-- The signed mode function of level `j`: the product over the `j` selected
pairs of the signed difference of pile-membership indicators.  It is `0` unless
every pair is split across the two piles, and `±1` otherwise. -/
def signedMode (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) : Rat :=
  ∏ i : Fin j, signedModeFactor N r j hr hj hjN S i

/-- The signed mode at level `0` is the empty product, i.e. constantly `1`.  The
bounds `hj`, `hjN` are kept as variables so the lemma unifies with any
instantiation (in particular the `j = 0` guards of `blProjectedMode`). -/
theorem signedMode_zero (N r : Nat) (hr : r ≤ N) (hj : 0 ≤ r) (hjN : r + 0 ≤ N)
    (S : Finset (Fin N)) : signedMode N r 0 hr hj hjN S = 1 := by
  simp only [signedMode]
  refine Finset.prod_eq_one (fun i _ => ?_)
  exact absurd i.isLt (Nat.not_lt_zero _)

/-- Each signed-pair factor is `0` exactly when the pair is *not* split, i.e.
when both partners lie in `S` or both lie outside `S`. -/
theorem signedModeFactor_eq_zero (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (S : Finset (Fin N)) (i : Fin j) :
    signedModeFactor N r j hr hj hjN S i = 0 ↔
      ((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)) := by
  by_cases ha : (pairA N r j hr hj i) ∈ S <;> by_cases hb : (pairB N r j hjN i) ∈ S <;>
    simp [signedModeFactor, ha, hb]

/-- The signed mode vanishes exactly when some selected pair is unsplit. -/
theorem signedMode_eq_zero (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) :
    signedMode N r j hr hj hjN S = 0 ↔
      ∃ i : Fin j, (pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S) := by
  rw [signedMode, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (signedModeFactor_eq_zero N r j hr hj hjN S i).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (signedModeFactor_eq_zero N r j hr hj hjN S i).mpr hi⟩

/-- The signed mode is nonzero exactly when every selected pair is split. -/
theorem signedMode_ne_zero (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) :
    signedMode N r j hr hj hjN S ≠ 0 ↔
      ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)) := by
  simp only [ne_eq, signedMode_eq_zero, not_exists]

/-- The two partners of a selected pair are distinct cards: the marked card
`i` and the unmarked card `r + i` differ (a pair index forces `r ≥ 1`). -/
theorem pairA_ne_pairB (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (i : Fin j) : pairA N r j hr hj i ≠ pairB N r j hjN i := by
  intro h
  have hv : (pairA N r j hr hj i).val = (pairB N r j hjN i).val := congrArg Fin.val h
  have h1 : (pairA N r j hr hj i).val = i.val := rfl
  have h2 : (pairB N r j hjN i).val = r + i.val := rfl
  rw [h1, h2] at hv
  have hij : i.val < j := i.isLt
  omega

/-- Membership of the marked partner `pairA i` in the image of `T` under the
pair transposition: it lies in the image exactly when its partner `pairB i`
lies in `T`. -/
theorem mem_image_swap_pairA (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (i : Fin j) (T : Finset (Fin N)) :
    (pairA N r j hr hj i) ∈
      Finset.image (Equiv.swap (pairA N r j hr hj i) (pairB N r j hjN i)) T ↔
    (pairB N r j hjN i) ∈ T := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hx' : x = pairB N r j hjN i := by
      have := Equiv.swap_apply_eq_iff.mp hxe
      rw [Equiv.swap_apply_left] at this
      exact this
    rw [← hx']; exact hx
  · intro hx
    exact ⟨pairB N r j hjN i, hx,
      Equiv.swap_apply_right (pairA N r j hr hj i) (pairB N r j hjN i)⟩

/-- Membership of the unmarked partner `pairB i` in the image of `T` under the
pair transposition: it lies in the image exactly when its partner `pairA i`
lies in `T`. -/
theorem mem_image_swap_pairB (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (i : Fin j) (T : Finset (Fin N)) :
    (pairB N r j hjN i) ∈
      Finset.image (Equiv.swap (pairA N r j hr hj i) (pairB N r j hjN i)) T ↔
    (pairA N r j hr hj i) ∈ T := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hx' : x = pairA N r j hr hj i := by
      have := Equiv.swap_apply_eq_iff.mp hxe
      rw [Equiv.swap_apply_right] at this
      exact this
    rw [← hx']; exact hx
  · intro hx
    exact ⟨pairA N r j hr hj i, hx,
      Equiv.swap_apply_left (pairA N r j hr hj i) (pairB N r j hjN i)⟩

/-- The pair transposition negates the `i`-th signed factor: swapping the two
partners of pair `i` flips that factor's sign. -/
theorem signedModeFactor_image_swap (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (i : Fin j) (T : Finset (Fin N)) :
    signedModeFactor N r j hr hj hjN
        (Finset.image (Equiv.swap (pairA N r j hr hj i) (pairB N r j hjN i)) T) i =
      -signedModeFactor N r j hr hj hjN T i := by
  have hA := mem_image_swap_pairA N r j hr hj hjN i T
  have hB := mem_image_swap_pairB N r j hr hj hjN i T
  simp only [signedModeFactor, hA, hB]
  ring

/-- For `l ≠ i`, the pair transposition fixes the marked card `pairA l` (it is
neither `pairA i` nor `pairB i`). -/
theorem swap_pairA_of_ne (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (i l : Fin j) (hli : l ≠ i) :
    Equiv.swap (pairA N r j hr hj i) (pairB N r j hjN i) (pairA N r j hr hj l) =
      pairA N r j hr hj l := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    apply hli
    have hv : (pairA N r j hr hj l).val = (pairA N r j hr hj i).val := congrArg Fin.val h
    have h1 : (pairA N r j hr hj l).val = l.val := rfl
    have h2 : (pairA N r j hr hj i).val = i.val := rfl
    rw [h1, h2] at hv
    exact Fin.eq_of_val_eq hv
  · intro h
    have hv : (pairA N r j hr hj l).val = (pairB N r j hjN i).val := congrArg Fin.val h
    have h1 : (pairA N r j hr hj l).val = l.val := rfl
    have h2 : (pairB N r j hjN i).val = r + i.val := rfl
    rw [h1, h2] at hv
    have hlj : l.val < j := l.isLt
    have hij : i.val < j := i.isLt
    omega

/-- For `l ≠ i`, the pair transposition fixes the unmarked card `pairB l`. -/
theorem swap_pairB_of_ne (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (i l : Fin j) (hli : l ≠ i) :
    Equiv.swap (pairA N r j hr hj i) (pairB N r j hjN i) (pairB N r j hjN l) =
      pairB N r j hjN l := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    have hv : (pairB N r j hjN l).val = (pairA N r j hr hj i).val := congrArg Fin.val h
    have h1 : (pairB N r j hjN l).val = r + l.val := rfl
    have h2 : (pairA N r j hr hj i).val = i.val := rfl
    rw [h1, h2] at hv
    have hlj : l.val < j := l.isLt
    have hij : i.val < j := i.isLt
    omega
  · intro h
    apply hli
    have hv : (pairB N r j hjN l).val = (pairB N r j hjN i).val := congrArg Fin.val h
    have h1 : (pairB N r j hjN l).val = r + l.val := rfl
    have h2 : (pairB N r j hjN i).val = r + i.val := rfl
    rw [h1, h2] at hv
    exact Fin.eq_of_val_eq (by omega)

/-- For `l ≠ i`, the pair transposition fixes the `l`-th signed factor: it
neither moves the two partners of pair `l` nor changes their indicators. -/
theorem signedModeFactor_image_swap_of_ne (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (i l : Fin j) (hli : l ≠ i) (T : Finset (Fin N)) :
    signedModeFactor N r j hr hj hjN
        (Finset.image (Equiv.swap (pairA N r j hr hj i) (pairB N r j hjN i)) T) l =
      signedModeFactor N r j hr hj hjN T l := by
  have hfixA := swap_pairA_of_ne N r j hr hj hjN i l hli
  have hfixB := swap_pairB_of_ne N r j hr hj hjN i l hli
  have hA : (pairA N r j hr hj l) ∈
      Finset.image (Equiv.swap (pairA N r j hr hj i) (pairB N r j hjN i)) T ↔
    (pairA N r j hr hj l) ∈ T := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hxe⟩
      have hx' : x = pairA N r j hr hj l := by
        have := Equiv.swap_apply_eq_iff.mp hxe
        rw [hfixA] at this
        exact this
      rw [← hx']; exact hx
    · intro hx
      exact ⟨pairA N r j hr hj l, hx, hfixA⟩
  have hB : (pairB N r j hjN l) ∈
      Finset.image (Equiv.swap (pairA N r j hr hj i) (pairB N r j hjN i)) T ↔
    (pairB N r j hjN l) ∈ T := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hxe⟩
      have hx' : x = pairB N r j hjN l := by
        have := Equiv.swap_apply_eq_iff.mp hxe
        rw [hfixB] at this
        exact this
      rw [← hx']; exact hx
    · intro hx
      exact ⟨pairB N r j hjN l, hx, hfixB⟩
  simp only [signedModeFactor, hA, hB]

/-- The pair transposition negates the whole signed mode: swapping the two
partners of pair `i` flips the sign of `signedMode`. -/
theorem signedMode_image_swap_neg (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (i : Fin j) (T : Finset (Fin N)) :
    signedMode N r j hr hj hjN
        (Finset.image (Equiv.swap (pairA N r j hr hj i) (pairB N r j hjN i)) T) =
      -signedMode N r j hr hj hjN T := by
  set σ := Equiv.swap (pairA N r j hr hj i) (pairB N r j hjN i)
  have hfi := signedModeFactor_image_swap N r j hr hj hjN i T
  have hfl (l : Fin j) (hl : l ≠ i) :
      signedModeFactor N r j hr hj hjN (Finset.image σ T) l =
        signedModeFactor N r j hr hj hjN T l :=
    signedModeFactor_image_swap_of_ne N r j hr hj hjN i l hl T
  have hprod : ∏ l ∈(Finset.univ : Finset (Fin j)).erase i,
      signedModeFactor N r j hr hj hjN (Finset.image σ T) l =
    ∏ l ∈(Finset.univ : Finset (Fin j)).erase i,
      signedModeFactor N r j hr hj hjN T l :=
    Finset.prod_congr rfl fun l hl => hfl l (Finset.mem_erase.mp hl).1
  calc signedMode N r j hr hj hjN (Finset.image σ T)
      = signedModeFactor N r j hr hj hjN (Finset.image σ T) i *
          ∏ l ∈(Finset.univ : Finset (Fin j)).erase i,
            signedModeFactor N r j hr hj hjN (Finset.image σ T) l := by
        rw [signedMode, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    _ = (-signedModeFactor N r j hr hj hjN T i) *
          ∏ l ∈(Finset.univ : Finset (Fin j)).erase i,
            signedModeFactor N r j hr hj hjN T l := by
        rw [hfi, hprod]
    _ = -(signedModeFactor N r j hr hj hjN T i *
          ∏ l ∈(Finset.univ : Finset (Fin j)).erase i,
            signedModeFactor N r j hr hj hjN T l) := by ring
    _ = -signedMode N r j hr hj hjN T := by
        rw [signedMode, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

end FiniteDeck
end Shufflemath