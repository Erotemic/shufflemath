module

public import Shufflemath.FiniteDeck.SubsetExchange
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Basic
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

/-- The signed mode function of level `j`: the product over the `j` selected
pairs of the signed difference of pile-membership indicators.  It is `0` unless
every pair is split across the two piles, and `±1` otherwise. -/
def signedMode (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) : Rat :=
  ∏ i : Fin j,
    ((if (pairA N r j hr hj i) ∈ S then (1 : Rat) else 0) -
      (if (pairB N r j hjN i) ∈ S then (1 : Rat) else 0))

/-- Each signed-pair factor is `0` exactly when the pair is *not* split, i.e.
when both partners lie in `S` or both lie outside `S`. -/
theorem signedMode_factor_eq_zero (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (S : Finset (Fin N)) (i : Fin j) :
    ((if (pairA N r j hr hj i) ∈ S then (1 : Rat) else 0) -
      (if (pairB N r j hjN i) ∈ S then (1 : Rat) else 0)) = 0 ↔
      ((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)) := by
  by_cases ha : (pairA N r j hr hj i) ∈ S <;> by_cases hb : (pairB N r j hjN i) ∈ S <;>
    simp [ha, hb]

/-- The signed mode vanishes exactly when some selected pair is unsplit. -/
theorem signedMode_eq_zero (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) :
    signedMode N r j hr hj hjN S = 0 ↔
      ∃ i : Fin j, (pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S) := by
  rw [signedMode, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (signedMode_factor_eq_zero N r j hr hj hjN S i).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (signedMode_factor_eq_zero N r j hr hj hjN S i).mpr hi⟩

/-- The signed mode is nonzero exactly when every selected pair is split. -/
theorem signedMode_ne_zero (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) :
    signedMode N r j hr hj hjN S ≠ 0 ↔
      ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)) := by
  simp only [ne_eq, signedMode_eq_zero, not_exists]

end FiniteDeck
end Shufflemath