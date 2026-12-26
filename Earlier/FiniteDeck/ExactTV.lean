module

public import Mathlib.Tactic

@[expose] public section

/-!
# Exact-GSR / exact-TV scalar arithmetic (the executable core)

Executable, exact integer/rational arithmetic for the finite GSR descent
law — the "E." layer of the literature-informed roadmap
(`docs/planning/proof-strategies/2026-11-28-E-exact-GSR-without-permutation-enumeration.md`).
This module lands the executable core of the E layer: the executable Eulerian
prefix recursion and the one-pile / two-pile exact-TV numerators and
denominators.

**Honest scope (landed / open).**  This module proves only arithmetic
invariants of the executable definitions.  The E.1 sorted-key characterization
(`GSRF42.lean`), the E.2 shifted-subset label-fiber count
(`LabelFiberCount.lean`), and the E.3 semantic bridge (triangular inversion
`total_labels_eq_sum_fiber` and the executable-count agreement
`countDesc_eq_semanticDescentCount` in `EulerianBridge.lean`) are landed
there.  The E.4 single-row exact-TV bridge is landed in `EulerianBridge.lean`
(`localTV_eq_tv_pullLaw`: this executable `localTVNum`/`localTVDen` equals
the law-level `Dist.tv` of the pullback law to the uniform law, via the exact
mass form `pullLaw_mass`).  The E.5 product two-pile TV bridge
(`productTVNum`/`productTVDen` vs `Dist.tv` of the product law) is LANDED in
`EulerianBridge.lean` (`tv_product_pullLaw_uniform` /
`tv_product_pullLaw_uniform_range` / `productTV_eq_tv_product_pullLaw`).
`absDiff`
by `max - min`; `Nat.choose` saturation behaviour for the `d ≥ a` branch is
handled via `Nat.choose_eq_zero_of_lt` (proven in `LabelFiberCount.lean`).

No `native_decide` over the permutation space: only closed scalar arithmetic.
-/

namespace Shufflemath.FiniteDeck

open scoped BigOperators

/-- Executable Eulerian prefix recursion (E.3): `eulerianPrefix n t` is a list
of length `t` whose first entry is `(t+1)^n - sum_{j<t} (prev.getD j 0) *
choose(n+t-j, n)` applied recursively.  Exact arithmetic, no saturation in the
feasible range (`t ≤ n`); see the module docstring for the open caveat. -/
def eulerianPrefix (n : Nat) : Nat → List Nat
  | 0 => []
  | t+1 =>
    let prev := eulerianPrefix n t
    prev ++ [(t+1)^n - ∑ j ∈ Finset.range t,
      (prev.getD j 0) * Nat.choose (n+t-j) n]

/-- The executable Eulerian counts for a deck of size `n`: the prefix recursion
of length `max 1 n` (the `n = 0` singleton branch). -/
def eulerianCounts (n : Nat) : List Nat := eulerianPrefix n (max 1 n)

/-- The `n = 0` counts are the singleton `[1]` (one empty permutation, zero
descents). -/
theorem eulerianCounts_zero : eulerianCounts 0 = [1] := by
  unfold eulerianCounts
  simp [eulerianPrefix]

/-- The length invariant of the prefix recursion: `eulerianPrefix n t` has
exactly `t` entries. -/
theorem eulerianPrefix_length (n t : Nat) : (eulerianPrefix n t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [eulerianPrefix]
    rw [List.length_append, List.length_singleton, ih]

/-- The executable Eulerian count for descent index `d`: `0` for out-of-range
indices. -/
def countDesc (n d : Nat) : Nat := (eulerianCounts n).getD d 0

/-- The shifted-subset fiber number (E.2): `choose(a+n-1-d, n)`. -/
def labelFiberNum (n a d : Nat) : Nat := Nat.choose (a+n-1-d) n

/-- Absolute difference in Nat. -/
def absDiff (x y : Nat) : Nat := max x y - min x y

/-- The exact-TV numerator of a single `a`-label GSR row (E.4): the sum over
descents of the Eulerian multiplicity times the absolute difference
between the fiber-image mass and the full fiber — a closed scalar expression.
The semantic bridge (this equals `2 * F * A * TV`) is NOT landed. -/
def localTVNum (n a : Nat) : Nat :=
  let es := eulerianCounts n
  ∑ d ∈ Finset.range (max 1 n),
    es.getD d 0 * absDiff (n.factorial * labelFiberNum n a d) (a^n)

/-- The exact-TV denominator of a single `a`-label GSR row (E.4). -/
def localTVDen (n a : Nat) : Nat := 2 * n.factorial * a^n

/-- The exact-TV numerator of a two-pile independent product law (E.4). -/
def productTVNum (m n a b : Nat) : Nat :=
  let left := eulerianCounts m
  let right := eulerianCounts n
  ∑ d ∈ Finset.range (max 1 m), ∑ e ∈ Finset.range (max 1 n),
    left.getD d 0 * right.getD e 0 *
      absDiff (m.factorial * n.factorial * labelFiberNum m a d * labelFiberNum n b e)
        (a^m * b^n)

/-- The exact-TV denominator of a two-pile independent product law (E.4). -/
def productTVDen (m n a b : Nat) : Nat := 2 * m.factorial * n.factorial * a^m * b^n


/-!
## Regression checks (closed scalar arithmetic)

These are *regression* identities, not the E.1–E.4 semantic bridge: they
witness that the executable recursion reproduces the classical Eulerian rows
for small decks and that the TV scalars agree with independent Python
computations (`dev/inkling-hints/2026-11-28-literature/check_new_math.py`).
-/

/-- The executable recursion reproduces the classical Eulerian rows. -/
theorem eulerianCounts_one : eulerianCounts 1 = [1] := by decide
theorem eulerianCounts_two : eulerianCounts 2 = [1, 1] := by decide
theorem eulerianCounts_three : eulerianCounts 3 = [1, 4, 1] := by decide
theorem eulerianCounts_four : eulerianCounts 4 = [1, 11, 11, 1] := by decide
theorem eulerianCounts_five : eulerianCounts 5 = [1, 26, 66, 26, 1] := by decide
theorem eulerianCounts_six : eulerianCounts 6 = [1, 57, 302, 302, 57, 1] := by decide

theorem localTVNum_two_one : localTVNum 2 1 = 2 := by decide
theorem productTVNum_2_3 : productTVNum 2 3 2 3 = 816 := by decide
theorem productTVDen_2_3 : productTVDen 2 3 2 3 = 2592 := by decide

/-! ### Scalable large-`a` pins via the `descFactorial` closed form

`Nat.choose` unfolds to Pascal recursion, so plain kernel `decide` cannot
evaluate `Nat.choose (a + n - 1 - d) n` once the first argument passes the
recursion-depth budget (e.g. `a = 2048`).  Rewriting each fiber through
`Nat.choose_eq_descFactorial_div_factorial` turns it into a depth-`n` product
of GMP literals; the remaining scalars (Eulerian rows, `Finset.sum`, powers,
`max`/`min`) are all kernel-cheap.  These are the large-deck exact-TV
numerators of the Eulerian route: `localTVNum 4 2048` is the kernel-verified
numerator matching `dev4_law11` in `ExactPassTV.lean`, and the two `N = 6`
rows are the independent large-`a` checks. -/

theorem localTVNum_4_2048 : localTVNum 4 2048 = 481036271616 := by
  simp only [localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem localTVNum_6_256 : localTVNum 6 256 = 3153283586887680 := by
  simp only [localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem localTVNum_6_2048 : localTVNum 6 2048 = 103330530579849707520 := by
  simp only [localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide

/-! ### Boundary pass counts for the pass-minimality statements

The three pins below are the `2^(t-1)` numerators of the minimal-pass instances
in `RifflePassOptimality.lean`: the exact `a = 128` (7 passes) and `a = 1024`
(10 passes) deviations that place each headline threshold strictly between two
pass counts. -/

theorem localTVNum_6_128 : localTVNum 6 128 = 98529259898880 := by
  simp only [localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem localTVNum_6_1024 : localTVNum 6 1024 = 3229073524010926080 := by
  simp only [localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem localTVNum_4_1024 : localTVNum 4 1024 = 60129509376 := by
  simp only [localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide

/-!
## E.2 planning primitives: cumulative required-increase masks

The shift-bijection in E.2 needs a small cumulative-count function `c(i)`
counting the required-increase mask over the first `i` positions, with
`c(i) ≤ i`, `i ≤ j → c(i) ≤ c(j)`, and `c(n - 1) = |{i | mask i}|` (the total
mask count — the shape of the descent mask). No semantic claim is made here;
the shifted-subset enumeration and the Eulerian-count bridge remain open.
-/

/-- The cumulative required-increase mask over the first `i` positions:
the number of positions `j : Fin (n - 1)` with `j.val < i` and `mask j = true`. -/
def maskCum (mask : Fin (n - 1) → Bool) (i : Nat) : Nat :=
  ((Finset.univ : Finset (Fin (n - 1))).filter (fun j : Fin (n - 1) => (j : Nat) < i)).sum
    (fun j => if mask j then 1 else 0)

/-- `c(i) ≤ i`: at most one unit per position in the first `i` slots. -/
theorem maskCum_le_self (mask : Fin (n - 1) → Bool) (i : Nat) :
    maskCum mask i ≤ i := by
  unfold maskCum
  calc ((Finset.univ : Finset (Fin (n - 1))).filter (fun j : Fin (n - 1) => (j : Nat) < i)).sum
        (fun j => if mask j then 1 else 0)
      ≤ ((Finset.univ : Finset (Fin (n - 1))).filter (fun j : Fin (n - 1) => (j : Nat) < i)).sum
        (fun _ => 1) :=
        Finset.sum_le_sum (fun j _ => by split <;> simp)
    _ = ((Finset.univ : Finset (Fin (n - 1))).filter (fun j : Fin (n - 1) => (j : Nat) < i)).card := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
    _ ≤ i := by
        rw [← Fintype.card_subtype (fun j : Fin (n - 1) => (j : Nat) < i)]
        have hb : Fintype.card {j : Fin (n - 1) // (j : Nat) < i} ≤ Fintype.card (Fin i) :=
          Fintype.card_le_of_injective (fun j : {j : Fin (n - 1) // (j : Nat) < i} =>
            (⟨j.1.val, by exact j.2⟩ : Fin i)) (fun a b hab => by
            have hv : a.1.val = b.1.val := by
              have := congrArg Fin.val hab
              simpa using this
            exact Subtype.ext (Fin.ext hv))
        exact hb.trans (by simp)

/-- `c(i) ≤ c(j)` for `i ≤ j`: the prefix sums are monotone. -/
theorem maskCum_mono (mask : Fin (n - 1) → Bool) {i j : Nat} (h : i ≤ j) :
    maskCum mask i ≤ maskCum mask j := by
  unfold maskCum
  have hs : (Finset.univ : Finset (Fin (n - 1))).filter (fun x : Fin (n - 1) => (x : Nat) < i) ⊆
      (Finset.univ : Finset (Fin (n - 1))).filter (fun x : Fin (n - 1) => (x : Nat) < j) := by
    intro x hx
    have hx2 := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx2.1, lt_of_lt_of_le hx2.2 h⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg hs (fun x hx hxj => Nat.zero_le _)

/-- `c(n - 1) = |{i | mask i}|`: the full cumulative count over the whole mask. -/
theorem maskCum_full (mask : Fin (n - 1) → Bool) :
    maskCum mask (n - 1) =
      ((Finset.univ : Finset (Fin (n - 1))).filter (fun j => mask j = true)).card := by
  classical
  unfold maskCum
  rw [show (Finset.univ : Finset (Fin (n - 1))).filter (fun j : Fin (n - 1) => (j : Nat) < n - 1) = Finset.univ from by
      ext x
      simp]
  rw [Finset.sum_boole (fun j => mask j = true) Finset.univ]
  rfl

end Shufflemath.FiniteDeck
