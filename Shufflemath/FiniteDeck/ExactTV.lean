module

public import Mathlib.Tactic

-- Only what the results use; the full file is `Earlier/FiniteDeck/ExactTV.lean`.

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

end Shufflemath.FiniteDeck
