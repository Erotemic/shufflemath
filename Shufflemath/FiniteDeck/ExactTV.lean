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

**Honest scope (not yet landed).**  This module proves only arithmetic
invariants of the executable definitions — no semantic bridge to
`BinaryStableSort.pullLaw`, no shifted-subset label-fiber count, no Monotone
comparison theorems.  The E.1 sorted-key characterization, E.2 shifted-subset
label-fiber count, E.3 triangular Worpitzky inversion (which connects
`eulerianCounts` to the semantic descent counts), and E.4 exact-TV / product-TV
identity with `Dist.tv` are NOT landed here and are explicitly scoped as open
work.  `absDiff` by `max - min`; `Nat.choose` saturation behaviour for the
`d ≥ a` branch is benign (choose 0 n = 0) but unproven — the semantic E.3/E.4
bridge must establish that no feasible label is dropped before the formulas are
used for certificates.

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

end Shufflemath.FiniteDeck
