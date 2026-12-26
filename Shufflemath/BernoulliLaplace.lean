module

public import Shufflemath.TotalVariation
public meta import Shufflemath.TotalVariation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Defs

-- Only what the results use; the full file is `Earlier/BernoulliLaplace.lean`.

@[expose] public section

namespace Shufflemath
namespace BernoulliLaplace

/-- Number of microscopic exchange choices taking macrostate `x` to `y`.

`x` is the number of original-left cards currently in the left pile. We exchange
`k` cards chosen uniformly from each pile. For each possible number `a` of
original-left cards leaving the left pile, the target state determines the
number `b` that must return from the right pile:

`(x - a) + b = y`.

The previous implementation summed over both `a` and `b` and discarded all but
one `b` with an `if`. This equivalent formulation computes that unique `b`
directly, reducing each matrix entry from `O(k^2)` candidate pairs to `O(k)`.
Nat subtraction is intentional here and matches the state-counting formula. -/
def transitionNumerator (N m k x y : Nat) : Nat :=
  Finset.sum (Finset.range (k + 1)) fun a =>
    let remaining := x - a
    if _h : remaining <= y then
      let b := y - remaining
      if b <= k then
        Nat.choose x a *
          Nat.choose (m - x) (k - a) *
          Nat.choose (m - x) b *
          Nat.choose ((N - m) - (m - x)) (k - b)
      else
        0
    else
      0

/-- Number of equally likely pairs of `k`-subsets selected from the two piles. -/
def transitionDenominator (N m k : Nat) : Nat :=
  Nat.choose m k * Nat.choose (N - m) k

/-- Exact rational Bernoulli--Laplace transition probability. -/
def transitionWeight (N m k x y : Nat) : Rat :=
  (transitionNumerator N m k x y : Rat) /
    (transitionDenominator N m k : Rat)

/-! ## Materialized exact certificate engine

The mathematical transition matrix is a function, which is the right representation
for proofs. It is a poor representation for repeated native evaluation: composing
function-valued vectors causes earlier steps to be recomputed once for every later
coordinate. The following arrays are only an executable view of the same exact
objects. `Array.ofFn` eagerly materializes every coordinate, so each Markov step is
ordinary `O(50^2)` dynamic programming rather than a `50^t` expansion of paths.
-/

end BernoulliLaplace
end Shufflemath
end
