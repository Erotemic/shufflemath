module

public import Shufflemath.BernoulliLaplaceGeneral
public import Shufflemath.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Bernoulli–Laplace higher modes: the explicit eigenvalue ladder

This module begins the concrete spectral development for the production
Bernoulli–Laplace exchange kernel (roadmap G9 / goal §5), following the
elementary constructive route of the Tau Ceti integration guide
(`docs/planning/proof-strategies/2026-12-05-tauceti-integration.md`, §4).

The exchange kernel acts on the macrostate interval
`blLo N m r .. blHi N m r`. For each mode index `j` the guide's Johnson
distance-k eigenvalue is

```
lambda_j(k) = sum_{a=0}^{j} (-1)^a * C(j,a) * C(m-j, k-a) * C(n-j, k-a)
              / (C(m,k) * C(n,k)),        n = N - m,
```

with the convention `C(·, t) = 0` for `t < 0` (the summand is guarded by
`a ≤ k`). This module pins the exact rational values of `lambda_j` that the
independent oracle `dev/tauceti-integration/check_spectrum.py` verifies
against literal named-card enumeration:

* `lambda_0 = 1` (the stationary/constant mode);
* the `N=8, m=4, r=4, k=2` ladder `1, 0, -1/6, 0, 1/6`;
* the Commander specialization `N=99, m=50, r=50, k=25`: modes `1,2 = -1/98`,
  modes `3,4 = 36/112847`, and the nonconstant spectral radius
  `rho = max_{j>=1} |lambda_j| = 1/98` (absolute gap `97/98`).

The moment functions `g_j(x) = C(x,j)` and the general moment identity,
eigenfunction/completeness theorems, the absolute-gap connection to Tau Ceti,
and the TV bounds are developed in follow-on milestones. Everything here is
exact rational arithmetic; the pins are decidable closed computations.
-/

@[expose] public section

namespace Shufflemath
namespace BernoulliLaplaceGeneral

variable {N m r k : Nat}

/-! ### The Johnson distance-k eigenvalue ladder -/

/-- One summand of the Johnson eigenvalue formula. Guarded by `a ≤ k` so the
`C(·, k-a)` factors use the genuine (non-truncated) difference `k - a`; for
`a > k` the term is `0`, matching the `C(·, negative) = 0` convention of the
independent oracle. -/
def blEigenvalueSummand (N m k j a : Nat) : Rat :=
  if a ≤ k then
    (-1 : Rat) ^ a * (Nat.choose j a : Rat) *
      (Nat.choose (m - j) (k - a) : Rat) *
      (Nat.choose (N - m - j) (k - a) : Rat)
  else
    0

/-- The Johnson distance-`k` eigenvalue `lambda_j(k)` of the Bernoulli–Laplace
exchange kernel (guide §4). The denominator `C(m,k) * C(N-m,k)` is positive
exactly under `ExchangeAdmissible` (`k ≤ m`, `k ≤ N-m`). -/
def blEigenvalue (N m k j : Nat) : Rat :=
  (∑ a ∈ Finset.range (j + 1), blEigenvalueSummand N m k j a) /
    ((Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat))

/-- The `j = 0` mode is the constant/stationary mode: `lambda_0 = 1`, whenever
the exchange fits in both piles (`k ≤ m` and `k ≤ N - m`). -/
theorem blEigenvalue_zero (hm : k ≤ m) (hn : k ≤ N - m) :
    blEigenvalue N m k 0 = 1 := by
  have hden : (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat) ≠ 0 :=
    mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hm)))
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hn)))
  have hsum : (∑ a ∈ Finset.range (0 + 1), blEigenvalueSummand N m k 0 a) =
      (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat) := by
    rw [Nat.zero_add, Finset.sum_range_one, blEigenvalueSummand, if_pos (Nat.zero_le k)]
    simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.cast_one, Nat.sub_zero]
  rw [blEigenvalue, hsum]
  exact div_self hden

/-! ### The moment functions `g_j(x) = C(x, j)` -/

/-- The `j`-th binomial moment function `g_j(x) = C(x, j)`, viewed as a real
(rational) function of the macrostate. These are the polynomial modes whose
restrictions to the admissible interval carry the spectral decomposition. -/
def blMomentFun (j : Nat) (x : Nat) : Rat :=
  (Nat.choose x j : Rat)

/-! ### Exact mode pins (cross-checked against `check_spectrum.py`) -/

section Pins

-- Small-concrete pins.  Expanding the finite mode sum to explicit arithmetic
-- and evaluating `Nat.choose` by `simp` then `norm_num` closes each closed
-- rational computation.  (`norm_num` has no `Nat.choose` plugin in this
-- toolchain and `decide` stalls on `Rat` division, so this is the robust
-- combination.)

-- The `N = 8, m = 4, r = 4, k = 2` ladder: modes `0..4 = 1, 0, -1/6, 0, 1/6`.
example : blEigenvalue 8 4 2 0 = (1 : Rat) := by
  simp only [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.zero_add, Nat.choose]; norm_num
example : blEigenvalue 8 4 2 1 = (0 : Rat) := by
  simp only [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.zero_add, Nat.choose]; norm_num
example : blEigenvalue 8 4 2 2 = (-1 / 6 : Rat) := by
  simp only [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.zero_add, Nat.choose]; norm_num
example : blEigenvalue 8 4 2 3 = (0 : Rat) := by
  simp only [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.zero_add, Nat.choose]; norm_num
example : blEigenvalue 8 4 2 4 = (1 / 6 : Rat) := by
  simp only [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.zero_add, Nat.choose]; norm_num

-- The Commander specialization `N = 99, m = 50, k = 25` ladder: modes
-- `1..4 = -1/98, -1/98, 36/112847, 36/112847`.  These were previously left
-- unpinned because kernel `Nat.choose` evaluation stalls on the intermediate
-- binomials; they are now evaluated through `Nat.choose_eq_factorial_div_factorial`
-- plus the `norm_num` factorial plugin (no `native_decide`; standard axioms
-- only).  The independent oracle `dev/tauceti-integration/check_spectrum.py
-- --production` confirms the same values, and the microscopic eigenfunction
-- identity `applyFn (subsetExchangeMembershipKernel p) F_j = blEigenvalue N m k j * F_j`
-- (`FiniteDeck/SignedPairEigenfunction.lean`, theorem
-- `applyFn_signedMode_eq_blEigenvalue_mul`) gives them meaning as genuine
-- eigenvalues of the production exchange kernel.  The `j = 0` mode is
-- `blEigenvalue_zero`.
example : blEigenvalue 99 50 25 1 = (-1/98 : Rat) := by
  norm_num [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.choose_eq_factorial_div_factorial]
example : blEigenvalue 99 50 25 2 = (-1/98 : Rat) := by
  norm_num [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.choose_eq_factorial_div_factorial]
example : blEigenvalue 99 50 25 3 = (36/112847 : Rat) := by
  norm_num [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.choose_eq_factorial_div_factorial]
example : blEigenvalue 99 50 25 4 = (36/112847 : Rat) := by
  norm_num [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.choose_eq_factorial_div_factorial]

end Pins

end BernoulliLaplaceGeneral
end Shufflemath