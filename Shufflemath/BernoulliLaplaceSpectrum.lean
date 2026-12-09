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
    rw [Nat.zero_add, Finset.sum_range_one, blEigenvalueSummand,
      ite_eq_left (Nat.zero_le k)]
    simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.cast_one, Nat.sub_zero]
  rw [blEigenvalue, hsum]
  exact div_self hden

/-! ### The `k = 1` ladder closed form (guide §2.2) -/

/-- The denominator `m * (N - m)` of the `k = 1` closed form is nonzero, and
its real cast is strictly positive, whenever both piles are nonempty. -/
theorem blEigenvalue_one_den_pos (hm : 1 ≤ m) (hn : 1 ≤ N - m) :
    (0 : Rat) < (m : Rat) * ((N : Rat) - (m : Rat)) := by
  have hm' : (0 : Rat) < (m : Rat) := by exact_mod_cast (show 0 < m by omega)
  have hnm : (m : Rat) < (N : Rat) := by exact_mod_cast (show m < N by omega)
  exact mul_pos hm' (sub_pos.mpr hnm)

/-- The `k = 1` eigenvalue closed form (guide §2.2): for
`j <= min m (N - m)`,

```
lambda_j(1) = ((m - j) * (N - m - j) - j) / (m * (N - m))
            = 1 - j * (N + 1 - j) / (m * (N - m)).
```

For `k = 1` the guarded sum has only the `a = 0` and `a = 1` terms; all
remaining algebra is over `Rat` (no `Nat` subtraction survives the casts). -/
theorem blEigenvalue_one (j : Nat) (hm : 1 ≤ m) (hn : 1 ≤ N - m)
    (hj : j ≤ m) (hjN : j ≤ N - m) :
    blEigenvalue N m 1 j
      = 1 - (j : Rat) * ((N : Rat) + 1 - (j : Rat))
          / ((m : Rat) * ((N : Rat) - (m : Rat))) := by
  have hmN : m ≤ N := by omega
  have hden : (m : Rat) * ((N : Rat) - (m : Rat)) ≠ 0 :=
    ne_of_gt (blEigenvalue_one_den_pos hm hn)
  have hm0 : (m : Rat) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < m by omega))
  have hD0 : (N : Rat) - (m : Rat) ≠ 0 := by
    have hmn : (m : Rat) < (N : Rat) := by exact_mod_cast (show m < N by omega)
    exact ne_of_gt (sub_pos.mpr hmn)
  have hsum : (∑ a ∈ Finset.range (j + 1), blEigenvalueSummand N m 1 j a)
      = ((m - j : Nat) : Rat) * ((N - m - j : Nat) : Rat) - (j : Rat) := by
    cases j with
    | zero =>
      rw [Finset.sum_range_one, blEigenvalueSummand,
        ite_eq_left (show (0 : Nat) ≤ 1 by omega)]
      simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero,
        Nat.choose_one_right, Nat.cast_one]
      ring
    | succ j' =>
      have hsplit :
          (∑ a ∈ Finset.range (j' + 1 + 1), blEigenvalueSummand N m 1 (j' + 1) a)
            = (∑ a ∈ Finset.range 2, blEigenvalueSummand N m 1 (j' + 1) a)
              + (∑ a ∈ Finset.Ico 2 (j' + 1 + 1),
                  blEigenvalueSummand N m 1 (j' + 1) a) :=
        (Finset.sum_range_add_sum_Ico _ (show 2 ≤ j' + 1 + 1 by omega)).symm
      have htail :
          (∑ a ∈ Finset.Ico 2 (j' + 1 + 1), blEigenvalueSummand N m 1 (j' + 1) a) = 0 :=
        Finset.sum_eq_zero (fun a ha => by
          rw [Finset.mem_Ico] at ha
          exact ite_eq_right (show ¬ (a ≤ 1) by omega))
      have htwo : (∑ a ∈ Finset.range 2, blEigenvalueSummand N m 1 (j' + 1) a)
          = ((m - (j' + 1) : Nat) : Rat) * ((N - m - (j' + 1) : Nat) : Rat)
            - ((j' + 1 : Nat) : Rat) := by
        rw [show (2 : Nat) = 1 + 1 from rfl, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [blEigenvalueSummand]
        rw [ite_eq_left (show (0 : Nat) ≤ 1 by omega),
          ite_eq_left (show (1 : Nat) ≤ 1 by omega)]
        simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
          Nat.cast_one, one_mul, mul_one, Nat.sub_zero, Nat.sub_self]
        ring
      rw [hsplit, htail, add_zero, htwo]
  have hden2 : (Nat.choose m 1 : Rat) * (Nat.choose (N - m) 1 : Rat)
      = (m : Rat) * ((N : Rat) - (m : Rat)) := by
    rw [Nat.choose_one_right, Nat.choose_one_right, Nat.cast_sub hmN]
  rw [blEigenvalue, hsum, hden2,
    Nat.cast_sub hj, Nat.cast_sub hjN, Nat.cast_sub hmN]
  field_simp
  ring

/-- Consecutive difference of the `k = 1` ladder (guide §2.2): for
`j + 1 <= min m (N - m)`,

```
lambda_j(1) - lambda_{j+1}(1) = (N - 2 * j) / (m * (N - m)).
``` -/
theorem blEigenvalue_one_sub_succ (j : Nat) (hm : 1 ≤ m) (hn : 1 ≤ N - m)
    (hj : j + 1 ≤ min m (N - m)) :
    blEigenvalue N m 1 j - blEigenvalue N m 1 (j + 1)
      = ((N : Rat) - 2 * (j : Rat))
        / ((m : Rat) * ((N : Rat) - (m : Rat))) := by
  have hjm : j + 1 ≤ m := (le_min_iff.mp hj).1
  have hjN : j + 1 ≤ N - m := (le_min_iff.mp hj).2
  have hden : (m : Rat) * ((N : Rat) - (m : Rat)) ≠ 0 :=
    ne_of_gt (blEigenvalue_one_den_pos hm hn)
  have hm0 : (m : Rat) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < m by omega))
  have hD0 : (N : Rat) - (m : Rat) ≠ 0 := by
    have hmn : (m : Rat) < (N : Rat) := by exact_mod_cast (show m < N by omega)
    exact ne_of_gt (sub_pos.mpr hmn)
  rw [blEigenvalue_one j hm hn (by omega) (by omega),
    blEigenvalue_one (j + 1) hm hn hjm hjN]
  push_cast
  field_simp
  ring

/-- The `k = 1` ladder is strictly decreasing through the admissible range:
the consecutive difference `(N - 2j) / (m * (N - m))` is strictly positive
for `j + 1 <= min m (N - m)`, since `2 * (j + 1) <= 2 * min m (N - m)
<= m + (N - m) = N`. -/
theorem blEigenvalue_one_sub_succ_pos (j : Nat) (hm : 1 ≤ m) (hn : 1 ≤ N - m)
    (hj : j + 1 ≤ min m (N - m)) :
    0 < blEigenvalue N m 1 j - blEigenvalue N m 1 (j + 1) := by
  rw [blEigenvalue_one_sub_succ j hm hn hj]
  apply div_pos
  · have h1 : j + 1 ≤ m := (le_min_iff.mp hj).1
    have h2 : j + 1 ≤ N - m := (le_min_iff.mp hj).2
    have h2jN : 2 * j < N := by omega
    have hR : (2 : Rat) * (j : Rat) < (N : Rat) := by exact_mod_cast h2jN
    linarith
  · exact blEigenvalue_one_den_pos hm hn

/-- **Strict decrease of the `k = 1` ladder** (guide §2.2 / strategy §2.3):
telescoping the strictly positive consecutive differences, `lambda_j(1)
< lambda_i(1)` whenever `i < j <= min m (N - m)`. -/
theorem blEigenvalue_one_lt_of_lt (j : Nat) (hm : 1 ≤ m) (hn : 1 ≤ N - m) :
    ∀ i : Nat, i < j → j ≤ min m (N - m) →
      blEigenvalue N m 1 j < blEigenvalue N m 1 i := by
  induction j with
  | zero => intro i hi _; exact absurd hi (Nat.not_lt_zero i)
  | succ j ih =>
    intro i hij hjm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hilt | hie
    · exact lt_trans
        (sub_pos.mp (blEigenvalue_one_sub_succ_pos j hm hn hjm))
        (ih i hilt (Nat.le_of_succ_le hjm))
    · rw [hie]
      exact sub_pos.mp (blEigenvalue_one_sub_succ_pos j hm hn hjm)

/-- The `k = 1` eigenvalues are pairwise distinct through the admissible
range: `i < j <= min m (N - m)` forces `lambda_i(1) ≠ lambda_j(1)`. This is
the distinctness input that lets the self-adjointness identity deliver
pairwise orthogonality of the projected modes at EVERY exchange size `k`
(the modes themselves are `k`-independent). -/
theorem blEigenvalue_one_ne_of_lt (i j : Nat) (hm : 1 ≤ m) (hn : 1 ≤ N - m)
    (hij : i < j) (hjm : j ≤ min m (N - m)) :
    blEigenvalue N m 1 i ≠ blEigenvalue N m 1 j :=
  ne_of_gt (blEigenvalue_one_lt_of_lt j hm hn i hij hjm)

-- Statement guard: the closed form reproduces the direct ladder value
-- `lambda_2(1) = (C(2,0)C(2,1)C(2,1) - C(2,1)) / (C(4,1)C(4,1)) = 2/16`.
example : blEigenvalue 8 4 1 2 = (1 / 8 : Rat) := by
  rw [blEigenvalue_one 2 (by omega) (by omega) (by omega) (by omega)]
  norm_num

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