module

public import Shufflemath.FiniteDeck.BLRadius
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open BernoulliLaplaceGeneral

/-!
# Total-variation bounds from the finite exact spectral radius (guide §1a)

This module begins the TV program that `blSpectralRadius` feeds (guide
§2.3 remainder; finish plan §1).  The strategy adds **no new spectral
theory**:

* **Eigenfunction iteration** (`bl_E_run_eigen_iter`): if `f` is an
  eigenfunction of a kernel `K` with eigenvalue `lam`, then the pairing
  `E(mu, f) = ∑ x, mu x * f x` picks up the factor `lam ^ t` under `t`
  steps of `K`.  The proof is induction on `t` (`run_succ_add`,
  `apply_mass`, `Finset.sum_comm`, the eigen step) — no basis, no
  decomposition.

* **Mean zero** (`blProjectedMode_meanZero`): for `1 ≤ j ≤ d` the
  projected mode `f_j` satisfies `E(pi, f_j) = 0`, via pairwise
  orthogonality with the constant mode
  (`weightedInner_blProjectedMode_eq_zero_of_ne_index`) and
  `blProjectedMode_zero` — not via an eigenvalue argument.

* **Worst-case TV lower bound** (`blProjectedMode_worst_tv_ge`): choose
  `xM` maximizing `|f_j|` over macrostates (finite maximum,
  `Finset.exists_max_image`).  Since `f_j (blStateHi p) > 0`
  (`blProjectedMode_hi_pos`), the maximum `M = |f_j xM|` is positive.
  Eigenfunction iteration gives `E(run^t delta_xM, f_j) = lam^t * f_j xM`
  and mean zero gives `E(pi, f_j) = 0`, hence
  `|lam|^t * M = |E(run^t delta, f) - E(pi, f)| <= M * ∑ y |run^t delta y - pi y|
  = M * 2 * TV`; cancelling `M > 0` yields
  `TV(run^t delta_xM, pi) >= |lam|^t / 2 = rho^t / 2`, where `rho` is
  attained at `j` (`blSpectralRadius_attained`).

The upper bound (centered density iteration + Gram diagonalization in the
projected eigenbasis) follows in the companion section; together the two
bounds pin the finite mixing time at `rho` (guide §1c).
-/

section EigenIteration

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Eigenfunction iteration** (guide §1a): for an eigenfunction `f` of a
kernel `K` with eigenvalue `lam` — `lam * f x = ∑ y, K(x,y) * f y` for
every `x` — the `E`-pairing against `mu` picks up `lam ^ t` under `t`
steps of `K`: `∑ y, (run K t mu) y * f y = lam ^ t * ∑ y, mu y * f y`.
Pure induction on `t` (`run_succ_add`, `apply_mass`, `Finset.sum_comm`,
the eigen step); no eigenbasis or decomposition is used. -/
theorem bl_E_run_eigen_iter (K : FiniteKernel X X) (f : X → Rat) (lam : Rat)
    (heig : ∀ x, lam * f x = ∑ y, Dist.mass (K x) y * f y)
    (mu : Dist X) (t : Nat) :
    ∑ y, Dist.mass (FiniteKernel.run K t mu) y * f y
      = lam ^ t * ∑ y, Dist.mass mu y * f y := by
  induction t with
  | zero =>
    rw [show FiniteKernel.run K 0 mu = mu from rfl, pow_zero, one_mul]
  | succ t ih =>
    rw [FiniteKernel.run_succ_add]
    have hmass : ∑ y, Dist.mass (FiniteKernel.apply (FiniteKernel.run K t mu) K) y * f y
        = ∑ y, (∑ x, Dist.mass (FiniteKernel.run K t mu) x * Dist.mass (K x) y) * f y := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [FiniteKernel.apply_mass]
    rw [hmass]
    have hswap : ∑ y, (∑ x, Dist.mass (FiniteKernel.run K t mu) x
        * Dist.mass (K x) y) * f y
        = ∑ x, Dist.mass (FiniteKernel.run K t mu) x * (lam * f x) := by
      calc
        ∑ y, (∑ x, Dist.mass (FiniteKernel.run K t mu) x
            * Dist.mass (K x) y) * f y
            = ∑ y, ∑ x, Dist.mass (FiniteKernel.run K t mu) x
              * Dist.mass (K x) y * f y := by
              refine Finset.sum_congr rfl (fun y _ => ?_)
              rw [Finset.sum_mul]
        _ = ∑ y, ∑ x, Dist.mass (FiniteKernel.run K t mu) x
            * (Dist.mass (K x) y * f y) := by
            refine Finset.sum_congr rfl (fun y _ =>
              Finset.sum_congr rfl (fun x _ => by ring))
        _ = ∑ x, ∑ y, Dist.mass (FiniteKernel.run K t mu) x
            * (Dist.mass (K x) y * f y) := Finset.sum_comm
        _ = ∑ x, Dist.mass (FiniteKernel.run K t mu) x * (lam * f x) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [← Finset.mul_sum, ← heig x]
    have hpull : ∑ x, Dist.mass (FiniteKernel.run K t mu) x * (lam * f x)
        = lam * ∑ x, Dist.mass (FiniteKernel.run K t mu) x * f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    rw [hswap, hpull, ih]
    ring

end EigenIteration

section WorstCaseTV

variable (p : ExchangeAdmissible)

/-- **Mean zero of a nonconstant projected mode** (guide §1a): for
`1 ≤ j ≤ d`, the projected mode `f_j` is orthogonal to the constant mode
`f_0 = 1` in the `pi`-weighted inner product, so
`∑ y, pi y * f_j y = 0`.  Derived from
`weightedInner_blProjectedMode_eq_zero_of_ne_index` and
`blProjectedMode_zero` — not from an eigenvalue argument. -/
theorem blProjectedMode_meanZero (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) (hj1 : 1 ≤ j)
    (hjd : j ≤ blModeDegree p) :
    ∑ y, Dist.mass (blStationaryDist p) y * blProjectedMode p j hj hjN y = 0 := by
  have hrN0 : p.r + 0 ≤ p.N := by simpa using p.hrN
  have horth := weightedInner_blProjectedMode_eq_zero_of_ne_index p 0 j
    (Nat.zero_le p.r) hrN0 hj hjN (by omega) (Nat.zero_le _) hjd
  simp only [weightedInner] at horth
  have h0 (y : BLState p.N p.m p.r) :
      blProjectedMode p 0 (Nat.zero_le p.r) hrN0 y = 1 :=
    congrFun (blProjectedMode_zero p) y
  have hcast : (fun y => Dist.mass (blStationaryDist p) y
        * blProjectedMode p 0 (Nat.zero_le p.r) hrN0 y
        * blProjectedMode p j hj hjN y)
      = fun y => Dist.mass (blStationaryDist p) y * blProjectedMode p j hj hjN y := by
    funext y
    rw [h0 y, mul_one]
  rw [hcast] at horth
  exact horth

/-- **Worst-case TV lower bound** (guide §1a): for every `t` there is a
point-mass start whose total-variation distance to `pi` after `t` steps is
at least `rho ^ t / 2`, where `rho = blSpectralRadius p`.  Proof: let `j`
attain `rho` (`blSpectralRadius_attained`), `f = f_j` the projected mode,
and `xM` a macrostate maximizing `|f|` (finite maximum,
`Finset.exists_max_image`).  Since `f (blStateHi p) > 0`
(`blProjectedMode_hi_pos`), `M := |f xM| > 0`.  Eigenfunction iteration
gives `E(run^t delta_xM, f) = lam^t * f xM` and mean zero gives
`E(pi, f) = 0`, hence `|lam|^t * M = |E(run^t delta, f) - E(pi, f)|
<= M * ∑ y |run^t delta y - pi y| = M * 2 * TV`; cancelling `M > 0`
yields `TV >= rho^t / 2`. -/
theorem blProjectedMode_worst_tv_ge (hd : 1 ≤ blModeDegree p) (t : Nat) :
    ∃ x, Dist.tv (FiniteKernel.run (blExchangeKernel p) t (Dist.pointMass x))
        (blStationaryDist p) ≥ blSpectralRadius p ^ t / 2 := by
  obtain ⟨j, hj, hjam⟩ := blSpectralRadius_attained p hd
  rw [Finset.mem_Ico] at hj
  have hj1 : 1 ≤ j := hj.1
  have hjd : j ≤ blModeDegree p := by omega
  -- the mode index is admissible: `j <= r` and `r + j <= N`
  have hrN := p.hrN
  have hdeg : blModeDegree p ≤ p.r := by
    show min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) ≤ p.r
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have hjr : j ≤ p.r := Nat.le_trans hjd hdeg
  have hjrN : p.r + j ≤ p.N := by
    have hdegN : blModeDegree p ≤ p.N - p.r := by
      show min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) ≤ p.N - p.r
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    omega
  -- the mode is within the projected degree in the raw `min` form
  have hdmin : j ≤ min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) := hjd
  -- the eigenfunction and its mean zero
  have hmz : ∑ y, Dist.mass (blStationaryDist p) y
      * blProjectedMode p j hjr hjrN y = 0 :=
    blProjectedMode_meanZero p j hjr hjrN hj1 hjd
  have heig : ∀ x, blEigenvalue p.N p.m p.k j * blProjectedMode p j hjr hjrN x
      = ∑ y, Dist.mass (blExchangeKernel p x) y * blProjectedMode p j hjr hjrN y := by
    intro x
    have h := blProjectedMode_eigen_apply p j hjr hjrN x
    simp only [applyFn] at h
    exact h.symm
  -- finite maximum witness for `|f|`
  obtain ⟨xM, hxM, hMle⟩ :=
    Finset.exists_max_image Finset.univ (fun x => |blProjectedMode p j hjr hjrN x|)
      ⟨blStateHi p, Finset.mem_univ _⟩
  refine ⟨xM, ?_⟩
  set mu := FiniteKernel.run (blExchangeKernel p) t (Dist.pointMass xM) with hmudef
  set f := blProjectedMode p j hjr hjrN with hfdef
  set lam := blEigenvalue p.N p.m p.k j with hlamdef
  -- goal is now `Dist.tv mu pi >= rho ^ t / 2`
  have hhi : 0 < f (blStateHi p) := blProjectedMode_hi_pos p j hjr hjrN hdmin
  have hMpos : 0 < |f xM| := by
    have h1 : |f (blStateHi p)| ≤ |f xM| := hMle (blStateHi p) (Finset.mem_univ _)
    rw [abs_of_pos hhi] at h1
    exact lt_of_lt_of_le hhi h1
  -- the E-pairing identity: `E(mu, f) - E(pi, f) = lam^t * f xM`
  have h1 : ∑ y, Dist.mass mu y * f y
      = lam ^ t * ∑ y, Dist.mass (Dist.pointMass xM) y * f y :=
    bl_E_run_eigen_iter (blExchangeKernel p) f lam heig (Dist.pointMass xM) t
  have h2 : ∑ y, Dist.mass (Dist.pointMass xM) y * f y = f xM := by
    rw [Finset.sum_eq_single xM]
    · simp
    · intro y _ hne
      rw [Dist.mass_pointMass, ite_eq_right hne, zero_mul]
    · intro hneg
      exact absurd (Finset.mem_univ xM) hneg
  have hmzf : ∑ y, Dist.mass (blStationaryDist p) y * f y = 0 := hmz
  have hE : ∑ y, (Dist.mass mu y - Dist.mass (blStationaryDist p) y) * f y
      = lam ^ t * f xM := by
    have h3 : ∑ y, (Dist.mass mu y - Dist.mass (blStationaryDist p) y) * f y
        = (∑ y, Dist.mass mu y * f y)
          - ∑ y, Dist.mass (blStationaryDist p) y * f y := by
      rw [show (∑ y, (Dist.mass mu y - Dist.mass (blStationaryDist p) y) * f y)
          = ∑ y, (Dist.mass mu y * f y
            - Dist.mass (blStationaryDist p) y * f y) from
          Finset.sum_congr rfl (fun y _ => by ring)]
      exact Finset.sum_sub_distrib (fun y => Dist.mass mu y * f y)
        (fun y => Dist.mass (blStationaryDist p) y * f y)
    rw [h3, h1, h2, hmzf, sub_zero]
  -- `2 * TV = ∑ y |mu y - pi y|`
  have h2tv : 2 * Dist.tv mu (blStationaryDist p)
      = ∑ y, |Dist.mass mu y - Dist.mass (blStationaryDist p) y| := by
    simp only [Dist.tv, vectorTV]
    ring
  -- the sup-bound chain
  have hchain : |lam| ^ t * |f xM| ≤ |f xM| * (2 * Dist.tv mu (blStationaryDist p)) := by
    calc
      |lam| ^ t * |f xM|
          = |lam ^ t * f xM| := by rw [← abs_pow, ← abs_mul]
      _ = |∑ y, (Dist.mass mu y - Dist.mass (blStationaryDist p) y) * f y| := by
          rw [hE]
      _ ≤ ∑ y, |(Dist.mass mu y - Dist.mass (blStationaryDist p) y) * f y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, |Dist.mass mu y - Dist.mass (blStationaryDist p) y| * |f y| := by
          refine Finset.sum_congr rfl (fun y _ => abs_mul _ _)
      _ ≤ ∑ y, |Dist.mass mu y - Dist.mass (blStationaryDist p) y| * |f xM| := by
          refine Finset.sum_le_sum (fun y _ =>
            mul_le_mul_of_nonneg_left (hMle y (Finset.mem_univ y)) (abs_nonneg _))
      _ = |f xM| * ∑ y, |Dist.mass mu y - Dist.mass (blStationaryDist p) y| := by
          rw [← Finset.sum_mul, mul_comm]
      _ = |f xM| * (2 * Dist.tv mu (blStationaryDist p)) := by rw [← h2tv]
  have h4 : |lam| ^ t ≤ 2 * Dist.tv mu (blStationaryDist p) := by
    have hchain' : |f xM| * |lam| ^ t ≤ |f xM| * (2 * Dist.tv mu (blStationaryDist p)) := by
      rw [mul_comm]
      exact hchain
    exact le_of_mul_le_mul_left hchain' hMpos
  have h5 : blSpectralRadius p ^ t ≤ 2 * Dist.tv mu (blStationaryDist p) := by
    rw [← hjam]
    exact h4
  have h6 : blSpectralRadius p ^ t / 2 ≤ Dist.tv mu (blStationaryDist p) := by
    rw [div_le_iff₀ (by norm_num : (0 : Rat) < 2)]
    linarith
  exact h6

end WorstCaseTV

end FiniteDeck
end Shufflemath