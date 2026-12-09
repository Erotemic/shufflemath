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

/-! ### Centered density and the one-step density transport (guide §1b)

The upper bound iterates the *centered density* `g_mu = (mu - pi) / pi`
under the exchange kernel.  Detailed balance makes the density transport
exactly: `g_(apply mu K) = applyFn K g_mu` (`blCenteredDensity_apply`).
The variance inequality `bl_sq_abs_sum_le` converts the squared `L1`-type
sum `∑ pi * |g|` into the `pi`-weighted `L2` norm `weightedInner pi g g`,
which the Gram diagonalization of the next section contracts by `rho ^ 2`. -/

section CenteredDensity

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Centered density** (guide §1b): the ratio density
`g_mu(x) = (mu x - pi x) / pi x`, defined whenever `pi` is strictly
positive. -/
def blCenteredDensity (pi mu : Dist X) (x : X) : Rat :=
  (Dist.mass mu x - Dist.mass pi x) / Dist.mass pi x

theorem blCenteredDensity_mul (pi mu : Dist X) (hpi : ∀ x, 0 < Dist.mass pi x)
    (x : X) :
    Dist.mass pi x * blCenteredDensity pi mu x = Dist.mass mu x - Dist.mass pi x := by
  unfold blCenteredDensity
  field_simp [ne_of_gt (hpi x)]

theorem blCenteredDensity_centered (pi mu : Dist X) (hpi : ∀ x, 0 < Dist.mass pi x) :
    weightedInner pi (fun _ => 1) (blCenteredDensity pi mu) = 0 := by
  unfold weightedInner
  simp only [mul_one]
  rw [Finset.sum_congr rfl (fun x _ => blCenteredDensity_mul pi mu hpi x),
    Finset.sum_sub_distrib, Dist.sum_mass, Dist.sum_mass, sub_self]

/-- **One-step density transport** (guide §1b): under detailed balance the
centered density of the pushed-forward law is the kernel average of the
centered density, `g_(apply mu K) = applyFn K g_mu`.  Proof: multiply
both sides by `pi y > 0`, expand both masses by `apply_mass`, and use
detailed balance termwise; no spectral machinery. -/
theorem blCenteredDensity_apply (pi mu : Dist X) (K : FiniteKernel X X)
    (hpi : ∀ x, 0 < Dist.mass pi x) (hdb : DetailedBalance pi K) :
    blCenteredDensity pi (FiniteKernel.apply mu K) = applyFn K (blCenteredDensity pi mu) := by
  funext y
  apply (mul_left_cancel₀ (ne_of_gt (hpi y)))
  rw [blCenteredDensity_mul pi (FiniteKernel.apply mu K) hpi y]
  calc
    Dist.mass (FiniteKernel.apply mu K) y - Dist.mass pi y
        = ∑ x, (Dist.mass mu x - Dist.mass pi x) * Dist.mass (K x) y := by
      rw [← detailedBalance_implies_stationary pi K hdb y,
        FiniteKernel.apply_mass, FiniteKernel.apply_mass, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = ∑ x, Dist.mass pi y * (Dist.mass (K y) x * blCenteredDensity pi mu x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← blCenteredDensity_mul pi mu hpi x]
      calc
        Dist.mass pi x * blCenteredDensity pi mu x * Dist.mass (K x) y
            = (Dist.mass pi x * Dist.mass (K x) y) * blCenteredDensity pi mu x := by ring
        _ = (Dist.mass pi y * Dist.mass (K y) x) * blCenteredDensity pi mu x := by
            rw [hdb x y]
        _ = Dist.mass pi y * (Dist.mass (K y) x * blCenteredDensity pi mu x) := by ring
    _ = Dist.mass pi y * applyFn K (blCenteredDensity pi mu) y := by
      rw [applyFn, Finset.mul_sum]

/-- **Variance inequality** (guide §1b): `(∑ x, pi x * |g x|) ^ 2 <=
weightedInner pi g g`, from the nonnegativity of the variance
`∑ x, pi x * (|g x| - c) ^ 2` with `c = ∑ x, pi x * |g x|`, expanded by
`sq_abs` and the sum distributivity lemmas. -/
theorem bl_sq_abs_sum_le (pi : Dist X) (g : X → Rat) :
    (∑ x, Dist.mass pi x * |g x|) ^ 2 ≤ weightedInner pi g g := by
  let c := ∑ x, Dist.mass pi x * |g x|
  have hnonneg : 0 ≤ ∑ x, Dist.mass pi x * (|g x| - c) ^ 2 :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (Dist.mass_nonneg pi x) (sq_nonneg _))
  have hexpand : (∑ x, Dist.mass pi x * (|g x| - c) ^ 2) = weightedInner pi g g - c ^ 2 := by
    calc
      _ = ∑ x, (Dist.mass pi x * (g x * g x)
          - (2 * c) * (Dist.mass pi x * |g x|) + c ^ 2 * Dist.mass pi x) := by
        apply Finset.sum_congr rfl
        intro x _
        have hsq : |g x| ^ 2 = g x * g x := by rw [sq_abs, pow_two]
        calc
          Dist.mass pi x * (|g x| - c) ^ 2
              = Dist.mass pi x * (|g x| ^ 2 - 2 * |g x| * c + c ^ 2) := by ring
          _ = Dist.mass pi x * (g x * g x - 2 * |g x| * c + c ^ 2) := by rw [hsq]
          _ = Dist.mass pi x * (g x * g x) - (2 * c) * (Dist.mass pi x * |g x|)
              + c ^ 2 * Dist.mass pi x := by ring
      _ = weightedInner pi g g - c ^ 2 := by
        have h1 : (∑ x, (Dist.mass pi x * (g x * g x)
              - (2 * c) * (Dist.mass pi x * |g x|) + c ^ 2 * Dist.mass pi x))
            = (∑ x, Dist.mass pi x * (g x * g x))
              - (2 * c) * (∑ x, Dist.mass pi x * |g x|)
              + c ^ 2 * (∑ x, Dist.mass pi x) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
        rw [h1, Dist.sum_mass]
        have hw : (∑ x, Dist.mass pi x * (g x * g x)) = weightedInner pi g g := by
          unfold weightedInner
          exact Finset.sum_congr rfl (fun x _ => by ring)
        rw [hw]
        change weightedInner pi g g - 2 * c * c + c ^ 2 * 1
            = weightedInner pi g g - c ^ 2
        ring
  rw [hexpand] at hnonneg
  change c ^ 2 ≤ weightedInner pi g g
  linarith

end CenteredDensity

/-! ### Gram diagonalization of an orthogonal family (guide §1b)

A finite family that is pairwise orthogonal in the `pi`-weighted inner
product diagonalizes the Gram form of any linear combination:
`weightedInner pi (∑ i, c i • F i) (∑ i, c i • F i) = ∑ i, c i ^ 2 *
weightedInner pi (F i) (F i)`.  Bilinearity plus `Finset.sum_comm`; the
off-diagonal terms vanish by hypothesis. -/

section GramDiagonal

variable {X : Type*} [Fintype X] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bl_weightedInner_smul_smul (pi : Dist X) (u v : X → Rat) (a b : Rat) :
    weightedInner pi (a • u) (b • v) = a * b * weightedInner pi u v := by
  simp only [weightedInner, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ x, Dist.mass pi x * (a * u x) * (b * v x)
        = ∑ x, a * b * (Dist.mass pi x * u x * v x) := by
        refine Finset.sum_congr rfl (fun x _ => by ring)
    _ = a * b * ∑ x, Dist.mass pi x * u x * v x := by rw [← Finset.mul_sum]

theorem bl_weightedInner_sum_orthogonal (pi : Dist X) (F : ι → X → Rat) (c : ι → Rat)
    (hoff : ∀ i j : ι, i ≠ j → weightedInner pi (F i) (F j) = 0) :
    weightedInner pi (∑ i, c i • F i) (∑ i, c i • F i)
      = ∑ i, c i ^ 2 * weightedInner pi (F i) (F i) := by
  have hstep (i j : ι) : weightedInner pi (c i • F i) (c j • F j)
      = if i = j then c i ^ 2 * weightedInner pi (F i) (F i) else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [bl_weightedInner_smul_smul, ite_eq_left (rfl : i = i)]
      ring
    · rw [bl_weightedInner_smul_smul, ite_eq_right hij, hoff i j hij, mul_zero]
  have hxy (x : X) : Dist.mass pi x * (∑ i, c i * F i x) * (∑ j, c j * F j x)
      = ∑ i, ∑ j, Dist.mass pi x * (c i * F i x) * (c j * F j x) := by
    have h1 : Dist.mass pi x * (∑ i, c i * F i x)
        = ∑ i, Dist.mass pi x * (c i * F i x) := by rw [Finset.mul_sum]
    rw [h1]
    calc
      (∑ i, Dist.mass pi x * (c i * F i x)) * (∑ j, c j * F j x)
          = ∑ i, (Dist.mass pi x * (c i * F i x)) * (∑ j, c j * F j x) := by
          rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, Dist.mass pi x * (c i * F i x) * (c j * F j x) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
  calc
    weightedInner pi (∑ i, c i • F i) (∑ i, c i • F i)
        = ∑ x, Dist.mass pi x * (∑ i, c i * F i x) * (∑ j, c j * F j x) := by
        simp only [weightedInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = ∑ x, ∑ i, ∑ j, Dist.mass pi x * (c i * F i x) * (c j * F j x) := by
        rw [show (∑ x, Dist.mass pi x * (∑ i, c i * F i x) * (∑ j, c j * F j x))
            = ∑ x, ∑ i, ∑ j, Dist.mass pi x * (c i * F i x) * (c j * F j x) from
            Finset.sum_congr rfl (fun x _ => hxy x)]
    _ = ∑ i, ∑ j, ∑ x, Dist.mass pi x * (c i * F i x) * (c j * F j x) := by
        calc
          ∑ x, ∑ i, ∑ j, Dist.mass pi x * (c i * F i x) * (c j * F j x)
              = ∑ i, ∑ x, ∑ j, Dist.mass pi x * (c i * F i x) * (c j * F j x) :=
              Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ x, Dist.mass pi x * (c i * F i x) * (c j * F j x) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ j, (if i = j then c i ^ 2 * weightedInner pi (F i) (F i) else 0) := by
        refine Finset.sum_congr rfl (fun i _ =>
          Finset.sum_congr rfl (fun j _ => hstep i j))
    _ = ∑ i, c i ^ 2 * weightedInner pi (F i) (F i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne
          rw [ite_eq_right (Ne.symm hne)]
        · intro hneg
          exact absurd (Finset.mem_univ i) hneg

end GramDiagonal

/-! ### The projected eigenbasis and the density iteration (guide §1b)

The mode family bridges (`blProjectedModeFamily_zero`,
`blProjectedModeFamily_eigen`, `blProjectedModeFamily_ortho`,
`blProjectedModeFamily_mz`) are definitional unfoldings of the
`blProjectedMode*` API at `blProjectedModeFamily`, plus the pairwise
orthogonality and mean-zero facts already proved.  The density iteration
`blDensityIter` is the centered density of the `t`-step law, computed
recursively; `blDensityIter_eq` identifies it with
`blCenteredDensity pi (run K t mu)` by one-step transport, and
`blDensityIter_centered` shows every iterate stays centered. -/

section UpperBounds

variable (p : ExchangeAdmissible)

/-- The zeroth mode family entry is the constant `1` (definitional
unfolding of `blProjectedMode_zero`; `(0 : Fin (d+1)).val` reduces to `0`). -/
theorem blProjectedModeFamily_zero (p : ExchangeAdmissible) :
    blProjectedModeFamily p 0 = fun _ => 1 :=
  blProjectedMode_zero p

/-- Every mode family entry is an eigenfunction of the exchange kernel with
its Johnson eigenvalue (definitional unfolding of `blProjectedMode_eigen`). -/
theorem blProjectedModeFamily_eigen (p : ExchangeAdmissible)
    (i : Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1)) :
    applyFn (blExchangeKernel p) (blProjectedModeFamily p i)
      = fun x => blEigenvalue p.N p.m p.k i.val • blProjectedModeFamily p i x := by
  have h := blProjectedMode_eigen p i.val (blProjectedModeFamily_bounds p i).1
    (blProjectedModeFamily_bounds p i).2.1
  funext x
  simp only [smul_eq_mul]
  exact congrFun h x

/-- Pairwise orthogonality of the mode family in the `pi`-weighted inner
product (`weightedInner_blProjectedMode_eq_zero_of_ne_index`). -/
theorem blProjectedModeFamily_ortho (p : ExchangeAdmissible)
    (i j : Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1)) (hij : i ≠ j) :
    weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
        (blProjectedModeFamily p j) = 0 :=
  weightedInner_blProjectedMode_eq_zero_of_ne_index p i.val j.val
    (blProjectedModeFamily_bounds p i).1 (blProjectedModeFamily_bounds p i).2.1
    (blProjectedModeFamily_bounds p j).1 (blProjectedModeFamily_bounds p j).2.1
    (Fin.val_ne_iff.mpr hij) (blProjectedModeFamily_bounds p i).2.2
    (blProjectedModeFamily_bounds p j).2.2

/-- Mean zero of every nonzero mode family entry (`blProjectedMode_meanZero`). -/
theorem blProjectedModeFamily_mz (p : ExchangeAdmissible)
    (i : Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1)) (hi : i ≠ 0) :
    ∑ y, Dist.mass (blStationaryDist p) y * blProjectedModeFamily p i y = 0 :=
  blProjectedMode_meanZero p i.val (blProjectedModeFamily_bounds p i).1
    (blProjectedModeFamily_bounds p i).2.1
    (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi))
    (blProjectedModeFamily_bounds p i).2.2

/-- Diagonal Gram entries of the mode family are nonnegative. -/
theorem blProjectedModeFamily_hw (p : ExchangeAdmissible)
    (i : Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1)) :
    0 ≤ weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
        (blProjectedModeFamily p i) := by
  simp only [weightedInner]
  refine Finset.sum_nonneg (fun x _ => ?_)
  rw [mul_assoc]
  exact mul_nonneg (Dist.mass_nonneg _ _) (mul_self_nonneg _)

/-- **Density iteration** (guide §1b): the centered density of the law
after `t` steps, computed recursively — step `0` is `blCenteredDensity pi mu`
and each successor step applies `applyFn` of the exchange kernel. -/
noncomputable def blDensityIter (p : ExchangeAdmissible)
    (mu : Dist (BLState p.N p.m p.r)) : Nat → (BLState p.N p.m p.r → Rat)
  | 0 => blCenteredDensity (blStationaryDist p) mu
  | n + 1 => applyFn (blExchangeKernel p) (blDensityIter p mu n)

/-- The density iteration is the centered density of the `t`-step law. -/
theorem blDensityIter_eq (p : ExchangeAdmissible)
    (mu : Dist (BLState p.N p.m p.r)) (t : Nat) :
    blDensityIter p mu t
      = blCenteredDensity (blStationaryDist p)
        (FiniteKernel.run (blExchangeKernel p) t mu) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show blDensityIter p mu (t + 1)
        = applyFn (blExchangeKernel p) (blDensityIter p mu t) from rfl,
      ih,
      ← blCenteredDensity_apply (blStationaryDist p)
        (FiniteKernel.run (blExchangeKernel p) t mu) (blExchangeKernel p)
        (fun y => blStationary_pos p y) (blDetailedBalance p),
      FiniteKernel.run_succ_add]

/-- Every density iterate is centered. -/
theorem blDensityIter_centered (p : ExchangeAdmissible)
    (mu : Dist (BLState p.N p.m p.r)) (t : Nat) :
    ∑ y, Dist.mass (blStationaryDist p) y * blDensityIter p mu t y = 0 := by
  induction t with
  | zero =>
    have h := blCenteredDensity_centered (blStationaryDist p) mu
      (fun y => blStationary_pos p y)
    simp only [weightedInner, mul_one] at h
    exact h
  | succ t ih =>
    show ∑ y, Dist.mass (blStationaryDist p) y
        * applyFn (blExchangeKernel p) (blDensityIter p mu t) y = 0
    have hrowF : applyFn (blExchangeKernel p) (fun _ => (1 : Rat))
        = fun _ => (1 : Rat) := by
      funext x
      simp only [applyFn, mul_one]
      have h := Dist.sum_mass
        (FiniteKernel.apply (Dist.pointMass x) (blExchangeKernel p))
      rw [FiniteKernel.apply_pointMass] at h
      exact h
    have hsa := selfAdjoint_of_detailedBalance (blStationaryDist p)
      (blExchangeKernel p) (blDetailedBalance p) (fun _ => (1 : Rat))
      (blDensityIter p mu t)
    rw [hrowF] at hsa
    simp only [weightedInner, mul_one] at hsa
    rw [hsa]
    exact ih

end UpperBounds

/-! ### Basis expansion (guide §1b)

`bl_basis_expand` writes every macrostate function in the projected-mode
eigenbasis via `Basis.repr`; `bl_repr_zero_eq_sum` shows that pairing with
the constant `1` extracts the zeroth coefficient, which is exactly the
centering condition. -/

section BasisExpansion

variable (p : ExchangeAdmissible)

/-- The zeroth mode contributes total mass `1` against `pi`. -/
theorem blProjectedModeFamily_sum_zero (p : ExchangeAdmissible) :
    ∑ y, Dist.mass (blStationaryDist p) y * blProjectedModeFamily p 0 y = 1 := by
  simp only [blProjectedModeFamily_zero p, mul_one]
  exact Dist.sum_mass _

/-- **Basis expansion** (guide §1b): every macrostate function equals its
expansion in the projected-mode eigenbasis `blProjectedModeBasis p`. -/
theorem bl_basis_expand (p : ExchangeAdmissible) (h : BLState p.N p.m p.r → Rat) :
    h = ∑ i : Fin (blModeDegree p + 1),
      ((blProjectedModeBasis p).repr h) i • blProjectedModeFamily p i := by
  have hcoe : (blProjectedModeBasis p : Fin (min (min p.m (p.N - p.m))
      (min p.r (p.N - p.r)) + 1) → (BLState p.N p.m p.r → Rat))
      = blProjectedModeFamily p := by
    simp only [blProjectedModeBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  -- Expand `h` in the basis at its native (min) index type.  The
  -- `linearCombination` term is produced by the rewrite, never written by hand.
  have hsupp : (blProjectedModeBasis p).repr h ∈
      Finsupp.supported Rat Rat
        (↑(Finset.univ : Finset (Fin (min (min p.m (p.N - p.m))
          (min p.r (p.N - p.r)) + 1)))) := by
    rw [Finsupp.mem_supported, Finset.coe_univ]
    exact Set.subset_univ _
  have hexp : h = ∑ i : Fin (min (min p.m (p.N - p.m))
      (min p.r (p.N - p.r)) + 1),
      ((blProjectedModeBasis p).repr h) i
        • (blProjectedModeBasis p : Fin (min (min p.m (p.N - p.m))
          (min p.r (p.N - p.r)) + 1) → (BLState p.N p.m p.r → Rat)) i := by
    rw [← Finsupp.linearCombination_apply_of_mem_supported (R := Rat) (hs := hsupp)]
    rw [Module.Basis.linearCombination_repr]
  -- Re-express the basis coercion pointwise as the projected-mode family.
  have hstep : (∑ i : Fin (min (min p.m (p.N - p.m))
      (min p.r (p.N - p.r)) + 1),
      ((blProjectedModeBasis p).repr h) i
        • (blProjectedModeBasis p : Fin (min (min p.m (p.N - p.m))
          (min p.r (p.N - p.r)) + 1) → (BLState p.N p.m p.r → Rat)) i)
      = ∑ i : Fin (min (min p.m (p.N - p.m))
        (min p.r (p.N - p.r)) + 1),
        ((blProjectedModeBasis p).repr h) i • blProjectedModeFamily p i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [congrFun hcoe i]
  exact hexp.trans hstep

/-- Pairing with the constant function `1` extracts the zeroth basis
coefficient of `g` (guide §1b: the centering condition is `c_0 = 0`). -/
theorem bl_repr_zero_eq_sum (p : ExchangeAdmissible)
    (g : BLState p.N p.m p.r → Rat) :
    ∑ y, Dist.mass (blStationaryDist p) y * g y
      = (blProjectedModeBasis p).repr g (0 : Fin (blModeDegree p + 1)) := by
  have hgy (x : BLState p.N p.m p.r) : g x = ∑ i : Fin (blModeDegree p + 1),
      ((blProjectedModeBasis p).repr g i) * blProjectedModeFamily p i x := by
    have := congrFun (bl_basis_expand p g) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have h1 : (∑ y, Dist.mass (blStationaryDist p) y * g y)
      = ∑ y, ∑ i : Fin (blModeDegree p + 1),
        Dist.mass (blStationaryDist p) y
          * ((blProjectedModeBasis p).repr g i * blProjectedModeFamily p i y) := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hgy y, Finset.mul_sum]
  have h2 : (∑ y, ∑ i : Fin (blModeDegree p + 1),
        Dist.mass (blStationaryDist p) y
          * ((blProjectedModeBasis p).repr g i * blProjectedModeFamily p i y))
      = ∑ i ∈ (Finset.univ : Finset (Fin (blModeDegree p + 1))),
        ((blProjectedModeBasis p).repr g i)
          * ∑ y, Dist.mass (blStationaryDist p) y * blProjectedModeFamily p i y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h3 : (∑ y, Dist.mass (blStationaryDist p) y
          * ((blProjectedModeBasis p).repr g i * blProjectedModeFamily p i y))
        = ∑ y, ((blProjectedModeBasis p).repr g i)
          * (Dist.mass (blStationaryDist p) y * blProjectedModeFamily p i y) :=
      Finset.sum_congr rfl (fun y _ => by ring)
    rw [h3, ← Finset.mul_sum]
  have hoff : ∀ b ∈ (Finset.univ : Finset (Fin (blModeDegree p + 1))),
      b ≠ 0 → ((blProjectedModeBasis p).repr g) b
        * ∑ y, Dist.mass (blStationaryDist p) y * blProjectedModeFamily p b y = 0 := by
    intro b _ hb
    rw [blProjectedModeFamily_mz p b hb]
    exact mul_zero _
  have hnz : (0 : Fin (blModeDegree p + 1)) ∉
      (Finset.univ : Finset (Fin (blModeDegree p + 1)))
      → ((blProjectedModeBasis p).repr g) 0
        * ∑ y, Dist.mass (blStationaryDist p) y * blProjectedModeFamily p 0 y = 0 :=
    fun h => absurd (Finset.mem_univ 0) h
  have h0 : (∑ y, Dist.mass (blStationaryDist p) y
      * blProjectedModeFamily p (0 : Fin (blModeDegree p + 1)) y) = 1 :=
    blProjectedModeFamily_sum_zero p
  rw [h1, h2, Finset.sum_eq_single 0 hoff hnz, h0, mul_one]

end BasisExpansion

/-! ### One-step L2 contraction and the spectral TV upper bound (guide §1b) -/

section OneStepContraction

variable (p : ExchangeAdmissible)

/-- **One-step L2 contraction** (guide §1b): for a centered `g`, one application
of the exchange kernel contracts the `pi`-weighted L2 norm by `rho^2`.  Proof:
expand `g` and `applyFn K g` in the projected-mode eigenbasis, diagonalize both
Gram matrices, and bound each mode's eigenvalue square by `rho^2`. -/
theorem bl_applyFn_contraction (g : BLState p.N p.m p.r → Rat)
    (hmz : ∑ y, Dist.mass (blStationaryDist p) y * g y = 0) :
    weightedInner (blStationaryDist p) (applyFn (blExchangeKernel p) g)
        (applyFn (blExchangeKernel p) g)
      ≤ blSpectralRadius p ^ 2 * weightedInner (blStationaryDist p) g g := by
  -- the zeroth basis coefficient of a centered `g` vanishes
  have hc0 : (blProjectedModeBasis p).repr g (0 : Fin (blModeDegree p + 1)) = 0 := by
    rw [← bl_repr_zero_eq_sum p g]
    exact hmz
  -- pointwise basis expansion of `g`
  have hgy (y : BLState p.N p.m p.r) : g y = ∑ i : Fin (blModeDegree p + 1),
      (blProjectedModeBasis p).repr g i * blProjectedModeFamily p i y := by
    have := congrFun (bl_basis_expand p g) y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this
  -- `applyFn K g` expanded with eigenvalue-scaled coefficients
  have happly : applyFn (blExchangeKernel p) g
      = ∑ i : Fin (blModeDegree p + 1),
        ((blProjectedModeBasis p).repr g i * blEigenvalue p.N p.m p.k i.val)
          • blProjectedModeFamily p i := by
    funext x
    calc
      applyFn (blExchangeKernel p) g x
          = ∑ y, Dist.mass (blExchangeKernel p x) y * g y := rfl
      _ = ∑ y, Dist.mass (blExchangeKernel p x) y
          * ∑ i : Fin (blModeDegree p + 1),
            (blProjectedModeBasis p).repr g i * blProjectedModeFamily p i y := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [hgy y]
      _ = ∑ y, ∑ i : Fin (blModeDegree p + 1), Dist.mass (blExchangeKernel p x) y
          * ((blProjectedModeBasis p).repr g i * blProjectedModeFamily p i y) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ i : Fin (blModeDegree p + 1), ∑ y, Dist.mass (blExchangeKernel p x) y
          * ((blProjectedModeBasis p).repr g i * blProjectedModeFamily p i y) := by
          rw [Finset.sum_comm]
      _ = ∑ i : Fin (blModeDegree p + 1), (blProjectedModeBasis p).repr g i
          * ∑ y, Dist.mass (blExchangeKernel p x) y * blProjectedModeFamily p i y := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have h3 : (∑ y, Dist.mass (blExchangeKernel p x) y
              * ((blProjectedModeBasis p).repr g i * blProjectedModeFamily p i y))
              = ∑ y, (blProjectedModeBasis p).repr g i
                * (Dist.mass (blExchangeKernel p x) y * blProjectedModeFamily p i y) :=
            Finset.sum_congr rfl (fun y _ => by ring)
          rw [h3, ← Finset.mul_sum]
      _ = ∑ i : Fin (blModeDegree p + 1), (blProjectedModeBasis p).repr g i
          * (blEigenvalue p.N p.m p.k i.val * blProjectedModeFamily p i x) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have heig : ∑ y, Dist.mass (blExchangeKernel p x) y
              * blProjectedModeFamily p i y
              = blEigenvalue p.N p.m p.k i.val * blProjectedModeFamily p i x := by
            have h := congrFun (blProjectedModeFamily_eigen p i) x
            simp only [applyFn, smul_eq_mul] at h
            exact h
          rw [heig]
      _ = ∑ i : Fin (blModeDegree p + 1),
          ((blProjectedModeBasis p).repr g i * blEigenvalue p.N p.m p.k i.val)
          * blProjectedModeFamily p i x := by
          refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = (∑ i : Fin (blModeDegree p + 1),
          ((blProjectedModeBasis p).repr g i * blEigenvalue p.N p.m p.k i.val)
            • blProjectedModeFamily p i) x := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  -- pairwise orthogonality at the `blModeDegree` index type
  have hoff : ∀ i j : Fin (blModeDegree p + 1),
      i ≠ j → weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
        (blProjectedModeFamily p j) = 0 :=
    fun i j hij => blProjectedModeFamily_ortho p i j hij
  -- Gram diagonalization of `applyFn K g`
  have hgram1 : weightedInner (blStationaryDist p) (applyFn (blExchangeKernel p) g)
      (applyFn (blExchangeKernel p) g)
      = ∑ i : Fin (blModeDegree p + 1),
        ((blProjectedModeBasis p).repr g i * blEigenvalue p.N p.m p.k i.val) ^ 2
          * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
            (blProjectedModeFamily p i) := by
    rw [happly]
    exact bl_weightedInner_sum_orthogonal (blStationaryDist p)
      (blProjectedModeFamily p)
      (fun i => (blProjectedModeBasis p).repr g i * blEigenvalue p.N p.m p.k i.val)
      hoff
  -- Gram diagonalization of `g`
  have hgram2 : weightedInner (blStationaryDist p) g g
      = ∑ i : Fin (blModeDegree p + 1),
        (blProjectedModeBasis p).repr g i ^ 2
          * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
            (blProjectedModeFamily p i) := by
    conv_lhs => rw [bl_basis_expand p g]
    exact bl_weightedInner_sum_orthogonal (blStationaryDist p)
      (blProjectedModeFamily p) (fun i => (blProjectedModeBasis p).repr g i) hoff
  -- termwise eigenvalue bound
  have hterm (i : Fin (blModeDegree p + 1)) :
      ((blProjectedModeBasis p).repr g i * blEigenvalue p.N p.m p.k i.val) ^ 2
        * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
          (blProjectedModeFamily p i)
      ≤ blSpectralRadius p ^ 2
        * ((blProjectedModeBasis p).repr g i ^ 2
          * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
            (blProjectedModeFamily p i)) := by
    by_cases hi0 : i = 0
    · subst hi0
      simp [hc0]
    · have h1 : 1 ≤ i.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi0)
      have hvald : i.val ≤ blModeDegree p := (blProjectedModeFamily_bounds p i).2.2
      have hlr : |blEigenvalue p.N p.m p.k i.val| ≤ blSpectralRadius p :=
        blEigenvalue_abs_le_spectralRadius p i.val h1 hvald
      have hsq : blEigenvalue p.N p.m p.k i.val ^ 2 ≤ blSpectralRadius p ^ 2 := by
        have h1' : blEigenvalue p.N p.m p.k i.val ^ 2
            = |blEigenvalue p.N p.m p.k i.val| ^ 2 := by rw [← sq_abs]
        have h2' : |blEigenvalue p.N p.m p.k i.val| ^ 2 ≤ blSpectralRadius p ^ 2 := by
          rw [pow_two, pow_two]
          exact mul_self_le_mul_self (abs_nonneg _) hlr
        linarith
      have hw : 0 ≤ weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
          (blProjectedModeFamily p i) := blProjectedModeFamily_hw p i
      calc
        ((blProjectedModeBasis p).repr g i * blEigenvalue p.N p.m p.k i.val) ^ 2
            * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
              (blProjectedModeFamily p i)
            = (blProjectedModeBasis p).repr g i ^ 2
              * blEigenvalue p.N p.m p.k i.val ^ 2
              * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
                (blProjectedModeFamily p i) := by ring
        _ ≤ (blProjectedModeBasis p).repr g i ^ 2 * blSpectralRadius p ^ 2
            * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
              (blProjectedModeFamily p i) := by
            apply mul_le_mul_of_nonneg_right _ hw
            exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = blSpectralRadius p ^ 2 * ((blProjectedModeBasis p).repr g i ^ 2
            * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
              (blProjectedModeFamily p i)) := by ring
  -- combine the diagonalizations termwise
  calc
    weightedInner (blStationaryDist p) (applyFn (blExchangeKernel p) g)
        (applyFn (blExchangeKernel p) g)
        = ∑ i : Fin (blModeDegree p + 1),
          ((blProjectedModeBasis p).repr g i * blEigenvalue p.N p.m p.k i.val) ^ 2
            * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
              (blProjectedModeFamily p i) := hgram1
    _ ≤ ∑ i : Fin (blModeDegree p + 1),
        blSpectralRadius p ^ 2
          * ((blProjectedModeBasis p).repr g i ^ 2
            * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
              (blProjectedModeFamily p i)) :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = blSpectralRadius p ^ 2
        * ∑ i : Fin (blModeDegree p + 1),
          (blProjectedModeBasis p).repr g i ^ 2
            * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
              (blProjectedModeFamily p i) := by rw [← Finset.mul_sum]
    _ = blSpectralRadius p ^ 2 * weightedInner (blStationaryDist p) g g := by
        rw [hgram2]

end OneStepContraction

/-! ### Chi-square identities for the centered density (guide §1b) -/

section UpperTVSq

variable {X : Type*} [Fintype X]

/-- The `pi`-weighted L2 norm of the centered density is the chi-square
divergence. -/
theorem blCenteredDensity_sq (pi mu : Dist X) (hpi : ∀ x, 0 < Dist.mass pi x) :
    weightedInner pi (blCenteredDensity pi mu) (blCenteredDensity pi mu)
      = ∑ x, (Dist.mass mu x - Dist.mass pi x) ^ 2 / Dist.mass pi x := by
  simp only [weightedInner, blCenteredDensity]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  field_simp [ne_of_gt (hpi x)]

end UpperTVSq

section UpperTVChi

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Chi-square divergence of a point mass. -/
theorem bl_chi2_pointMass (pi : Dist X) (x : X) (hpi : ∀ y, 0 < Dist.mass pi y) :
    ∑ y, (Dist.mass (Dist.pointMass x) y - Dist.mass pi y) ^ 2 / Dist.mass pi y
      = 1 / Dist.mass pi x - 1 := by
  have hx : x ∈ (Finset.univ : Finset X) := Finset.mem_univ x
  rw [← Finset.add_sum_erase _ _ hx]
  have hfirst : (Dist.mass (Dist.pointMass x) x - Dist.mass pi x) ^ 2 / Dist.mass pi x
      = (1 - Dist.mass pi x) ^ 2 / Dist.mass pi x := by
    rw [Dist.mass_pointMass, ite_eq_left (rfl : x = x)]
  rw [hfirst]
  have hrest : ∑ y ∈ Finset.erase (Finset.univ : Finset X) x,
      (Dist.mass (Dist.pointMass x) y - Dist.mass pi y) ^ 2 / Dist.mass pi y
      = 1 - Dist.mass pi x := by
    have hper (y : X) (hy : y ∈ Finset.erase (Finset.univ : Finset X) x) :
        (Dist.mass (Dist.pointMass x) y - Dist.mass pi y) ^ 2 / Dist.mass pi y
          = Dist.mass pi y := by
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy
      have hm : Dist.mass (Dist.pointMass x) y = 0 := by
        rw [Dist.mass_pointMass, ite_eq_right hyx]
      rw [hm]
      field_simp [ne_of_gt (hpi y)]
      ring
    rw [Finset.sum_congr rfl (fun y hy => hper y hy)]
    have h1 : ∑ y ∈ (Finset.univ : Finset X), Dist.mass pi y = 1 := Dist.sum_mass pi
    have h2 : Dist.mass pi x
        + ∑ y ∈ Finset.erase (Finset.univ : Finset X) x, Dist.mass pi y = 1 :=
      (Finset.add_sum_erase _ _ hx).trans h1
    linarith
  rw [hrest]
  field_simp [ne_of_gt (hpi x)]
  ring

end UpperTVChi

/-! ### Spectral TV upper bounds and the mixing-time consequence (guide §1b/§1c) -/

section UpperTV

variable (p : ExchangeAdmissible)

/-- Inducting the one-step contraction: `t` steps contract the centered L2 norm
by `rho ^ (2 * t)`. -/
theorem blDensityIter_sq_le (mu : Dist (BLState p.N p.m p.r)) (t : Nat) :
    weightedInner (blStationaryDist p) (blDensityIter p mu t) (blDensityIter p mu t)
      ≤ blSpectralRadius p ^ (2 * t)
        * weightedInner (blStationaryDist p)
          (blCenteredDensity (blStationaryDist p) mu)
          (blCenteredDensity (blStationaryDist p) mu) := by
  induction t with
  | zero =>
      rw [Nat.mul_zero, pow_zero, one_mul]
      exact le_rfl
  | succ t ih =>
      have hstep : blDensityIter p mu (t + 1)
          = applyFn (blExchangeKernel p) (blDensityIter p mu t) := rfl
      have hcontr := bl_applyFn_contraction p (blDensityIter p mu t)
        (blDensityIter_centered p mu t)
      calc
        weightedInner (blStationaryDist p) (blDensityIter p mu (t + 1))
            (blDensityIter p mu (t + 1))
          = weightedInner (blStationaryDist p)
              (applyFn (blExchangeKernel p) (blDensityIter p mu t))
              (applyFn (blExchangeKernel p) (blDensityIter p mu t)) := by
            rw [hstep]
        _ ≤ blSpectralRadius p ^ 2
            * weightedInner (blStationaryDist p) (blDensityIter p mu t)
              (blDensityIter p mu t) := hcontr
        _ ≤ blSpectralRadius p ^ 2
            * (blSpectralRadius p ^ (2 * t)
              * weightedInner (blStationaryDist p)
                (blCenteredDensity (blStationaryDist p) mu)
                (blCenteredDensity (blStationaryDist p) mu)) :=
            mul_le_mul_of_nonneg_left ih
              (pow_nonneg (blSpectralRadius_nonneg p) 2)
        _ = blSpectralRadius p ^ (2 * (t + 1))
            * weightedInner (blStationaryDist p)
              (blCenteredDensity (blStationaryDist p) mu)
              (blCenteredDensity (blStationaryDist p) mu) := by
            rw [show 2 * (t + 1) = 2 + 2 * t by ring, pow_add]
            ring

/-- **Spectral TV upper bound** (guide §1b): `4 * TV^2` after `t` steps is at
most `rho^(2t)` times the chi-square divergence of the initial law. -/
theorem bl_tv_sq_le (mu : Dist (BLState p.N p.m p.r)) (t : Nat) :
    4 * Dist.tv (FiniteKernel.run (blExchangeKernel p) t mu)
        (blStationaryDist p) ^ 2
      ≤ blSpectralRadius p ^ (2 * t)
        * ∑ x, (Dist.mass mu x - Dist.mass (blStationaryDist p) x) ^ 2
          / Dist.mass (blStationaryDist p) x := by
  have hpi (x : BLState p.N p.m p.r) : 0 < Dist.mass (blStationaryDist p) x :=
    blStationary_pos p x
  have h2tv : 2 * Dist.tv (FiniteKernel.run (blExchangeKernel p) t mu)
      (blStationaryDist p)
      = ∑ y, |Dist.mass (FiniteKernel.run (blExchangeKernel p) t mu) y
        - Dist.mass (blStationaryDist p) y| := by
    simp only [Dist.tv, vectorTV]
    ring
  calc
    4 * Dist.tv (FiniteKernel.run (blExchangeKernel p) t mu)
        (blStationaryDist p) ^ 2
        = (2 * Dist.tv (FiniteKernel.run (blExchangeKernel p) t mu)
            (blStationaryDist p)) ^ 2 := by ring
    _ = (∑ y, |Dist.mass (FiniteKernel.run (blExchangeKernel p) t mu) y
        - Dist.mass (blStationaryDist p) y|) ^ 2 := by rw [h2tv]
    _ = (∑ y, Dist.mass (blStationaryDist p) y
        * |blDensityIter p mu t y|) ^ 2 := by
        refine congrArg (fun z => z ^ 2) (Finset.sum_congr rfl (fun y _ => ?_))
        have h1 : Dist.mass (blStationaryDist p) y * blDensityIter p mu t y
            = Dist.mass (FiniteKernel.run (blExchangeKernel p) t mu) y
              - Dist.mass (blStationaryDist p) y := by
          rw [blDensityIter_eq p mu t]
          exact blCenteredDensity_mul (blStationaryDist p)
            (FiniteKernel.run (blExchangeKernel p) t mu) hpi y
        rw [← h1, abs_mul, abs_of_nonneg (Dist.mass_nonneg (blStationaryDist p) y)]
    _ ≤ weightedInner (blStationaryDist p) (blDensityIter p mu t)
        (blDensityIter p mu t) :=
        bl_sq_abs_sum_le (blStationaryDist p) (blDensityIter p mu t)
    _ ≤ blSpectralRadius p ^ (2 * t)
        * weightedInner (blStationaryDist p)
          (blCenteredDensity (blStationaryDist p) mu)
          (blCenteredDensity (blStationaryDist p) mu) :=
        blDensityIter_sq_le p mu t
    _ = blSpectralRadius p ^ (2 * t)
        * ∑ x, (Dist.mass mu x - Dist.mass (blStationaryDist p) x) ^ 2
          / Dist.mass (blStationaryDist p) x := by
        rw [blCenteredDensity_sq (blStationaryDist p) mu hpi]

/-- The point-mass specialization: chi-square of a point mass is
`1 / pi(x) - 1`. -/
theorem blProjectedMode_tv_sq_le (x : BLState p.N p.m p.r) (t : Nat) :
    4 * Dist.tv (FiniteKernel.run (blExchangeKernel p) t (Dist.pointMass x))
        (blStationaryDist p) ^ 2
      ≤ blSpectralRadius p ^ (2 * t)
        * (1 / Dist.mass (blStationaryDist p) x - 1) := by
  have h1 := bl_tv_sq_le p (Dist.pointMass x) t
  rw [bl_chi2_pointMass (blStationaryDist p) x (fun y => blStationary_pos p y)] at h1
  exact h1

/-- **Spectral mixing time** (guide §1c, upper half): if the spectral radius is
`< 1`, then beyond an explicit time every initial law is within `eps` in TV of
stationary.  No positive mixing gap is claimed at `rho = 1`. -/
theorem bl_tv_mixing (hρ : blSpectralRadius p < 1) (eps : Rat) (heps : 0 < eps) :
    ∃ T, ∀ t, T ≤ t →
      ∀ mu : Dist (BLState p.N p.m p.r),
        Dist.tv (FiniteKernel.run (blExchangeKernel p) t mu)
          (blStationaryDist p) < eps := by
  have hpi (x : BLState p.N p.m p.r) : 0 < Dist.mass (blStationaryDist p) x :=
    blStationary_pos p x
  obtain ⟨xM, _, hMle⟩ := Finset.exists_max_image
    (Finset.univ : Finset (BLState p.N p.m p.r))
    (fun y => 1 / Dist.mass (blStationaryDist p) y)
    ⟨blStateHi p, Finset.mem_univ _⟩
  set M := 1 / Dist.mass (blStationaryDist p) xM with hMdef
  -- the chi-square divergence is uniformly bounded by `M - 1`
  have hchi2 (mu : Dist (BLState p.N p.m p.r)) :
      ∑ x, (Dist.mass mu x - Dist.mass (blStationaryDist p) x) ^ 2
          / Dist.mass (blStationaryDist p) x ≤ M - 1 := by
    have hterm (x : BLState p.N p.m p.r) :
        (Dist.mass mu x - Dist.mass (blStationaryDist p) x) ^ 2
            / Dist.mass (blStationaryDist p) x
          = Dist.mass mu x ^ 2 / Dist.mass (blStationaryDist p) x
            - 2 * Dist.mass mu x + Dist.mass (blStationaryDist p) x := by
      have hb : Dist.mass (blStationaryDist p) x ≠ 0 := ne_of_gt (hpi x)
      rw [div_eq_iff hb, add_mul, sub_mul, div_mul_cancel₀ _ hb]
      ring
    have hsplit : ∑ x, (Dist.mass mu x ^ 2 / Dist.mass (blStationaryDist p) x
        - 2 * Dist.mass mu x + Dist.mass (blStationaryDist p) x)
        = ∑ x, Dist.mass mu x ^ 2 / Dist.mass (blStationaryDist p) x - 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Dist.sum_mass mu, Dist.sum_mass (blStationaryDist p)]
      ring
    have hbound : ∑ x, Dist.mass mu x ^ 2 / Dist.mass (blStationaryDist p) x ≤ M := by
      calc
        ∑ x, Dist.mass mu x ^ 2 / Dist.mass (blStationaryDist p) x
            ≤ ∑ x, Dist.mass mu x * M := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            have hmu1 : Dist.mass mu x ≤ 1 := by
              have h2 : Dist.mass mu x ≤ ∑ y, Dist.mass mu y :=
                Finset.single_le_sum (fun y _ => Dist.mass_nonneg mu y)
                  (Finset.mem_univ x)
              rwa [Dist.sum_mass] at h2
            have h3 : Dist.mass mu x ^ 2 / Dist.mass (blStationaryDist p) x
                = Dist.mass mu x
                  * (Dist.mass mu x / Dist.mass (blStationaryDist p) x) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, pow_two]
              ring
            have h4 : Dist.mass mu x / Dist.mass (blStationaryDist p) x ≤ M := by
              have h5 : Dist.mass mu x / Dist.mass (blStationaryDist p) x
                  ≤ 1 / Dist.mass (blStationaryDist p) x := by
                rw [div_eq_mul_inv, div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right hmu1
                  (inv_nonneg.mpr (le_of_lt (hpi x)))
              exact le_trans h5 (hMle x (Finset.mem_univ x))
            rw [h3]
            exact mul_le_mul_of_nonneg_left h4 (Dist.mass_nonneg mu x)
        _ = (∑ x, Dist.mass mu x) * M := by rw [← Finset.sum_mul]
        _ = 1 * M := by rw [Dist.sum_mass]
        _ = M := by ring
    rw [Finset.sum_congr rfl (fun x _ => hterm x), hsplit]
    exact sub_le_sub_right hbound 1
  by_cases hM1 : M - 1 = 0
  · -- the bound forces chi-square = 0, hence TV = 0 for every law
    use 0
    intro t _ mu
    have hchi2z : ∑ x, (Dist.mass mu x - Dist.mass (blStationaryDist p) x) ^ 2
        / Dist.mass (blStationaryDist p) x = 0 := by
      have hnn : 0 ≤ ∑ x, (Dist.mass mu x - Dist.mass (blStationaryDist p) x) ^ 2
          / Dist.mass (blStationaryDist p) x :=
        Finset.sum_nonneg (fun x _ =>
          div_nonneg (sq_nonneg _) (le_of_lt (hpi x)))
      have := hchi2 mu
      linarith
    have hle := bl_tv_sq_le p mu t
    rw [hchi2z] at hle
    have hle' : 4 * Dist.tv (FiniteKernel.run (blExchangeKernel p) t mu)
        (blStationaryDist p) ^ 2 ≤ 0 := by
      simpa using hle
    have htv0 : Dist.tv (FiniteKernel.run (blExchangeKernel p) t mu)
        (blStationaryDist p) = 0 := by
      by_contra hne
      have hpos : 0 < Dist.tv (FiniteKernel.run (blExchangeKernel p) t mu)
          (blStationaryDist p) :=
        lt_of_le_of_ne (Dist.tv_nonneg _ _) (Ne.symm hne)
      have hsq : 0 < 4 * Dist.tv (FiniteKernel.run (blExchangeKernel p) t mu)
          (blStationaryDist p) ^ 2 := by positivity
      linarith
    rw [htv0]
    exact heps
  · -- `M - 1 > 0`: pick `T` with `rho^(2T) * (M - 1) < 4 * eps^2`
    have hM1ge : 1 ≤ M := by
      have h1 : (1 : Rat) / Dist.mass (blStationaryDist p) (blStateHi p)
          ≤ M := hMle (blStateHi p) (Finset.mem_univ _)
      have h2 : (1 : Rat) ≤ 1 / Dist.mass (blStationaryDist p) (blStateHi p) := by
        have hpi1 : Dist.mass (blStationaryDist p) (blStateHi p) ≤ 1 := by
          have h2' : Dist.mass (blStationaryDist p) (blStateHi p)
              ≤ ∑ y, Dist.mass (blStationaryDist p) y :=
            Finset.single_le_sum (fun y _ => Dist.mass_nonneg _ _) (Finset.mem_univ _)
          rwa [Dist.sum_mass] at h2'
        have h3 : (1 : Rat) / Dist.mass (blStationaryDist p) (blStateHi p)
            = (Dist.mass (blStationaryDist p) (blStateHi p))⁻¹ := by
          rw [div_eq_mul_inv, one_mul]
        rw [h3, one_le_inv₀ (hpi (blStateHi p))]
        exact hpi1
      linarith
    have hM1p : 0 < M - 1 :=
      lt_of_le_of_ne (sub_nonneg.mpr hM1ge) (Ne.symm hM1)
    have hrho2 : blSpectralRadius p ^ 2 < 1 := by
      rw [pow_two]
      calc
        blSpectralRadius p * blSpectralRadius p ≤ blSpectralRadius p * 1 :=
          mul_le_mul_of_nonneg_left (le_of_lt hρ) (blSpectralRadius_nonneg p)
        _ = blSpectralRadius p := mul_one _
        _ < 1 := hρ
    have h4e : (0 : Rat) < 4 * eps ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_pos heps)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos h4e hM1p) hrho2
    use n
    intro t ht mu
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
    subst hk
    have hpow1 : (blSpectralRadius p ^ 2) ^ k ≤ 1 :=
      pow_le_one₀ (sq_nonneg _) (le_of_lt hrho2)
    have hfinal : blSpectralRadius p ^ (2 * (n + k)) * (M - 1) < 4 * eps ^ 2 := by
      calc
        blSpectralRadius p ^ (2 * (n + k)) * (M - 1)
            = (blSpectralRadius p ^ 2) ^ n * (blSpectralRadius p ^ 2) ^ k
              * (M - 1) := by rw [pow_mul, pow_add]
        _ ≤ (blSpectralRadius p ^ 2) ^ n * 1 * (M - 1) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow1 (pow_nonneg (sq_nonneg _) n))
              (le_of_lt hM1p)
        _ = (blSpectralRadius p ^ 2) ^ n * (M - 1) := by ring
        _ < 4 * eps ^ 2 / (M - 1) * (M - 1) :=
            mul_lt_mul_of_pos_right hn hM1p
        _ = 4 * eps ^ 2 := div_mul_cancel₀ _ (ne_of_gt hM1p)
    have h2 : 4 * Dist.tv (FiniteKernel.run (blExchangeKernel p) (n + k) mu)
        (blStationaryDist p) ^ 2 < 4 * eps ^ 2 := by
      calc
        4 * Dist.tv (FiniteKernel.run (blExchangeKernel p) (n + k) mu)
            (blStationaryDist p) ^ 2
            ≤ blSpectralRadius p ^ (2 * (n + k))
              * ∑ x, (Dist.mass mu x - Dist.mass (blStationaryDist p) x) ^ 2
                / Dist.mass (blStationaryDist p) x :=
          bl_tv_sq_le p mu (n + k)
        _ ≤ blSpectralRadius p ^ (2 * (n + k)) * (M - 1) :=
            mul_le_mul_of_nonneg_left (hchi2 mu)
              (pow_nonneg (blSpectralRadius_nonneg p) (2 * (n + k)))
        _ < 4 * eps ^ 2 := hfinal
    have htv2 : Dist.tv (FiniteKernel.run (blExchangeKernel p) (n + k) mu)
        (blStationaryDist p) ^ 2 < eps ^ 2 := by
      linarith
    exact lt_of_le_of_lt (le_abs_self _)
      (abs_lt_of_sq_lt_sq htv2 (le_of_lt heps))

end UpperTV

end FiniteDeck
end Shufflemath