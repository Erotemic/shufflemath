module

public import Shufflemath.TotalVariation
public import Shufflemath.GSR
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace HumanTime

/-!
# Minorization contraction for defect-aware shuffle plans

This module formalizes the soundness lemma behind the executable robust
optimizer (`experiments/human_shuffle/robust.py`): a kernel whose every
row dominates `b • uniform` contracts any incoming law toward uniform,
and — when uniform is stationary for the kernel — the contraction is
geometric in the number of applications.

Both statements are over exact rational masses (`Dist`, `FiniteKernel`);
no floating point appears anywhere.
-/

open Shufflemath.Dist Shufflemath.FiniteKernel Shufflemath.GSR

variable {alpha beta : Type*} [Fintype alpha] [Fintype beta]
variable [Nonempty beta]
variable [DecidableEq alpha] [DecidableEq beta]

/-- **Minorization pins the kernel to uniform.**  A stochastic row that
pointwise dominates a probability row with the same total mass *is* that
row. -/
theorem eq_uniform_of_minorization (K : FiniteKernel alpha beta)
    (hK : ∀ z i, mass (uniformDist beta) i ≤ mass (K z) i) (z : alpha) :
    K z = uniformDist beta := by
  have hsumzero : ∑ i, (mass (K z) i - mass (uniformDist beta) i) = 0 := by
    rw [Finset.sum_sub_distrib, sum_mass, sum_mass]
    exact sub_self _
  have hnonneg : ∀ j, 0 ≤ mass (K z) j - mass (uniformDist beta) j :=
    fun j => by linarith [hK z j]
  rw [← Dist.tv_zero_iff_eq, Dist.tv_eq_zero]
  intro i
  have hle : mass (K z) i - mass (uniformDist beta) i
      ≤ ∑ j, (mass (K z) j - mass (uniformDist beta) j) :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  linarith [hnonneg i]

/-- The minorization propagates through kernel application: if every row
of `K` dominates `b • uniform`, then so does the pushed-forward mass
`μ K` (the input masses are nonnegative and sum to one). -/
theorem apply_mass_ge_minorization (K : FiniteKernel alpha beta)
    (mu : Dist alpha) (b : Rat)
    (hK : ∀ z i, b * mass (uniformDist beta) i ≤ mass (K z) i) (i : beta) :
    b * mass (uniformDist beta) i
        ≤ mass (FiniteKernel.apply mu K) i := by
  calc
    b * mass (uniformDist beta) i
        = ∑ j, mass mu j * (b * mass (uniformDist beta) i) := by
          rw [← Finset.sum_mul, sum_mass, one_mul]
    _ ≤ ∑ j, mass mu j * mass (K j) i :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hK j i) (mass_nonneg mu j)
    _ = mass (FiniteKernel.apply mu K) i := (apply_mass mu K i).symm

/-- **One-step minorization contraction.** If every row of `K` dominates
`b • uniform` with `0 ≤ b ≤ 1`, then for EVERY incoming law,
`TV(μ K, U) ≤ 1 - b`.

Proof: for `b = 1` the minorization forces `K z = U` pointwise
(`eq_uniform_of_minorization`), so `μ K = U` and the bound is `0`.  For
`b < 1`, the residual kernel `R z = (K z - b * U) / (1 - b)` is a genuine
stochastic kernel, and `mass (μ K) i = b * u i + (1 - b) * mass (μ R) i`,
so `mass (μ K) i - u i = (1 - b) * (mass (μ R) i - u i)`.  Then
`TV(μ K, U) = (1 - b) * TV(μ R, U) ≤ (1 - b) * 1`. -/
theorem tv_apply_le_of_minorization (K : FiniteKernel alpha beta)
    (mu : Dist alpha) (b : Rat) (_hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hK : ∀ z i, b * mass (uniformDist beta) i ≤ mass (K z) i) :
    tv (FiniteKernel.apply mu K) (uniformDist beta) ≤ 1 - b := by
  by_cases hb : b = 1
  · -- b = 1: K z = U pointwise, hence μ K = U and TV = 0 ≤ 1 - b = 0.
    have hK1 : ∀ z i, mass (uniformDist beta) i ≤ mass (K z) i := by
      intro z i
      have h := hK z i
      rw [hb] at h
      simpa using h
    have happly : FiniteKernel.apply mu K = uniformDist beta := by
      have hKconst : K = fun _ => uniformDist beta :=
        funext fun z => eq_uniform_of_minorization K hK1 z
      rw [hKconst]
      ext i
      show mass (FiniteKernel.apply mu (fun _ => uniformDist beta)) i
          = mass (uniformDist beta) i
      rw [apply_mass]
      rw [show (∑ j, mass mu j * mass ((fun _ => uniformDist beta) j) i)
          = ∑ j, mass mu j * mass (uniformDist beta) i from rfl]
      rw [← Finset.sum_mul, sum_mass, one_mul]
    rw [happly, Dist.tv_self]
    linarith
  · -- b < 1: residual kernel R z = (K z - b * U) / (1 - b).
    have hb1' : (1 - b : Rat) ≠ 0 := by
      intro h; apply hb; linarith
    set R : FiniteKernel alpha beta :=
      fun z => Dist.ofFun
        (fun i => (mass (K z) i - b * mass (uniformDist beta) i) / (1 - b))
        (fun i => div_nonneg (by linarith [hK z i]) (by linarith))
        (by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_mass,
              ← Finset.mul_sum, sum_mass, mul_one]
          exact div_self hb1') with hRdef
    have hR : ∀ z i, mass (R z) i
        = (mass (K z) i - b * mass (uniformDist beta) i) / (1 - b) := by
      intro z i
      simp [hRdef]
    have key : ∀ i, mass (FiniteKernel.apply mu K) i
        = b * mass (uniformDist beta) i
          + (1 - b) * mass (FiniteKernel.apply mu R) i := by
      intro i
      rw [apply_mass]
      have hresR : mass (FiniteKernel.apply mu R) i
          = ∑ j, mass mu j
            * ((mass (K j) i - b * mass (uniformDist beta) i) / (1 - b)) := by
        rw [apply_mass]
        apply Finset.sum_congr rfl
        intro j _
        rw [hR j i]
      have hfact : (1 - b)
            * ∑ j, mass mu j
              * ((mass (K j) i - b * mass (uniformDist beta) i) / (1 - b))
          = ∑ j, (mass mu j * mass (K j) i
              - mass mu j * (b * mass (uniformDist beta) i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        field_simp
      rw [hresR, hfact, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mass,
          one_mul]
      ring
    calc
      tv (FiniteKernel.apply mu K) (uniformDist beta)
          = (1 / 2 : Rat)
            * ∑ i, |(1 - b)
                * (mass (FiniteKernel.apply mu R) i
                    - mass (uniformDist beta) i)| := by
        simp only [tv, vectorTV]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [key i]
        congr 1
        ring
      _ = (1 - b)
          * ((1 / 2 : Rat)
            * ∑ i, |mass (FiniteKernel.apply mu R) i
                - mass (uniformDist beta) i|) := by
        have h1 : ∑ i, |(1 - b)
              * (mass (FiniteKernel.apply mu R) i
                  - mass (uniformDist beta) i)|
            = (1 - b)
              * ∑ i, |mass (FiniteKernel.apply mu R) i
                  - mass (uniformDist beta) i| := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [abs_mul, abs_of_nonneg (show (0 : Rat) ≤ 1 - b by linarith)]
        rw [h1]
        ring
      _ = (1 - b) * tv (FiniteKernel.apply mu R) (uniformDist beta) := by
        simp only [tv, vectorTV]
      _ ≤ (1 - b) * 1 := by
        apply mul_le_mul_of_nonneg_left (tv_le_one _ _)
        linarith
      _ = 1 - b := mul_one _

/-- **Geometric minorization contraction.** Under the same row
minorization on a homogeneous kernel, plus uniform stationarity `U K = U`,
every iterate contracts: `TV(μ K^n, U) ≤ (1 - b)^n` for every incoming
law `μ` and every `n`.

Proof: induct on `n`.  For `b = 1` the minorization forces `K z = U`
pointwise (`eq_uniform_of_minorization`), so every iterate is `U` and the
bound is `0`.  For `b < 1` define the residual kernel
`R z i = (K z i - b * u i) / (1 - b)`, a genuine stochastic kernel that
inherits uniform stationarity from `K`.  Then
`mass (ν K) i = b * u i + (1 - b) * mass (ν R) i`, so
`TV(ν K, U) = (1 - b) * TV(ν R, U) = (1 - b) * TV(ν R, U R)
≤ (1 - b) * TV(ν, U)` by data processing (`kernel_contraction`), and the
induction hypothesis finishes. -/
theorem tv_run_le_of_minorization [Nonempty alpha] (K : FiniteKernel alpha alpha)
    (mu : Dist alpha) (b : Rat) (_hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hstat : FiniteKernel.apply (uniformDist alpha) K = uniformDist alpha)
    (hK : ∀ z i, b * mass (uniformDist alpha) i ≤ mass (K z) i) (n : Nat) :
    tv (FiniteKernel.run K n mu) (uniformDist alpha) ≤ (1 - b) ^ n := by
  induction n with
  | zero =>
    have h0 : FiniteKernel.run K 0 mu = mu := rfl
    rw [h0, pow_zero]
    exact tv_le_one _ _
  | succ n ih =>
    rw [run_succ_add]
    by_cases hb : b = 1
    · -- b = 1: K z = U pointwise, hence every iterate is U and the bound is 0.
      have hK1 : ∀ z i, mass (uniformDist alpha) i ≤ mass (K z) i := by
        intro z i
        have h := hK z i
        rw [hb] at h
        simpa using h
      have happly :
          FiniteKernel.apply (FiniteKernel.run K n mu) K = uniformDist alpha := by
        have hKconst : K = fun _ => uniformDist alpha :=
          funext fun z => eq_uniform_of_minorization K hK1 z
        rw [hKconst]
        ext i
        show mass (FiniteKernel.apply
            (FiniteKernel.run (fun _ => uniformDist alpha) n mu)
            (fun _ => uniformDist alpha)) i
            = mass (uniformDist alpha) i
        rw [apply_mass]
        rw [show (∑ j, mass
              (FiniteKernel.run (fun _ => uniformDist alpha) n mu) j
              * mass ((fun _ => uniformDist alpha) j) i)
            = ∑ j, mass (FiniteKernel.run (fun _ => uniformDist alpha) n mu) j
              * mass (uniformDist alpha) i from rfl]
        rw [← Finset.sum_mul, sum_mass, one_mul]
      rw [happly, Dist.tv_self]
      have hpow : (1 - b : Rat) ^ (n + 1) = 0 := by
        rw [hb]; simp
      linarith [hpow]
    · -- b < 1: residual kernel R z = (K z - b * U) / (1 - b), itself a
      -- stochastic kernel stationary for U.  Data processing gives the
      -- geometric contraction.
      have hb1' : (1 - b : Rat) ≠ 0 := by
        intro h; apply hb; linarith
      set R : FiniteKernel alpha alpha :=
        fun z => Dist.ofFun
          (fun i => (mass (K z) i - b * mass (uniformDist alpha) i) / (1 - b))
          (fun i => div_nonneg (by linarith [hK z i]) (by linarith))
          (by
            rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_mass,
                ← Finset.mul_sum, sum_mass, mul_one]
            exact div_self hb1') with hRdef
      have hR : ∀ z i, mass (R z) i
          = (mass (K z) i - b * mass (uniformDist alpha) i) / (1 - b) := by
        intro z i
        simp [hRdef]
      have hstatR :
          FiniteKernel.apply (uniformDist alpha) R = uniformDist alpha := by
        ext i
        show mass (FiniteKernel.apply (uniformDist alpha) R) i
            = mass (uniformDist alpha) i
        rw [apply_mass]
        have hterm : ∀ j, mass (uniformDist alpha) j * mass (R j) i
            = (mass (uniformDist alpha) j * mass (K j) i
                - mass (uniformDist alpha) j * (b * mass (uniformDist alpha) i))
              / (1 - b) := by
          intro j
          rw [hR j i]
          field_simp
        rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_div,
            Finset.sum_sub_distrib, ← apply_mass, hstat, ← Finset.sum_mul,
            sum_mass, one_mul]
        field_simp
      calc
        tv (FiniteKernel.apply (FiniteKernel.run K n mu) K)
            (uniformDist alpha)
            = (1 / 2 : Rat)
              * ∑ i, |(1 - b)
                  * (mass (FiniteKernel.apply (FiniteKernel.run K n mu) R) i
                      - mass (uniformDist alpha) i)| := by
          simp only [tv, vectorTV]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          have key : mass
                (FiniteKernel.apply (FiniteKernel.run K n mu) K) i
              = b * mass (uniformDist alpha) i
                + (1 - b)
                  * mass (FiniteKernel.apply (FiniteKernel.run K n mu) R) i := by
            rw [apply_mass]
            have hresR : mass
                  (FiniteKernel.apply (FiniteKernel.run K n mu) R) i
                = ∑ j, mass (FiniteKernel.run K n mu) j
                  * ((mass (K j) i
                      - b * mass (uniformDist alpha) i) / (1 - b)) := by
              rw [apply_mass]
              apply Finset.sum_congr rfl
              intro j _
              rw [hR j i]
            have hfact : (1 - b)
                  * ∑ j, mass (FiniteKernel.run K n mu) j
                    * ((mass (K j) i
                        - b * mass (uniformDist alpha) i) / (1 - b))
                = ∑ j, (mass (FiniteKernel.run K n mu) j * mass (K j) i
                    - mass (FiniteKernel.run K n mu) j
                      * (b * mass (uniformDist alpha) i)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              field_simp
            rw [hresR, hfact, Finset.sum_sub_distrib, ← Finset.sum_mul,
                sum_mass, one_mul]
            ring
          rw [key]
          congr 1
          ring
        _ = (1 - b)
            * ((1 / 2 : Rat)
              * ∑ i, |mass (FiniteKernel.apply (FiniteKernel.run K n mu) R) i
                  - mass (uniformDist alpha) i|) := by
          have h1 : ∑ i, |(1 - b)
                * (mass (FiniteKernel.apply (FiniteKernel.run K n mu) R) i
                    - mass (uniformDist alpha) i)|
              = (1 - b)
                * ∑ i, |mass (FiniteKernel.apply (FiniteKernel.run K n mu) R) i
                    - mass (uniformDist alpha) i| := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [abs_mul, abs_of_nonneg (show (0 : Rat) ≤ 1 - b by linarith)]
          rw [h1]
          ring
        _ = (1 - b)
            * tv (FiniteKernel.apply (FiniteKernel.run K n mu) R)
              (uniformDist alpha) := by
          simp only [tv, vectorTV]
        _ = (1 - b)
            * tv (FiniteKernel.apply (FiniteKernel.run K n mu) R)
              (FiniteKernel.apply (uniformDist alpha) R) := by rw [hstatR]
        _ ≤ (1 - b) * tv (FiniteKernel.run K n mu) (uniformDist alpha) := by
          apply mul_le_mul_of_nonneg_left
          · exact kernel_contraction R
              (FiniteKernel.run K n mu) (uniformDist alpha)
          · linarith
        _ ≤ (1 - b) * (1 - b) ^ n := by
          apply mul_le_mul_of_nonneg_left ih
          linarith
        _ = (1 - b) ^ (n + 1) :=
          (pow_succ' (1 - b) n).symm

end HumanTime
end Shufflemath