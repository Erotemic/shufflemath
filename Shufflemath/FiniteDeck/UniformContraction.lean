module

public import Mathlib.Tactic

public import Mathlib.Data.Fintype.Perm

public import Shufflemath.TotalVariation

public import Shufflemath.FiniteDeck.UniformComponent

/-!
# Per-step contraction through the uniform component (§D2 Route 2)

The fair a-shuffle kernel `Q = aShuffleKernel N a` splits (exactly, at the
mass level, for **any** input law `μ`) as

`mass (apply μ Q) σ = α * (N!)⁻¹ + (1 - α) * mass (apply μ R) σ`,

with `α = uniformComponentAlpha N a = (a)_N / a^N`, `R = aShuffleResidualKernel`,
and `(N!)⁻¹` the uniform row mass: the rows of the uniform action
`residualComponent N` are uniform (post-composition `p ↦ p.trans d` is a
bijection, so `mass_map_trans_single_gen` + `uniformDist_weights` give mass
`(card (Deck N))⁻¹ = (N!)⁻¹` at every point).  Hence, exactly,

`tv (apply μ Q) U = (1 - α) * tv (apply μ R) U`,

and since `U` is stationary for `R` (`aShuffleResidualKernel_preserves_uniform`)
and pushing through a kernel is TV-contractive (`Dist.kernel_contraction`),

`tv (apply μ Q) U ≤ (1 - α) * tv μ U`.

Iterating over the `run` recursion gives the D1 goal shape directly against
the uniform law:

`tv (run (aShuffleKernel N a) t μ) U ≤ (1 - α)^t * tv μ U`,

in particular `≤ (1 - α)^t` from a single-deck start `δ_x`.  This is the
uniform-component route of §D2 Route 2 with coupling constant `q = α`; the
scaffold's refined pair-survival `q` can only improve the exponent's base.
-/

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-- The deck type has `N!` elements. -/
theorem card_deck (N : Nat) : Fintype.card (Deck N) = Nat.factorial N := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- **The exact one-step mass identity through the uniform component.**
For any input law `μ`, the a-shuffle pushforward's mass at `σ` is the uniform
component's mass `α * (N!)⁻¹` plus the residual's share
`(1 - α) * mass (apply μ R) σ`. -/
theorem mass_aShuffleKernel_uniform_card_inv {N a : Nat} (hn2 : 2 ≤ N) (ha : N ≤ a)
    (μ : Dist (Deck N)) (σ : Deck N) :
    Dist.mass (FiniteKernel.apply μ (aShuffleKernel N a (by omega) ha)) σ
      = uniformComponentAlpha N a * (Nat.factorial N : Rat)⁻¹
        + (1 - uniformComponentAlpha N a)
          * Dist.mass (FiniteKernel.apply μ (aShuffleResidualKernel N a hn2 ha)) σ := by
  rw [FiniteKernel.apply_mass]
  have hrow (d : Deck N) :
      Dist.mass (aShuffleKernel N a (by omega) ha d) σ =
        uniformComponentAlpha N a * (Nat.factorial N : Rat)⁻¹
          + (1 - uniformComponentAlpha N a)
            * Dist.mass (aShuffleResidualKernel N a hn2 ha d) σ := by
    rw [aShuffleUniform_decomposition hn2 ha d σ, residualComponent_row_mass d σ]
  rw [Finset.sum_congr rfl (fun d _ => by rw [hrow d])]
  rw [FiniteKernel.apply_mass]
  have e1 (d : Deck N) :
      Dist.mass μ d *
        (uniformComponentAlpha N a * (Nat.factorial N : Rat)⁻¹
          + (1 - uniformComponentAlpha N a)
            * Dist.mass (aShuffleResidualKernel N a hn2 ha d) σ)
      = uniformComponentAlpha N a * (Nat.factorial N : Rat)⁻¹ * Dist.mass μ d
        + (1 - uniformComponentAlpha N a)
          * (Dist.mass μ d * Dist.mass (aShuffleResidualKernel N a hn2 ha d) σ) := by
    ring
  rw [Finset.sum_congr rfl (fun d _ => e1 d), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Dist.sum_mass, mul_one]

/-- **One-step contraction against the uniform law.**  Pushing any law through
the a-shuffle brings it `(1 - α)`-closer to uniform: exactly,
`tv (apply μ Q) U = (1 - α) * tv (apply μ R) U`, and the residual pushforward
is no further from `U` than `μ` is, by `Dist.kernel_contraction` against the
stationary `apply U R = U`. -/
theorem tv_apply_aShuffleKernel_le {N a : Nat} (hn2 : 2 ≤ N) (ha : N ≤ a)
    (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (aShuffleKernel N a (by omega) ha))
        (GSR.uniformDist (Deck N))
      ≤ (1 - uniformComponentAlpha N a)
        * Dist.tv μ (GSR.uniformDist (Deck N)) := by
  have hα1 : (0 : Rat) ≤ 1 - uniformComponentAlpha N a :=
    sub_nonneg.mpr (uniformComponentAlpha_lt_one hn2 ha).le
  have hU (σ : Deck N) :
      Dist.mass (GSR.uniformDist (Deck N)) σ = (Nat.factorial N : Rat)⁻¹ := by
    rw [GSR.mass_uniformDist, card_deck]
  have hdiff (σ : Deck N) :
      Dist.mass (FiniteKernel.apply μ (aShuffleKernel N a (by omega) ha)) σ
        - Dist.mass (GSR.uniformDist (Deck N)) σ
      = (1 - uniformComponentAlpha N a)
        * (Dist.mass (FiniteKernel.apply μ (aShuffleResidualKernel N a hn2 ha)) σ
          - Dist.mass (GSR.uniformDist (Deck N)) σ) := by
    rw [mass_aShuffleKernel_uniform_card_inv hn2 ha μ σ, hU σ]
    ring
  have htv : Dist.tv (FiniteKernel.apply μ (aShuffleKernel N a (by omega) ha))
        (GSR.uniformDist (Deck N))
      = (1 - uniformComponentAlpha N a)
        * Dist.tv (FiniteKernel.apply μ (aShuffleResidualKernel N a hn2 ha))
          (GSR.uniformDist (Deck N)) := by
    simp only [Dist.tv, vectorTV]
    rw [Finset.sum_congr rfl (fun σ _ => by
      rw [hdiff σ, abs_mul, abs_of_nonneg hα1])]
    have hpull : ∑ σ : Deck N, (1 - uniformComponentAlpha N a)
        * |Dist.mass (FiniteKernel.apply μ (aShuffleResidualKernel N a hn2 ha)) σ
          - Dist.mass (GSR.uniformDist (Deck N)) σ|
        = (1 - uniformComponentAlpha N a)
          * ∑ σ : Deck N, |Dist.mass (FiniteKernel.apply μ (aShuffleResidualKernel N a hn2 ha)) σ
            - Dist.mass (GSR.uniformDist (Deck N)) σ| := by
      rw [Finset.mul_sum]
    rw [hpull]
    ring
  calc Dist.tv (FiniteKernel.apply μ (aShuffleKernel N a (by omega) ha))
        (GSR.uniformDist (Deck N))
      = (1 - uniformComponentAlpha N a)
        * Dist.tv (FiniteKernel.apply μ (aShuffleResidualKernel N a hn2 ha))
          (GSR.uniformDist (Deck N)) := htv
    _ ≤ (1 - uniformComponentAlpha N a) * Dist.tv μ (GSR.uniformDist (Deck N)) := by
        refine mul_le_mul_of_nonneg_left ?_ hα1
        have h := Dist.kernel_contraction (aShuffleResidualKernel N a hn2 ha) μ
          (GSR.uniformDist (Deck N))
        rwa [aShuffleResidualKernel_preserves_uniform] at h

/-- **The t-step contraction bound (D1 goal shape, uniform-component route).**
Running the fair a-shuffle from any law `μ` brings it `(1 - α)^t`-closer to
the uniform law, where `α = uniformComponentAlpha N a`. -/
theorem aShuffleKernel_tv_run_le_smul {N a : Nat} (hn2 : 2 ≤ N) (ha : N ≤ a)
    (μ : Dist (Deck N)) (t : Nat) :
    Dist.tv (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t μ)
        (GSR.uniformDist (Deck N))
      ≤ (1 - uniformComponentAlpha N a) ^ t * Dist.tv μ (GSR.uniformDist (Deck N)) := by
  have hα1 : (0 : Rat) ≤ 1 - uniformComponentAlpha N a :=
    sub_nonneg.mpr (uniformComponentAlpha_lt_one hn2 ha).le
  induction t with
  | zero =>
    rw [pow_zero, one_mul, FiniteKernel.run_compPow, FiniteKernel.compPow_zero,
      FiniteKernel.apply_id_left]
  | succ t ih =>
    rw [FiniteKernel.run_succ]
    calc Dist.tv (FiniteKernel.apply
          (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t μ)
          (aShuffleKernel N a (by omega) ha)) (GSR.uniformDist (Deck N))
        ≤ (1 - uniformComponentAlpha N a)
          * Dist.tv (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t μ)
            (GSR.uniformDist (Deck N)) :=
          tv_apply_aShuffleKernel_le hn2 ha _
      _ ≤ (1 - uniformComponentAlpha N a)
          * ((1 - uniformComponentAlpha N a) ^ t
            * Dist.tv μ (GSR.uniformDist (Deck N))) :=
          mul_le_mul_of_nonneg_left ih hα1
      _ = (1 - uniformComponentAlpha N a) ^ Nat.succ t
          * Dist.tv μ (GSR.uniformDist (Deck N)) := by
          rw [Nat.succ_eq_add_one, pow_succ]
          ring

/-- **From a single deck.**  The `t`-step a-shuffle law started at any deck
`x` is at most `(1 - α)^t` from uniform. -/
theorem aShuffleKernel_tv_run_pointMass_le_pow {N a : Nat} (hn2 : 2 ≤ N) (ha : N ≤ a)
    (x : Deck N) (t : Nat) :
    Dist.tv (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t (Dist.pointMass x))
        (GSR.uniformDist (Deck N))
      ≤ (1 - uniformComponentAlpha N a) ^ t := by
  have hα1 : (0 : Rat) ≤ 1 - uniformComponentAlpha N a :=
    sub_nonneg.mpr (uniformComponentAlpha_lt_one hn2 ha).le
  have h1 := aShuffleKernel_tv_run_le_smul hn2 ha (Dist.pointMass x) t
  have h2 : Dist.tv (Dist.pointMass x) (GSR.uniformDist (Deck N)) ≤ 1 :=
    Dist.tv_le_one _ _
  calc Dist.tv (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t
        (Dist.pointMass x)) (GSR.uniformDist (Deck N))
      ≤ (1 - uniformComponentAlpha N a) ^ t
        * Dist.tv (Dist.pointMass x) (GSR.uniformDist (Deck N)) := h1
    _ ≤ (1 - uniformComponentAlpha N a) ^ t * 1 :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hα1 t)
    _ = (1 - uniformComponentAlpha N a) ^ t := mul_one _

end FiniteDeck
end Shufflemath