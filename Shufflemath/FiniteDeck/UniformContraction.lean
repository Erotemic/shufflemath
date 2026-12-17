module

public import Mathlib.Tactic

public import Mathlib.Data.Fintype.Perm

public import Shufflemath.TotalVariation

public import Shufflemath.UniformAveraging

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

Iterating the one-step bound (via the general
`run_tv_le_pow_of_one_step_contraction` from `TotalVariation`) gives the D1
goal shape directly against the uniform law:

`tv (run (aShuffleKernel N a) t μ) U ≤ (1 - α)^t * tv μ U`,

in particular `≤ (1 - α)^t` from a single-deck start `δ_x`.  The same mass
identity also gives the **pair** bounds through the general
`tv_apply_pair_eq_of_mass_decomposition` / `tv_pair_run_le_pow_of_mass_decomposition`
(`TotalVariation`): for any two laws, `tv (apply μ Q) (apply ν Q) =
(1 - α) * tv (apply μ R) (apply ν R)` (the uniform part cancels in the
difference), hence `TV(ρ_x, ρ_y) <= (1 - α)^t` for any two decks `x`, `y` --
no adjacency hypothesis.  This is the uniform-component route of §D2 Route 2
with coupling constant `q = α`; the scaffold's refined pair-survival `q` can
only improve the exponent's base.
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
`tv (apply μ Q) U = (1 - α) * tv (apply μ R) U` (via the general pair
decomposition lemma, with the uniform law as the second input), and the
residual pushforward is no further from `U` than `μ` is, by
`Dist.kernel_contraction` against the stationary `apply U R = U`. -/
theorem tv_apply_aShuffleKernel_le {N a : Nat} (hn2 : 2 ≤ N) (ha : N ≤ a)
    (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (aShuffleKernel N a (by omega) ha))
        (GSR.uniformDist (Deck N))
      ≤ (1 - uniformComponentAlpha N a)
        * Dist.tv μ (GSR.uniformDist (Deck N)) := by
  have hα1 : (0 : Rat) ≤ 1 - uniformComponentAlpha N a :=
    sub_nonneg.mpr (uniformComponentAlpha_lt_one hn2 ha).le
  have h1 : Dist.tv (FiniteKernel.apply μ (aShuffleKernel N a (by omega) ha))
        (FiniteKernel.apply (GSR.uniformDist (Deck N))
          (aShuffleKernel N a (by omega) ha))
      = (1 - uniformComponentAlpha N a)
        * Dist.tv (FiniteKernel.apply μ (aShuffleResidualKernel N a hn2 ha))
          (FiniteKernel.apply (GSR.uniformDist (Deck N))
            (aShuffleResidualKernel N a hn2 ha)) :=
    tv_apply_pair_eq_of_mass_decomposition
      (aShuffleKernel N a (by omega) ha) (aShuffleResidualKernel N a hn2 ha)
      (fun σ => uniformComponentAlpha N a * (Nat.factorial N : Rat)⁻¹)
      (uniformComponentAlpha N a) hα1
      (fun ν σ => mass_aShuffleKernel_uniform_card_inv hn2 ha ν σ) _ _
  have h2 : Dist.tv (FiniteKernel.apply μ (aShuffleResidualKernel N a hn2 ha))
        (FiniteKernel.apply (GSR.uniformDist (Deck N))
          (aShuffleResidualKernel N a hn2 ha))
      ≤ Dist.tv μ (GSR.uniformDist (Deck N)) :=
    Dist.kernel_contraction (aShuffleResidualKernel N a hn2 ha) μ
      (GSR.uniformDist (Deck N))
  calc Dist.tv (FiniteKernel.apply μ (aShuffleKernel N a (by omega) ha))
        (GSR.uniformDist (Deck N))
      = Dist.tv (FiniteKernel.apply μ (aShuffleKernel N a (by omega) ha))
          (FiniteKernel.apply (GSR.uniformDist (Deck N))
            (aShuffleKernel N a (by omega) ha)) := by
        rw [aShuffleKernel_preserves_uniform]
    _ = (1 - uniformComponentAlpha N a)
        * Dist.tv (FiniteKernel.apply μ (aShuffleResidualKernel N a hn2 ha))
          (FiniteKernel.apply (GSR.uniformDist (Deck N))
            (aShuffleResidualKernel N a hn2 ha)) := h1
    _ ≤ (1 - uniformComponentAlpha N a) * Dist.tv μ (GSR.uniformDist (Deck N)) :=
        mul_le_mul_of_nonneg_left h2 hα1

/-- **The t-step contraction bound (D1 goal shape, uniform-component route).**
Running the fair a-shuffle from any law `μ` brings it `(1 - α)^t`-closer to
the uniform law, where `α = uniformComponentAlpha N a`.  Instantiation of the
general `run_tv_le_pow_of_one_step_contraction` at the one-step contraction
`tv_apply_aShuffleKernel_le`. -/
theorem aShuffleKernel_tv_run_le_smul {N a : Nat} (hn2 : 2 ≤ N) (ha : N ≤ a)
    (μ : Dist (Deck N)) (t : Nat) :
    Dist.tv (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t μ)
        (GSR.uniformDist (Deck N))
      ≤ (1 - uniformComponentAlpha N a) ^ t * Dist.tv μ (GSR.uniformDist (Deck N)) :=
  run_tv_le_pow_of_one_step_contraction
    (aShuffleKernel N a (by omega) ha) (GSR.uniformDist (Deck N))
    (1 - uniformComponentAlpha N a)
    (sub_nonneg.mpr (uniformComponentAlpha_lt_one hn2 ha).le)
    (fun ν => tv_apply_aShuffleKernel_le hn2 ha ν) t μ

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

/-- **One-step pair contraction for the fair a-shuffle.**  Two laws pushed
through the a-shuffle kernel are pulled `(1 - α)`-closer in total variation,
for **any** pair of input laws: the uniform component's mass cancels in the
difference of the two pushforwards, so the residual carries the whole gap
(`tv_apply_pair_eq_of_mass_decomposition`). -/
theorem aShuffleKernel_tv_pair_le {N a : Nat} (hn2 : 2 ≤ N) (ha : N ≤ a)
    (μ ν : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (aShuffleKernel N a (by omega) ha))
        (FiniteKernel.apply ν (aShuffleKernel N a (by omega) ha))
      ≤ (1 - uniformComponentAlpha N a) * Dist.tv μ ν := by
  have hα1 : (0 : Rat) ≤ 1 - uniformComponentAlpha N a :=
    sub_nonneg.mpr (uniformComponentAlpha_lt_one hn2 ha).le
  calc Dist.tv (FiniteKernel.apply μ (aShuffleKernel N a (by omega) ha))
        (FiniteKernel.apply ν (aShuffleKernel N a (by omega) ha))
      = (1 - uniformComponentAlpha N a)
        * Dist.tv (FiniteKernel.apply μ (aShuffleResidualKernel N a hn2 ha))
          (FiniteKernel.apply ν (aShuffleResidualKernel N a hn2 ha)) :=
        tv_apply_pair_eq_of_mass_decomposition
          (aShuffleKernel N a (by omega) ha) (aShuffleResidualKernel N a hn2 ha)
          (fun σ => uniformComponentAlpha N a * (Nat.factorial N : Rat)⁻¹)
          (uniformComponentAlpha N a) hα1
          (fun μ σ => mass_aShuffleKernel_uniform_card_inv hn2 ha μ σ) μ ν
    _ ≤ (1 - uniformComponentAlpha N a) * Dist.tv μ ν :=
        mul_le_mul_of_nonneg_left
          (Dist.kernel_contraction (aShuffleResidualKernel N a hn2 ha) μ ν) hα1

/-- **Pair decay over `t` a-shuffles, from single decks.**  The `t`-step
a-shuffle laws started at any two decks `x`, `y` satisfy
`TV(ρ_x, ρ_y) <= (1 - α)^t` -- no adjacency hypothesis is needed: the
uniform component pulls every pair together at rate `α` per step.  With the
averaging step (`UniformAveraging`) this recovers
`TV(ρ_x, U) <= (1 - α)^t`, and in the scaffold's D1 chain it supplies the
one-transposition coupling bound `s = (1 - α)^t`, giving
`TV(delta_d H_seq, U) <= min (1, (N-1) * s)`. -/
theorem aShuffleKernel_tv_pair_run_le_pow {N a : Nat} (hn2 : 2 ≤ N) (ha : N ≤ a)
    (x y : Deck N) (t : Nat) :
    Dist.tv (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t (Dist.pointMass x))
        (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t (Dist.pointMass y))
      ≤ (1 - uniformComponentAlpha N a) ^ t := by
  have hα1 : (0 : Rat) ≤ 1 - uniformComponentAlpha N a :=
    sub_nonneg.mpr (uniformComponentAlpha_lt_one hn2 ha).le
  have h1 := tv_pair_run_le_pow_of_mass_decomposition
    (aShuffleKernel N a (by omega) ha) (aShuffleResidualKernel N a hn2 ha)
    (fun σ => uniformComponentAlpha N a * (Nat.factorial N : Rat)⁻¹)
    (uniformComponentAlpha N a) hα1
    (fun μ σ => mass_aShuffleKernel_uniform_card_inv hn2 ha μ σ)
    t (Dist.pointMass x) (Dist.pointMass y)
  calc Dist.tv (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t
        (Dist.pointMass x))
        (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t (Dist.pointMass y))
      ≤ (1 - uniformComponentAlpha N a) ^ t
        * Dist.tv (Dist.pointMass x) (Dist.pointMass y) := h1
    _ ≤ (1 - uniformComponentAlpha N a) ^ t * 1 :=
          mul_le_mul_of_nonneg_left (Dist.tv_le_one _ _) (pow_nonneg hα1 t)
    _ = (1 - uniformComponentAlpha N a) ^ t := mul_one _

/-- **Chain-free full-deck assembly for the fair a-shuffle.**  Any verified
all-pairs bound `s` on the `t`-step laws assembles directly against the
uniform law, with no `(N-1)` transposition-chain factor: the pairwise bounds
average again to `s`.  Instantiation of `tv_run_pointMass_le_of_pair_le`
(`UniformAveraging`) at the a-shuffle kernel with the stationary uniform
reference.  For the a-shuffle itself the all-pairs bound is
`(1 - α)^t` (`aShuffleKernel_tv_pair_run_le_pow`), recovering
`aShuffleKernel_tv_run_pointMass_le_pow`; the value of this form is for
substituting an externally verified pair-survival bound `s`. -/
theorem aShuffleKernel_tv_run_pointMass_le_of_pair {N a : Nat} (hn2 : 2 ≤ N)
    (ha : N ≤ a) (x : Deck N) (t : Nat) (s : Rat)
    (hpair : ∀ y : Deck N,
      Dist.tv (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t
          (Dist.pointMass x))
        (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t
          (Dist.pointMass y)) ≤ s) :
    Dist.tv (FiniteKernel.run (aShuffleKernel N a (by omega) ha) t
        (Dist.pointMass x)) (GSR.uniformDist (Deck N)) ≤ s :=
  tv_run_pointMass_le_of_pair_le (aShuffleKernel N a (by omega) ha)
    (GSR.uniformDist (Deck N)) x t s aShuffleKernel_preserves_uniform hpair

end FiniteDeck
end Shufflemath