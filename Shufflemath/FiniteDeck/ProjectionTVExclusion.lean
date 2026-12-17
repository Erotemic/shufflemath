module

public import Shufflemath.FiniteDeck.PositionKernel
public import Shufflemath.GSR
public import Shufflemath.TotalVariation
public import Mathlib.Tactic

@[expose] public section

/-!
# Projected total-variation exclusion for deck shuffles

This module turns the single-card position kernel of
`Shufflemath.FiniteDeck.PositionKernel` into a *certified exclusion* tool for the
human-time lower-bound program. The idea is the data-processing inequality for
total variation: observing a deterministic function of a random deck state can
only decrease the total-variation distance to the corresponding uniform law.
Here the observation is "where did the card that started at position `x` end
up?", i.e. the single-card position marginal.

**The crux — uniform position marginal, factorial-free.** The position marginal
of the uniform law on `Equiv.Perm α` is the uniform law on `α`:

`(uniformDist (Perm α)).map (fun σ => σ x) = uniformDist α`.

This is proved without enumerating the `N!` permutations. The fiber masses of
the pushforward are all equal: for any two positions `y, z` the bijection
`ρ ↦ Equiv.swap y z * ρ` of `Perm α` (an involution, so its own inverse) carries
the fiber `{σ | σ x = y}` bijectively onto `{σ | σ x = z}`. A constant mass that
sums to `1` over `N` positions must be `N⁻¹` everywhere. This reuses the
fiber-counting / Bernoulli–Laplace symmetry already present in the library and
scales to arbitrary deck sizes with no state-space enumeration.

**Boxed exclusion bound.** Combining the data-processing inequality
(`Dist.tv_map_contraction`) with the crux gives, for every law `μ` on
`Perm α` and every start position `x`,

`Dist.tv μ (uniformDist (Perm α))
   ≥ (1/2) * ∑ y, |posMatrix μ x y - (card α)⁻¹|`.

The right-hand side is a single-card, `N`-entry quantity (one row of the
position kernel), so this is a cheap *necessary* condition for the deck law to
be close to uniform: if any row of `posMatrix μ` deviates from uniform by more
than `2ε` in `ℓ¹`, the deck law is at least `ε` away from uniform.

**Riffle-family specialization.** For the exact `t`-pass riffle law
`PermutationLaw.gsrPermutationLaw s (2^t)` the position kernel is the `t`-th
power `M ^ t` of the single-riffle closed-form kernel `M = posMatrix
(singleRiffleLaw s)` (`posMatrix_gsrPermutationLaw_pow`). Substituting into the
box gives a certified lower bound on the total-variation distance of the
`t`-pass riffle from uniform that depends only on `M ^ t`, an `s × s` matrix —
not on the `s!` permutations. This is the projected evaluator used to reject
candidate riffle counts whose certified marginal bound already exceeds the
target `ε`.

**Rejection vs. pruning.** The box above excludes a *complete* protocol: the law
`μ` is fixed, so `posMatrix μ` is fixed and the bound is a genuine lower bound on
its distance to uniform. To prune a *partial* protocol during a cost-bounded
search, one needs the infimum of the projected bound over all legal continuations
within the remaining budget, not the bound at a single completed law; that
refinement is the next increment (projected optimization as a lower-bound
relaxation). This module supplies the per-law box; the search-level relaxation
builds on it.

**Limitation (carried from the base layer).** Single-card marginals cannot
characterize full-deck mixing: a cyclic rotation has uniform position marginals
but total-variation distance `1 - 1/(N-1)!` from uniform. The box is therefore a
necessary condition and a candidate-exclusion / lower-bound-relaxation device,
not a complete mixing certificate.

**Contents.**
- `mass_uniformDist`: the uniform-law mass is `(card β)⁻¹` (definitional).
- `uniformPerm_position_marginal`: the uniform position-marginal crux.
- `posMatrix_tv_ge`: the boxed exclusion bound for an arbitrary law.
- `posMatrix_gsr_tv_ge`: the riffle-family specialization via `M ^ t`.
-/

open Finset
open scoped BigOperators

namespace Shufflemath.FiniteDeck

variable {α : Type*}

theorem mass_uniformDist (β : Type*) [Fintype β] [Nonempty β] (b : β) :
    Dist.mass (GSR.uniformDist β) b = (Fintype.card β : Rat)⁻¹ := rfl

theorem uniformPerm_position_marginal [Fintype α] [DecidableEq α] [Nonempty α]
    (x : α) :
    (GSR.uniformDist (Equiv.Perm α)).map (fun σ => σ x) = GSR.uniformDist α := by
  ext y
  -- helper: the fiber masses of the pushforward are all equal
  have hconst : ∀ y z : α,
      Dist.mass ((GSR.uniformDist (Equiv.Perm α)).map (fun σ => σ x)) y
        = Dist.mass ((GSR.uniformDist (Equiv.Perm α)).map (fun σ => σ x)) z := by
    intro y z
    simp only [Dist.map_mass_eq_univ_fiber, mass_uniformDist]
    -- reindex by the bijection ρ ↦ swap y z * ρ
    have href : (∑ σ : Equiv.Perm α,
        if σ x = y then (Fintype.card (Equiv.Perm α) : Rat)⁻¹ else 0)
        = ∑ σ : Equiv.Perm α, if σ x = z then (Fintype.card (Equiv.Perm α) : Rat)⁻¹ else 0 := by
      let E : Equiv.Perm α ≃ Equiv.Perm α :=
        { toFun := fun ρ => Equiv.swap y z * ρ
          invFun := fun ρ => Equiv.swap y z * ρ
          left_inv := fun ρ => by
            show Equiv.swap y z * (Equiv.swap y z * ρ) = ρ
            rw [← mul_assoc]
            have hss : Equiv.swap y z * Equiv.swap y z = (1 : Equiv.Perm α) :=
              Equiv.swap_swap y z
            rw [hss, one_mul]
          right_inv := fun ρ => by
            show Equiv.swap y z * (Equiv.swap y z * ρ) = ρ
            rw [← mul_assoc]
            have hss : Equiv.swap y z * Equiv.swap y z = (1 : Equiv.Perm α) :=
              Equiv.swap_swap y z
            rw [hss, one_mul] }
      let G : Equiv.Perm α → Rat :=
        fun σ => if σ x = y then (Fintype.card (Equiv.Perm α) : Rat)⁻¹ else 0
      calc (∑ σ : Equiv.Perm α,
            if σ x = y then (Fintype.card (Equiv.Perm α) : Rat)⁻¹ else 0)
          = ∑ ρ : Equiv.Perm α,
            if (Equiv.swap y z * ρ) x = y
              then (Fintype.card (Equiv.Perm α) : Rat)⁻¹ else 0 :=
            (Equiv.sum_comp (e := E) (g := G)).symm
          _ = ∑ ρ : Equiv.Perm α,
              if Equiv.swap y z (ρ x) = y
                then (Fintype.card (Equiv.Perm α) : Rat)⁻¹ else 0 := rfl
          _ = ∑ ρ : Equiv.Perm α,
              if ρ x = z then (Fintype.card (Equiv.Perm α) : Rat)⁻¹ else 0 := by
            refine Finset.sum_congr rfl (fun ρ _ => ?_)
            by_cases h1 : Equiv.swap y z (ρ x) = y
            · have h2 : ρ x = z :=
                (Equiv.swap y z).injective
                  (h1.trans (Equiv.swap_apply_right y z).symm)
              simp [h2]
            · have h2 : ¬(ρ x = z) := by
                intro hz
                exact h1 (by rw [hz]; exact Equiv.swap_apply_right y z)
              simp [h1, h2]
          _ = ∑ σ : Equiv.Perm α,
              if σ x = z then (Fintype.card (Equiv.Perm α) : Rat)⁻¹ else 0 := rfl
    exact href
  -- constant mass + sums to 1 → each mass = 1/N
  have hN : (Fintype.card α : Rat) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ y : α,
      Dist.mass ((GSR.uniformDist (Equiv.Perm α)).map (fun σ => σ x)) y = 1 :=
    Dist.sum_mass _
  have hcard : (Fintype.card α : Rat)
      * Dist.mass ((GSR.uniformDist (Equiv.Perm α)).map (fun σ => σ x))
          (Classical.arbitrary α) = 1 := by
    have h1 : (∑ y : α,
        Dist.mass ((GSR.uniformDist (Equiv.Perm α)).map (fun σ => σ x)) y)
        = ∑ y : α, Dist.mass ((GSR.uniformDist (Equiv.Perm α)).map (fun σ => σ x))
            (Classical.arbitrary α) := by
      refine Finset.sum_congr rfl (fun y _ => hconst y (Classical.arbitrary α))
    rw [h1] at hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    exact hsum
  have hinv : Dist.mass ((GSR.uniformDist (Equiv.Perm α)).map (fun σ => σ x))
      (Classical.arbitrary α) = (Fintype.card α : Rat)⁻¹ := by
    have h2 : (Fintype.card α : Rat)⁻¹ * ((Fintype.card α : Rat)
        * Dist.mass ((GSR.uniformDist (Equiv.Perm α)).map (fun σ => σ x))
          (Classical.arbitrary α))
        = (Fintype.card α : Rat)⁻¹ * 1 := by rw [hcard]
    rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul, mul_one] at h2
    exact h2
  -- the goal mass at y equals the arbitrary-point mass, which equals 1/N
  calc Dist.mass ((GSR.uniformDist (Equiv.Perm α)).map (fun σ => σ x)) y
      = Dist.mass ((GSR.uniformDist (Equiv.Perm α)).map (fun σ => σ x))
          (Classical.arbitrary α) := hconst y (Classical.arbitrary α)
    _ = (Fintype.card α : Rat)⁻¹ := hinv
    _ = Dist.mass (GSR.uniformDist α) y := (mass_uniformDist α y).symm

theorem posMatrix_tv_ge [Fintype α] [DecidableEq α] [Nonempty α]
    (mu : Dist (Equiv.Perm α)) (x : α) :
    Dist.tv mu (GSR.uniformDist (Equiv.Perm α))
      ≥ (1 / 2 : Rat) * ∑ y : α, |posMatrix mu x y - (Fintype.card α : Rat)⁻¹| := by
  have h1 := Dist.tv_map_contraction mu (GSR.uniformDist (Equiv.Perm α)) (fun σ => σ x)
  rw [uniformPerm_position_marginal x] at h1
  have h2 : Dist.tv (mu.map (fun σ => σ x)) (GSR.uniformDist α)
      = (1 / 2 : Rat) * ∑ y : α, |posMatrix mu x y - (Fintype.card α : Rat)⁻¹| := by
    rfl
  rw [h2] at h1
  exact h1

theorem posMatrix_gsr_tv_ge (s t : Nat) (hn : 0 < s) (x : Fin s) :
    Dist.tv (PermutationLaw.gsrPermutationLaw s (2 ^ t) (by positivity) hn)
        (GSR.uniformDist (Equiv.Perm (Fin s)))
      ≥ (1 / 2 : Rat) * ∑ y : Fin s,
          |(posMatrix (singleRiffleLaw s) ^ t) x y - (s : Rat)⁻¹| := by
  have hne : Nonempty (Fin s) := ⟨⟨0, hn⟩⟩
  have hbox := @posMatrix_tv_ge (Fin s) _ _ hne
    (PermutationLaw.gsrPermutationLaw s (2 ^ t) (by positivity) hn) x
  have hpow : posMatrix (PermutationLaw.gsrPermutationLaw s (2 ^ t) (by positivity) hn)
      = posMatrix (singleRiffleLaw s) ^ t := posMatrix_gsrPermutationLaw_pow s t hn
  rw [hpow] at hbox
  rwa [Fintype.card_fin] at hbox

end Shufflemath.FiniteDeck