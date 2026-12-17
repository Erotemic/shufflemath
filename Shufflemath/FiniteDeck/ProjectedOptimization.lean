module

public import Shufflemath.FiniteDeck.ProjectionTVExclusion
public import Mathlib.Tactic

@[expose] public section

/-!
# Projected optimization as a lower-bound relaxation

This module turns the single-card position projection of
`Shufflemath.FiniteDeck.ProjectionTVExclusion` into a *lower-bound relaxation*
for the human-time minimum-time program. The principle is the data-processing
inequality: observing a deterministic function of a random deck state cannot
increase total variation. Here the observation is the single-card position
marginal "where did the card that started at position `x` end up?".

Because the position marginal of a deck law is no closer to uniform than the
deck law itself (`posMarginal_tv_le_tv`), every protocol that is full-deck
feasible (deck law within `eps` of uniform) is also position-marginal feasible.
Hence the full-deck feasible set is a **subset** of the projected feasible set
(`full_feasible_subset_projected`), and the minimum cost over the larger
(projected) feasible set is a **lower bound** on the minimum cost over the
smaller (full-deck) feasible set (`projected_min_time_le_full_min_time`). This
is the relaxation: computing the cheaper projected minimum-time gives a valid
lower bound on the full-deck minimum-time, without ever solving the full-deck
problem.

Two companion results make the relaxation usable as a search certificate:

- `cost_bounded_family_excluded`: if every protocol in a family `F` has a
  position marginal more than `eps` from uniform, then *no* protocol in `F` is
  full-deck feasible — the entire (cost-bounded) family is excluded at once.
  This is the "exclude a whole family" form, dual to the per-law box of
  `ProjectionTVExclusion`.
- `min_image_le_of_subset`: the minimum-cost monotonicity lemma under Finset
  inclusion that powers the relaxation.

**Rejection vs. pruning (carried).** These are certificates about *complete*
protocols (a fixed law per protocol). To prune a *partial* protocol during a
cost-bounded search one needs the infimum of the projected bound over legal
continuations within the remaining budget; that search-level relaxation is a
further increment. This module supplies the per-family / per-law relaxation.

**Limitation (carried).** Single-card marginals cannot characterize full-deck
mixing (a cyclic rotation has uniform marginals but TV `1 - 1/(N-1)!`), so the
projected minimum-time is a lower bound, not an equality, and the box is a
necessary condition, not a complete mixing certificate.

**Contents.**
- `posMarginal_tv_le_tv`: data processing for the position observation.
- `cost_bounded_family_excluded`: whole-family exclusion from marginal infeasibility.
- `full_feasible_subset_projected`: feasible-set containment.
- `min_image_le_of_subset`: minimum-cost monotonicity under inclusion.
- `projected_min_time_le_full_min_time`: the min-time lower-bound relaxation.
-/

open Finset
open scoped BigOperators

namespace Shufflemath.FiniteDeck

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Data processing for the single-card position observation: the position
marginal of a deck law is no closer to uniform than the deck law itself. -/
theorem posMarginal_tv_le_tv (mu : Dist (Equiv.Perm α)) (x : α) :
    Dist.tv (mu.map (fun σ => σ x)) (GSR.uniformDist α)
      ≤ Dist.tv mu (GSR.uniformDist (Equiv.Perm α)) := by
  have h := Dist.tv_map_contraction mu (GSR.uniformDist (Equiv.Perm α)) (fun σ => σ x)
  rw [uniformPerm_position_marginal x] at h
  exact h

/-- Cost-bounded family exclusion: if every protocol in a family `F` has a
position marginal more than `eps` from uniform, then every protocol in `F` is at
least `eps` from uniform — the whole family is infeasible. -/
theorem cost_bounded_family_excluded
    {P : Type*} (law : P → Dist (Equiv.Perm α))
    (F : Finset P) (eps : Rat) (x : α)
    (hinfeas : ∀ p ∈ F, eps < Dist.tv ((law p).map (fun σ => σ x)) (GSR.uniformDist α)) :
    ∀ p ∈ F, eps < Dist.tv (law p) (GSR.uniformDist (Equiv.Perm α)) := by
  intro p hp
  exact lt_of_lt_of_le (hinfeas p hp) (posMarginal_tv_le_tv (law p) x)

/-- The full-deck feasible set (protocols whose deck law is within `eps` of
uniform) is contained in the projected feasible set (protocols whose position
marginal is within `eps` of uniform), by data processing. -/
theorem full_feasible_subset_projected
    {P : Type*} [Fintype P] (law : P → Dist (Equiv.Perm α)) (eps : Rat) (x : α) :
    Finset.univ.filter (fun p => Dist.tv (law p) (GSR.uniformDist (Equiv.Perm α)) ≤ eps)
      ⊆ Finset.univ.filter
        (fun p => Dist.tv ((law p).map (fun σ => σ x)) (GSR.uniformDist α) ≤ eps) := by
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨Finset.mem_univ p, le_trans (posMarginal_tv_le_tv (law p) x) hp.2⟩

/-- Minimum-cost monotonicity under Finset inclusion: if `A ⊆ B` and `A` is
nonempty, then the minimum cost over `B.image cost` is at most the minimum cost
over `A.image cost`. -/
theorem min_image_le_of_subset {P : Type*} (cost : P → Rat) {A B : Finset P}
    (hAB : A ⊆ B) (hA : A.Nonempty) :
    (B.image cost).min' ((Finset.Nonempty.mono hAB hA).image cost)
      ≤ (A.image cost).min' (hA.image cost) := by
  have hmem : (A.image cost).min' (hA.image cost) ∈ A.image cost :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨b, hbA, hcb⟩
  have hmemB : cost b ∈ B.image cost := Finset.mem_image.mpr ⟨b, hAB hbA, rfl⟩
  calc (B.image cost).min' ((Finset.Nonempty.mono hAB hA).image cost)
      ≤ cost b := Finset.min'_le _ _ hmemB
    _ = (A.image cost).min' (hA.image cost) := hcb

/-- Min-time relaxation: the minimum cost over the projected-feasible protocols
is at most the minimum cost over the full-deck-feasible protocols. The hypothesis
is that the full-deck feasible set is nonempty (some protocol reaches full-deck
TV `≤ eps`); the projected feasible set then contains it, so its minimum cost is
a valid lower bound on the full-deck minimum cost. -/
theorem projected_min_time_le_full_min_time
    {P : Type*} [Fintype P]
    (cost : P → Rat) (law : P → Dist (Equiv.Perm α)) (eps : Rat) (x : α)
    (hSfull_ne : (Finset.univ.filter
      (fun p => Dist.tv (law p) (GSR.uniformDist (Equiv.Perm α)) ≤ eps)).Nonempty) :
    ((Finset.univ.filter
        (fun p => Dist.tv ((law p).map (fun σ => σ x)) (GSR.uniformDist α) ≤ eps)).image cost).min'
        ((Finset.Nonempty.mono (full_feasible_subset_projected law eps x) hSfull_ne).image cost)
      ≤ ((Finset.univ.filter
        (fun p => Dist.tv (law p) (GSR.uniformDist (Equiv.Perm α)) ≤ eps)).image cost).min'
        (hSfull_ne.image cost) :=
  min_image_le_of_subset cost (full_feasible_subset_projected law eps x) hSfull_ne

end Shufflemath.FiniteDeck