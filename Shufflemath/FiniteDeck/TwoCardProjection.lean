module

public import Shufflemath.FiniteDeck.TwoPositionLaw
public import Shufflemath.GSR
public import Shufflemath.TotalVariation
public import Mathlib.Tactic

@[expose] public section

/-!
# Two-card position projection and its TV exclusion box

This module lifts the single-card position projection of
`Shufflemath.FiniteDeck.ProjectionTVExclusion` to the **two-card** level: the
joint law of the cards at two distinct positions. It is the next layer of the
projection hierarchy — a strictly stronger necessary condition for deck
uniformity, because the two-card marginal sees correlations the single-card
marginal is blind to, while still having only `N²`-ish state (ordered pairs of
cards), never `N!`.

**The two-card position mass.** For a deck law `μ` and distinct positions `p, q`,

`twoPosMass μ p q (c, c') = Dist.mass (μ.map (fun σ => (σ p, σ q))) (c, c')`

is the probability that the card at position `p` ends at card `c` and the card at
position `q` ends at card `c'`.

**The uniform two-card target.** Under the uniform deck law the joint two-position
marginal is uniform over *ordered distinct pairs* (mass `1/(N(N-1))`), and the
diagonal pairs `(c, c)` carry zero mass — an injective deck never repeats a card
(`TwoPositionLaw.twoPositions_uniform_law` and `diag_fiber_empty`). This is
packaged as `offDiagPairMass`, the target the two-card box compares against.

**The two-card TV exclusion box.** By the same data-processing route as the
single-card box (`Dist.tv_map_contraction` applied to the two-position
observation), for every deck law `μ` and distinct positions `p ≠ q`,

`TV(μ, uniform) ≥ (1/2) * ∑_{(c,c')} |twoPosMass μ p q (c,c') - offDiagPairMass N (c,c')|`.

This is a stronger necessary condition than the single-card box
`ProjectionTVExclusion.posMatrix_tv_ge`: if the two-card joint marginal deviates
from the off-diagonal uniform by more than `2ε` in `ℓ¹`, the deck law is at
least `ε` from uniform. It scales to arbitrary deck sizes with `N²`-ish state and
no permutation enumeration, reusing the fiber-counting machinery already in
`TwoPositionLaw`.

**Limitation (carried).** Two-card marginals still cannot characterize full-deck
mixing (they see only pairs of positions), so this remains a necessary condition
and a candidate-exclusion / lower-bound device, not a complete mixing certificate.
The single-card cyclic-rotation limitation applies a fortiori.

**Contents.**
- `twoPosMass`: the two-card position mass (joint position marginal).
- `offDiagPairMass`: the uniform ordered-distinct-pairs target.
- `uniformDeck_twoPos_mass`: the uniform deck's two-card marginal is
  `offDiagPairMass` (off-diagonal uniform, zero diagonal).
- `twoPosMass_tv_ge`: the two-card TV exclusion box.
-/

open Finset
open scoped BigOperators

namespace Shufflemath.FiniteDeck

variable {N : Nat}

/-- The two-card position mass: for a deck law `μ` and two distinct positions
`p, q`, the mass that the ordered pair of cards at positions `p, q` is `(c, c')`.
This is the joint two-card position marginal, the next layer of the projection
hierarchy above the single-card `posMatrix`. -/
noncomputable def twoPosMass (μ : Dist (Equiv.Perm (Fin N))) (p q : Fin N) :
    Fin N × Fin N → Rat :=
  fun x => Dist.mass (μ.map (fun σ => (σ p, σ q))) x

/-- The uniform two-card target: uniform over ordered DISTINCT pairs (mass
`1/(N(N-1))`), zero on the diagonal (an injective deck never repeats a card). -/
def offDiagPairMass (M : Nat) : Fin M × Fin M → Rat :=
  fun x => if x.1 ≠ x.2 then 1 / ((M : Rat) * ((M : Rat) - 1)) else 0

theorem twoPosMass_def (μ : Dist (Equiv.Perm (Fin N))) (p q : Fin N) (x : Fin N × Fin N) :
    twoPosMass μ p q x = Dist.mass (μ.map (fun σ => (σ p, σ q))) x := rfl

/-- The uniform deck's two-card position marginal is the off-diagonal uniform:
mass `1/(N(N-1))` on ordered distinct pairs, zero on the diagonal. -/
theorem uniformDeck_twoPos_mass (hN : 0 < N) [Nonempty (Equiv.Perm (Fin N))]
    (p q : Fin N) (hpq : p ≠ q) (x : Fin N × Fin N) :
    Dist.mass ((GSR.uniformDist (Equiv.Perm (Fin N))).map (fun σ => (σ p, σ q))) x
      = offDiagPairMass N x := by
  by_cases hx : x.1 = x.2
  · -- diagonal: x.1 = x.2, so offDiagPairMass N x = 0 and the fiber mass = 0
    have hoff : offDiagPairMass N x = 0 := by
      simp only [offDiagPairMass]
      split <;> simp_all
    rw [hoff]
    have hzero : ∀ d : Equiv.Perm (Fin N), (d p, d q) ≠ x := by
      intro d hd
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hd
      have heq : d p = d q := h1.trans (hx.trans h2.symm)
      exact hpq (Equiv.injective d heq)
    simp only [Dist.map_mass_eq_univ_fiber]
    refine Finset.sum_eq_zero (fun d _ => ?_)
    simp [hzero d]
  · -- off-diagonal: the uniform two-card law; x is defeq to (x.1, x.2)
    simpa [offDiagPairMass, hx] using twoPositions_uniform_law N hN p q hpq x.1 x.2 hx

/-- The two-card TV exclusion box: a stronger necessary condition than the
single-card box, using the joint two-card position marginal against the
off-diagonal uniform target. -/
theorem twoPosMass_tv_ge (μ : Dist (Equiv.Perm (Fin N))) (p q : Fin N) (hpq : p ≠ q)
    (hN : 0 < N) [Nonempty (Equiv.Perm (Fin N))] :
    Dist.tv μ (GSR.uniformDist (Equiv.Perm (Fin N)))
      ≥ (1 / 2 : Rat) * ∑ x : Fin N × Fin N,
          |twoPosMass μ p q x - offDiagPairMass N x| := by
  have h1 := Dist.tv_map_contraction μ (GSR.uniformDist (Equiv.Perm (Fin N)))
    (fun σ => (σ p, σ q))
  -- h1 : TV(μ.map f, uniformDeck.map f) ≤ TV(μ, uniformDeck)
  have h2 : Dist.tv ((μ.map (fun σ => (σ p, σ q))))
      ((GSR.uniformDist (Equiv.Perm (Fin N))).map (fun σ => (σ p, σ q)))
      = (1 / 2 : Rat) * ∑ x : Fin N × Fin N,
          |Dist.mass (μ.map (fun σ => (σ p, σ q))) x
            - Dist.mass ((GSR.uniformDist (Equiv.Perm (Fin N))).map (fun σ => (σ p, σ q))) x| := by
    rfl
  rw [h2] at h1
  have hrewrite : (∑ x : Fin N × Fin N,
        |Dist.mass (μ.map (fun σ => (σ p, σ q))) x
          - Dist.mass ((GSR.uniformDist (Equiv.Perm (Fin N))).map (fun σ => (σ p, σ q))) x|)
      = ∑ x : Fin N × Fin N, |twoPosMass μ p q x - offDiagPairMass N x| := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [twoPosMass_def, uniformDeck_twoPos_mass hN p q hpq x]
  rw [hrewrite] at h1
  exact h1

end Shufflemath.FiniteDeck