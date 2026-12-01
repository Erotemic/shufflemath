module

public import Shufflemath.FiniteDeck.Redistribution
public import Shufflemath.FiniteDeck.PositionAction

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# §3.3 — the random-size two-pile cut kernel (mixture bridge)

The **random-size** two-pile cut treats the cut size `k` as a sampled,
state-independent noise: the k-carrier `Fin (min m (N - m) + 1)` is sampled from
the Fisher–Yates k-law `twoPileWK` (`choose(m,k) * choose(N-m,k) / choose(N,m)`),
and the sampled `k` then selects a deterministic positional block swap
`twoPileCut N m hm k`. This module lands the kernel and the generic two-source
**Fubini identity** that lets a physical observation factor through the sampled
cut:

* `randomBlockCutKernel` — the random-size cut as a `FiniteKernel (Deck N) (Deck N)`,
  built as `permutationActionKernel ((twoPileWK N m hm).map (twoPileCut N m hm))`.
* `apply_map_map_obs` — the reusable two-source Fubini identity: for any
  distribution `μ` on decks, any k-noise `w`, any cut `cut : K → X → Y` and any
  observation `obs : Y → Z`, the observation of the μ-mixture of the k-rows
  equals the w-mixture of the μ-pushforwards:

  ```
  ((apply μ (fun x => w.map (fun k => cut k x))).map obs) =
    apply w (fun k => μ.map (fun x => obs (cut k x)))
  ```

  Both sides assign to each target `y` the double mass `∑ x ∑ k μ(x) * w(k) * 1[obs (cut k x) = y]`,
  and the proof is the mass computation: rewrite both sides by
  `FiniteKernel.apply_mass` and `Dist.map_mass_eq_univ_fiber`, then `Finset.sum_comm`
  and constant-factor pull-out.
* `randomBlockCutKernel_eq_map` — the pointwise shape of the random-size kernel:
  `randomBlockCutKernel d = (twoPileWK …).map (fun k => (twoPileCut k).trans d)`.
* `apply_randomBlockCutKernel_map_obs` — the capstone identity
  `((apply μ (randomBlockCutKernel …)).map obs) =
    apply (twoPileWK …) (fun k => μ.map (fun e => obs ((twoPileCut k).trans e)))`,
  i.e. the observed pre-cut law under the sampled cut is the wK-weighted mixture of
  the per-k observed laws. This is the exact mixture shape the physical cut
  analysis (§3.3) needs.

Standard axioms only. No new probability theory is introduced; the k-carrier is
never expanded.
-/

/-- **The two-source Fubini identity**: for a source distribution `μ` over `X`,
a k-noise `w` over `K`, a cut `cut : K → X → Y` and an observation `obs : Y → Z`,
the observation of the μ-mixture of the per-k cut rows is the w-mixture of the
μ-pushforwards through the per-k observed cut. -/
theorem apply_map_map_obs {X K Y Z : Type*} [Fintype X] [Fintype K] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq K] [DecidableEq Y] [DecidableEq Z]
    (μ : Dist X) (w : Dist K) (cut : K → X → Y) (obs : Y → Z) :
    ((FiniteKernel.apply μ (fun x => w.map (fun k => cut k x))).map obs) =
      FiniteKernel.apply w (fun k => μ.map (fun x => obs (cut k x))) := by
  have hmapmap : ∀ σ : Dist (Dist Y), ∀ g : Y → Z, (σ.join).map g = (σ.map fun d => d.map g).join := by
    intro σ g
    ext1
    simp [Finsupp.mapDomain, add_smul, Finsupp.sum_sum_index, Finsupp.sum_smul_index, Finsupp.smul_sum]
  unfold FiniteKernel.apply
  rw [hmapmap]
  simp only [Convexity.StdSimplex.map_map]
  ext y
  show Dist.mass ((μ.map fun x => w.map (fun k => obs (cut k x))).join) y =
    Dist.mass ((w.map fun k => μ.map (fun x => obs (cut k x))).join) y
  rw [← FiniteKernel.apply, FiniteKernel.apply_mass]
  simp only [Shufflemath.Dist.map_mass_eq_univ_fiber]
  rw [← FiniteKernel.apply]
  rw [FiniteKernel.apply_mass]
  simp only [Shufflemath.Dist.map_mass_eq_univ_fiber]
  calc (∑ x, μ.mass x * ∑ x_1, if obs (cut x_1 x) = y then w.mass x_1 else 0)
      = ∑ x, ∑ x_1, μ.mass x * (if obs (cut x_1 x) = y then w.mass x_1 else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x_1, ∑ x, μ.mass x * (if obs (cut x_1 x) = y then w.mass x_1 else 0) := Finset.sum_comm
    _ = ∑ x_1, w.mass x_1 * ∑ x, (if obs (cut x_1 x) = y then μ.mass x else 0) := by
        refine Finset.sum_congr rfl fun x_1 _ => ?_
        calc (∑ x, μ.mass x * (if obs (cut x_1 x) = y then w.mass x_1 else 0))
            = ∑ x, w.mass x_1 * (if obs (cut x_1 x) = y then μ.mass x else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases h : obs (cut x_1 x) = y <;> simp [h] <;> ring
          _ = w.mass x_1 * ∑ x, (if obs (cut x_1 x) = y then μ.mass x else 0) := by
              rw [Finset.mul_sum]
    _ = (∑ x, w.mass x * ∑ x_1, if obs (cut x x_1) = y then μ.mass x_1 else 0) := rfl

/-- The **random-size** two-pile cut kernel: the k-carrier `TwoPileK N m` is sampled
from the Fisher–Yates k-law `twoPileWK`, and the sampled `k` selects the deterministic
positional block swap `twoPileCut N m hm k`. The action is `p.trans d` on the current
deck — the state-dependent action-kernel semantics. -/
noncomputable def randomBlockCutKernel (N m : Nat) (hm : m ≤ N) :
    FiniteKernel (Deck N) (Deck N) :=
  permutationActionKernel ((twoPileWK N m hm).map (twoPileCut N m hm))

/-- The pointwise shape of the random-size cut kernel: the image of any deck under
the kernel is the wK-mixture of the sampled-k cuts. -/
theorem randomBlockCutKernel_eq_map (N m : Nat) (hm : m ≤ N) (d : Deck N) :
    randomBlockCutKernel N m hm d =
      (twoPileWK N m hm).map (fun k => (twoPileCut N m hm k).trans d) := by
  unfold randomBlockCutKernel permutationActionKernel
  exact Convexity.StdSimplex.map_map _ _ _

/-- **The random-size observed-cut identity**: the observed pre-cut law under the
random-size cut kernel is the wK-weighted mixture of the per-k observed laws. -/
theorem apply_randomBlockCutKernel_map_obs (N m : Nat) (hm : m ≤ N)
    (μ : Dist (Deck N)) (obs : Deck N → Allocation N 2 (fun i => (twoPilePartition N m i).card)) :
    ((FiniteKernel.apply μ (randomBlockCutKernel N m hm)).map obs) =
      FiniteKernel.apply (twoPileWK N m hm) (fun k => μ.map (fun e => obs ((twoPileCut N m hm k).trans e))) := by
  have key : (randomBlockCutKernel N m hm) =
      (fun d => (twoPileWK N m hm).map (fun k => (twoPileCut N m hm k).trans d)) := by
    funext d
    unfold randomBlockCutKernel permutationActionKernel
    exact Convexity.StdSimplex.map_map _ _ _
  rw [key]
  exact apply_map_map_obs μ (twoPileWK N m hm) (fun k e => (twoPileCut N m hm k).trans e) obs

end FiniteDeck
end Shufflemath
