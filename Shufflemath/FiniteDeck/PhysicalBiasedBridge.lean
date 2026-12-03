module

public import Shufflemath.FiniteDeck.RandomCutBridge
public import Shufflemath.FiniteDeck.BiasedRankLaw
public import Shufflemath.FiniteDeck.TwoPileComposition

@[expose] public section

/-!
# Physical biased-sensitivity bridge (bounded-closure guide §3)

Projects the physical two-pile random-size-cut law with **arbitrary IID biased
labels** (zero-probability labels allowed) onto the two-pile allocation
carrier, and bounds its TV against the uniform reference by the sum of
per-pile prefix budgets — `min 1 (m*pmaxL/4 + (N-m)*pmaxR/4)`, projected
allocation/membership TV, NOT full permutation TV.

The noise is the product of the two within-pile biased inverse-rank laws pushed
through the two-pile embedding (`biasedPhysicalPreLaw`); the deck row is the
`permutationActionKernel`.  For the fair alphabet this is exactly
`actual_mixture_tv_le_fair` up to the same `biasedRankLaw_uniform` identification.
-/

namespace Shufflemath
namespace FiniteDeck

/-- The biased physical pre-stage noise law on `Equiv.Perm (Fin N)`: the product
of the two within-pile biased **inverse-rank** laws pushed through the two-pile
embedding.  `biasedRankLaw p ha hn hp_nonneg hp_total` is the biased label-fiber
law on `Equiv.Perm (Fin n)`; `.map (fun r => r.symm)` inverts it. -/
noncomputable def biasedPhysicalPreLaw (N m : Nat) (hm : m ≤ N)
    (pL pR : Fin a → Rat) (ha : 0 < a)
    (hLpos : 0 < m) (hRpos : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    Dist (Equiv.Perm (Fin N)) :=
  (distProduct
    ((biasedRankLaw pL ha hLpos hpL_nonneg hpL_total).map (fun r => r.symm))
    ((biasedRankLaw pR ha hRpos hpR_nonneg hpR_total).map (fun r => r.symm))).map (roundEmbedMap N m hm)

/-- **Biased actual mixture identity**: the physical biased pre-stage deck law
followed by the sampled cut and the allocation observation is the wK mixture of
the product of the two biased inverse-rank pull laws mapped through `cutObs`. -/
theorem biasedObserved_actual_mixture_eq (N m : Nat) (hm : m ≤ N) (d : Deck N)
    (a : Nat) (ha : 0 < a)
    (hLpos : 0 < m) (hRpos : 0 < N - m)
    (pL pR : Fin a → Rat)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    ((FiniteKernel.apply
        (permutationActionKernel (biasedPhysicalPreLaw N m hm pL pR ha hLpos hRpos
          hpL_nonneg hpL_total hpR_nonneg hpR_total) d)
        (randomBlockCutKernel N m hm)).map
      (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)))
  =
    FiniteKernel.apply (twoPileWK N m hm)
      (fun kk => (distProduct
          ((biasedRankLaw pL ha hLpos hpL_nonneg hpL_total).map (fun r => r.symm))
          ((biasedRankLaw pR ha hRpos hpR_nonneg hpR_total).map (fun r => r.symm))).map
        (fun u => cutObs N m hm d kk u)) := by
  rw [apply_randomBlockCutKernel_map_obs]
  congr 1
  funext kk
  simp only [permutationActionKernel, biasedPhysicalPreLaw, Convexity.StdSimplex.map_map]
  rfl

/-- The reverse of `map_plainCutAllocMap_eq_map_pullPair` at the whole wK-mixture
level: the biased inverse-rank product row is the plain-cut pull-pair mixture. -/
private theorem biased_plain_mixture_eq_pull_pair_mixture (N m : Nat) (hm : m ≤ N) (d : Deck N)
    (a : Nat) (ha : 0 < a) (hLpos : 0 < m) (hRpos : 0 < N - m)
    (pL pR : Fin a → Rat)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (distProduct
            ((biasedRankLaw pL ha hLpos hpL_nonneg hpL_total).map (fun r => r.symm))
            ((biasedRankLaw pR ha hRpos hpR_nonneg hpR_total).map (fun r => r.symm))).map
          (fun u => cutObs N m hm d kk u)) =
      FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha ha m (N - m) hLpos hRpos hpL_nonneg hpL_total
            hpR_nonneg hpR_total).map
          (fun z => plainCutAllocMap d hLpos hRpos hm kk.val
            (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
            (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
            z)) := by
  congr 1
  funext kk
  rw [← map_plainCutAllocMap_eq_map_pullPair N m hm d a hLpos hRpos kk
        (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
        (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
        pL pR ha hpL_nonneg hpL_total hpR_nonneg hpR_total]

/-- The reverse of `map_tieCutAllocMap_eq_map_uniformPair` at the whole wK-mixture
level: the uniform-pair row is the tie-cut prefix-source mixture. -/
private theorem biased_tie_mixture_eq_uniform_pair_mixture (N m : Nat) (hm : m ≤ N) (d : Deck N)
    (a : Nat) (ha : 0 < a) (hLpos : 0 < m) (hRpos : 0 < N - m)
    (pL pR : Fin a → Rat)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha ha m (N - m) hLpos hRpos hpL_nonneg hpL_total
            hpR_nonneg hpR_total).map
          (fun z => tieCutAllocMap d hLpos hRpos hm kk.val
            (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
            (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
            z)) =
      FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (distProduct
            (GSR.uniformDist (Equiv.Perm (Fin m)))
            (GSR.uniformDist (Equiv.Perm (Fin (N - m))))).map
          (fun u => cutObs N m hm d kk u)) := by
  congr 1
  funext kk
  rw [← map_tieCutAllocMap_eq_map_uniformPair N m hm d a hLpos hRpos kk
        (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
        (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
        pL pR ha hpL_nonneg hpL_total hpR_nonneg hpR_total]

/-- **The physical biased-sensitivity bridge**: for arbitrary normalized
nonnegative IID biases in both piles (zero-probability labels allowed,
degenerate point-mass cases included), the projected allocation law of the
physical two-pile random-size cut after the biased pre-shuffle is at most
`min 1 (m*pmaxL/4 + (N-m)*pmaxR/4)` in TV from the global uniform allocation law.
This is the projected allocation/membership TV, not full permutation TV. -/
theorem biased_physical_cutAlloc_tv_le_min (N m : Nat) (hm : m ≤ N) (d : Deck N)
    (a : Nat) (ha : 0 < a)
    (hLpos : 0 < m) (hRpos : 0 < N - m)
    (pL pR : Fin a → Rat)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (pmaxL pmaxR : Rat) (hpmaxL : ∀ j, pL j ≤ pmaxL) (hpmaxR : ∀ j, pR j ≤ pmaxR) :
    Dist.tv
      ((FiniteKernel.apply
        (permutationActionKernel (biasedPhysicalPreLaw N m hm pL pR ha hLpos hRpos
          hpL_nonneg hpL_total hpR_nonneg hpR_total) d)
        (randomBlockCutKernel N m hm)).map
        (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)))
      ((GSR.uniformDist (Deck N)).map
        (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)))
    ≤ min 1 ((m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4) := by
  -- actual = plain mixture
  rw [biasedObserved_actual_mixture_eq N m hm d a ha hLpos hRpos pL pR
    hpL_nonneg hpL_total hpR_nonneg hpR_total]
  rw [biased_plain_mixture_eq_pull_pair_mixture N m hm d a ha hLpos hRpos pL pR
    hpL_nonneg hpL_total hpR_nonneg hpR_total]
  -- uniform target = tie mixture
  rw [← ideal_mixture_eq_uniform_pushforward N m hm d]
  rw [← observed_ideal_mixture_eq_precutMixture N m hm d]
  rw [observed_ideal_mixture_eq N m hm d]
  rw [← biased_tie_mixture_eq_uniform_pair_mixture N m hm d a ha hLpos hRpos pL pR
    hpL_nonneg hpL_total hpR_nonneg hpR_total]
  -- the (tie, plain) wK-averaged bound
  have hbound : Dist.tv
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha ha m (N - m) hLpos hRpos hpL_nonneg hpL_total
            hpR_nonneg hpR_total).map
          (fun z => tieCutAllocMap d hLpos hRpos hm kk.val
            (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
            (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
            z)))
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha ha m (N - m) hLpos hRpos hpL_nonneg hpL_total
            hpR_nonneg hpR_total).map
          (fun z => plainCutAllocMap d hLpos hRpos hm kk.val
            (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
            (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
            z)))
      ≤ (m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4 :=
    @twoPile_cutAlloc_tv_le_union_wK_biased N m 0 a N m hm d
      pL pR ha hLpos hRpos
      hpL_nonneg hpL_total hpR_nonneg hpR_total
      pmaxL pmaxR hpmaxL hpmaxR
  rw [Dist.tv_comm]
  exact le_min (Dist.tv_le_one _ _) hbound

/-- The fair-alphabet identification: `biasedPhysicalPreLaw` with uniform biases
is exactly `rhoRoundFiniteCorrectedU` (pullback-equality + `biasedRankLaw_uniform`
style identification, mirroring the fair bridge). -/
theorem biasedPhysicalPreLaw_fair (N m : Nat) (hm : m ≤ N)
    (a : Nat) (ha : 0 < a)
    (hLpos : 0 < m) (hRpos : 0 < N - m) :
    biasedPhysicalPreLaw N m hm (fun _ => (a : Rat)⁻¹) (fun _ => (a : Rat)⁻¹) ha hLpos hRpos
      (fairNonneg ha) (fairTotal ha) (fairNonneg ha) (fairTotal ha) =
    rhoRoundFiniteCorrectedU N m hm hLpos hRpos a ha a ha := by
  unfold biasedPhysicalPreLaw rhoRoundFiniteCorrectedU
  rw [show BinaryStableSort.pullLaw m a ha hLpos =
      (biasedRankLaw (fun _ => (a:Rat)⁻¹) ha hLpos (fairNonneg ha) (fairTotal ha)).map (fun r => r.symm)
    from pullLaw_eq_map_symm_uniform_biasedRankLaw m a ha hLpos]
  rw [show BinaryStableSort.pullLaw (N - m) a ha hRpos =
      (biasedRankLaw (fun _ => (a:Rat)⁻¹) ha hRpos (fairNonneg ha) (fairTotal ha)).map (fun r => r.symm)
    from pullLaw_eq_map_symm_uniform_biasedRankLaw (N - m) a ha hRpos]

/-- **Fair specialization of the physical biased-sensitivity bridge**: with uniform
labels the bound is `min 1 (m*a⁻¹/4 + (N-m)*a⁻¹/4)`, matching
`RandomCutBridge.actual_mixture_tv_le_fair` (up to the cap at 1). -/
theorem biased_physical_cutAlloc_tv_le_min_fair (N m : Nat) (hm : m ≤ N) (d : Deck N)
    (a : Nat) (ha : 0 < a) (hLpos : 0 < m) (hRpos : 0 < N - m) :
    Dist.tv
      ((FiniteKernel.apply
        (permutationActionKernel (rhoRoundFiniteCorrectedU N m hm hLpos hRpos a ha a ha) d)
        (randomBlockCutKernel N m hm)).map
        (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)))
      ((GSR.uniformDist (Deck N)).map
        (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)))
    ≤ min 1 ((m : Rat) * (a : Rat)⁻¹ / 4 + ((N - m : Nat) : Rat) * (a : Rat)⁻¹ / 4) := by
  have hbar := biased_physical_cutAlloc_tv_le_min N m hm d a ha hLpos hRpos
    (fun _ => (a : Rat)⁻¹) (fun _ => (a : Rat)⁻¹)
    (fairNonneg ha) (fairTotal ha) (fairNonneg ha) (fairTotal ha)
    (a : Rat)⁻¹ (a : Rat)⁻¹ (fun _ => le_rfl) (fun _ => le_rfl)
  rw [biasedPhysicalPreLaw_fair N m hm a ha hLpos hRpos] at hbar
  exact hbar

end Shufflemath.FiniteDeck
