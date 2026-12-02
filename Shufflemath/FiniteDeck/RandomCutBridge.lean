module

public import Shufflemath.FiniteDeck.TwoPileComposition
public import Shufflemath.FiniteDeck.TieRankEquiv
public import Shufflemath.FiniteDeck.PrefixExpectation
public import Shufflemath.FiniteDeck.RandomCutMixture
public import Shufflemath.FiniteDeck.FiberResetKernel
public import Shufflemath.FiniteDeck.Gate6Corrected
public import Shufflemath.GSRSegHeadline
public import Shufflemath.FiniteDeck.Redistribution
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.UniformExchange
public import Shufflemath.FiniteDeck.WithinPileOrbit
public import Shufflemath.GSRDeckRound
public import Shufflemath.FiniteDeck.Optimizer

@[expose] public section

set_option linter.style.haveILetI false

namespace Shufflemath
namespace FiniteDeck

open Finset Classical

/-!
# The §4.4/§3.4 distribution bridge (random-size cut)

This module assembles the remaining L5 leg of the 66-riffle random-size-cut
certificate: the projected pre-error bound
`TV((preCutLaw d).map membership, marginalLaw membership) ≤ 99 / (4·2^16)`.

The construction routes the deck-level membership marginal through the
allocation carrier (`obsAlloc`) and the fixed-cut allocation maps
(`plainCutAllocMap`/`tieCutAllocMap` from `TwoPileComposition`), so that the
allocation-valued bound of `TwoPileComposition` (`twoPile_cutAlloc_tv_le_union_wK_biased`)
is exactly the projected pre-error bound, with the id-uniform law identified as
the ideal reference via the two-pile fiber orbit (`fiberOrbit_equiv`).

**Section 1**: pair-source map composition and the actual/ideal per-pile marginal rewrites.
**Section 2**: the ideal embedded pair law is the conditional deck fiber.
**Section 3**: the two allocation-valued mixture laws and their uniform reference.

All real distribution equalities are generic in `N`, `m`, `a`; the 99-card
specialization is deliberately kept in `RandomCutSchedule`.
-/

/-- The product-pushforward identity with a joint map: pushing the product law
through `(f, g)` and then through `h` equals pushing through the joint map. -/
theorem map_product_then {A B C D E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (J : Dist A) (K : Dist B) (f : A → C) (g : B → D) (h : C × D → E) :
    (distProduct J K).map (fun z => h (f z.1, g z.2)) =
      (distProduct (J.map f) (K.map g)).map h := by
  calc
    (distProduct J K).map (fun z => h (f z.1, g z.2))
        = ((distProduct J K).map (fun z => (f z.1, g z.2))).map h := by
      rw [Convexity.StdSimplex.map_map]
    _ = _ := congrArg (fun μ : Dist (C × D) => μ.map h)
      (distProduct_map_comp J K f g)

/-! ### 1.1 The cut observation map -/

/-- The observed random-size cut: apply the sampled `k`-cut to the deck built from the
within-pile embedding of the pair `u`, and observe the allocation. -/
noncomputable def cutObs (N m : Nat) (hm : m ≤ N) (d : Deck N) (kk : TwoPileK N m)
    (u : Equiv.Perm (Fin m) × Equiv.Perm (Fin (N - m))) :
    Allocation N 2 (fun i => (twoPilePartition N m i).card) :=
  obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
    ((twoPileCut N m hm kk).trans ((roundEmbedMap N m hm u).trans d))

/-- The `plainCutAllocMap` is the cut observation of the inverse plain ranks. -/
theorem plainCutAllocMap_eq_cutObs (N m : Nat) (hm : m ≤ N) (d : Deck N) (a : Nat)
    (hnm : 0 < m) (hnr : 0 < N - m) (kk : TwoPileK N m)
    (hk0 : kk.val ≤ m) (hk1 : kk.val ≤ N - m)
    (z : ((Fin m → Fin a) × Equiv.Perm (Fin m)) × ((Fin (N - m) → Fin a) × Equiv.Perm (Fin (N - m)))) :
    plainCutAllocMap d hnm hnr hm kk.val hk0 hk1 z =
      cutObs N m hm d kk
        ((rankEquiv m a hnm z.1.1).symm, (rankEquiv (N - m) a hnr z.2.1).symm) := by
  rfl

/-- The `tieCutAllocMap` is the cut observation of the inverse tie ranks. -/
theorem tieCutAllocMap_eq_cutObs (N m : Nat) (hm : m ≤ N) (d : Deck N) (a : Nat)
    (hnm : 0 < m) (hnr : 0 < N - m) (kk : TwoPileK N m)
    (hk0 : kk.val ≤ m) (hk1 : kk.val ≤ N - m)
    (z : ((Fin m → Fin a) × Equiv.Perm (Fin m)) × ((Fin (N - m) → Fin a) × Equiv.Perm (Fin (N - m)))) :
    tieCutAllocMap d hnm hnr hm kk.val hk0 hk1 z =
      cutObs N m hm d kk
        ((tieRank m a hnm z.1.1 z.1.2).symm, (tieRank (N - m) a hnr z.2.1 z.2.2).symm) := by
  rfl

/-! ### 1.2 Pair-source map composition: the fixed-kk marginal rewrites -/

/-- The actual per-pile marginal rewrites: the joint biased source pushed through the
inverse plain ranks is the biased rank law pushed through the inversion. -/
theorem map_plainCutAllocMap_eq_map_pullPair (N m : Nat) (hm : m ≤ N) (d : Deck N) (a : Nat)
    (hnm : 0 < m) (hnr : 0 < N - m) (kk : TwoPileK N m)
    (hk0 : kk.val ≤ m) (hk1 : kk.val ≤ N - m)
    (pL pR : Fin a → Rat) (ha : 0 < a)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    (twoPilePrefixSource pL pR ha ha m (N - m) hnm hnr hpL_nonneg hpL_total
      hpR_nonneg hpR_total).map
      (plainCutAllocMap d hnm hnr hm kk.val hk0 hk1) =
      (distProduct
        ((biasedRankLaw pL ha hnm hpL_nonneg hpL_total).map (fun r => r.symm))
        ((biasedRankLaw pR ha hnr hpR_nonneg hpR_total).map (fun r => r.symm))).map
      (cutObs N m hm d kk) := by
  haveI : Nonempty (Fin m → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  haveI : Nonempty (Fin (N - m) → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  show (distProduct
        (jointBiasedSource (p := pL) ha hnm hpL_nonneg hpL_total)
        (jointBiasedSource (p := pR) ha hnr hpR_nonneg hpR_total)).map
      (plainCutAllocMap d hnm hnr hm kk.val hk0 hk1) = _
  rw [show plainCutAllocMap d hnm hnr hm kk.val hk0 hk1 =
    fun z => cutObs N m hm d kk
      ((rankEquiv m a hnm z.1.1).symm, (rankEquiv (N - m) a hnr z.2.1).symm) from
    funext fun z => plainCutAllocMap_eq_cutObs N m hm d a hnm hnr kk hk0 hk1 z]
  have hJ : (jointBiasedSource (p := pL) ha hnm hpL_nonneg hpL_total).map
      (fun u => (rankEquiv m a hnm u.1).symm) =
      (biasedRankLaw pL ha hnm hpL_nonneg hpL_total).map (fun r => r.symm) :=
    jointBiasedSource_map_rankEquiv_symm pL ha hnm hpL_nonneg hpL_total
  have hR : (jointBiasedSource (p := pR) ha hnr hpR_nonneg hpR_total).map
      (fun u => (rankEquiv (N - m) a hnr u.1).symm) =
      (biasedRankLaw pR ha hnr hpR_nonneg hpR_total).map (fun r => r.symm) :=
    jointBiasedSource_map_rankEquiv_symm pR ha hnr hpR_nonneg hpR_total
  have hstep : (distProduct
        (jointBiasedSource (p := pL) ha hnm hpL_nonneg hpL_total)
        (jointBiasedSource (p := pR) ha hnr hpR_nonneg hpR_total)).map
      (fun z => cutObs N m hm d kk ((rankEquiv m a hnm z.1.1).symm, (rankEquiv (N - m) a hnr z.2.1).symm)) =
    (distProduct
      ((jointBiasedSource (p := pL) ha hnm hpL_nonneg hpL_total).map
        (fun u => (rankEquiv m a hnm u.1).symm))
      ((jointBiasedSource (p := pR) ha hnr hpR_nonneg hpR_total).map
        (fun u => (rankEquiv (N - m) a hnr u.1).symm))).map
      (cutObs N m hm d kk) := by
    rw [← distProduct_map_comp
      (jointBiasedSource (p := pL) ha hnm hpL_nonneg hpL_total)
      (jointBiasedSource (p := pR) ha hnr hpR_nonneg hpR_total)
      (fun u => (rankEquiv m a hnm u.1).symm)
      (fun u => (rankEquiv (N - m) a hnr u.1).symm)]
    rw [Convexity.StdSimplex.map_map]
  rw [hstep, hJ, hR]

/-- The reference (uniform) per-pile marginal rewrites: the joint biased source pushed
through the inverse tie ranks is the uniform law on permutations pushed through the
inversion. -/
theorem map_tieCutAllocMap_eq_map_uniformPair (N m : Nat) (hm : m ≤ N) (d : Deck N) (a : Nat)
    (hnm : 0 < m) (hnr : 0 < N - m) (kk : TwoPileK N m)
    (hk0 : kk.val ≤ m) (hk1 : kk.val ≤ N - m)
    (pL pR : Fin a → Rat) (ha : 0 < a)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    (twoPilePrefixSource pL pR ha ha m (N - m) hnm hnr hpL_nonneg hpL_total
      hpR_nonneg hpR_total).map
      (tieCutAllocMap d hnm hnr hm kk.val hk0 hk1) =
      (distProduct (GSR.uniformDist (Equiv.Perm (Fin m)))
                   (GSR.uniformDist (Equiv.Perm (Fin (N - m))))).map
      (cutObs N m hm d kk) := by
  haveI : Nonempty (Fin m → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  haveI : Nonempty (Fin (N - m) → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  show (distProduct
        (jointBiasedSource (p := pL) ha hnm hpL_nonneg hpL_total)
        (jointBiasedSource (p := pR) ha hnr hpR_nonneg hpR_total)).map
      (tieCutAllocMap d hnm hnr hm kk.val hk0 hk1) = _
  rw [show tieCutAllocMap d hnm hnr hm kk.val hk0 hk1 =
    fun z => cutObs N m hm d kk
      ((tieRank m a hnm z.1.1 z.1.2).symm, (tieRank (N - m) a hnr z.2.1 z.2.2).symm) from
    funext fun z => tieCutAllocMap_eq_cutObs N m hm d a hnm hnr kk hk0 hk1 z]
  have hJ : (jointBiasedSource (p := pL) ha hnm hpL_nonneg hpL_total).map
      (fun u => (tieRank m a hnm u.1 u.2).symm) =
      GSR.uniformDist (Equiv.Perm (Fin m)) :=
    jointBiasedSource_map_tieRank_symm pL ha hnm hpL_nonneg hpL_total
  have hR : (jointBiasedSource (p := pR) ha hnr hpR_nonneg hpR_total).map
      (fun u => (tieRank (N - m) a hnr u.1 u.2).symm) =
      GSR.uniformDist (Equiv.Perm (Fin (N - m))) :=
    jointBiasedSource_map_tieRank_symm pR ha hnr hpR_nonneg hpR_total
  have hstep : (distProduct
        (jointBiasedSource (p := pL) ha hnm hpL_nonneg hpL_total)
        (jointBiasedSource (p := pR) ha hnr hpR_nonneg hpR_total)).map
      (fun z => cutObs N m hm d kk ((tieRank m a hnm z.1.1 z.1.2).symm, (tieRank (N - m) a hnr z.2.1 z.2.2).symm)) =
    (distProduct
      ((jointBiasedSource (p := pL) ha hnm hpL_nonneg hpL_total).map
        (fun u => (tieRank m a hnm u.1 u.2).symm))
      ((jointBiasedSource (p := pR) ha hnr hpR_nonneg hpR_total).map
        (fun u => (tieRank (N - m) a hnr u.1 u.2).symm))).map
      (cutObs N m hm d kk) := by
    rw [← distProduct_map_comp
      (jointBiasedSource (p := pL) ha hnm hpL_nonneg hpL_total)
      (jointBiasedSource (p := pR) ha hnr hpR_nonneg hpR_total)
      (fun u => (tieRank m a hnm u.1 u.2).symm)
      (fun u => (tieRank (N - m) a hnr u.1 u.2).symm)]
    rw [Convexity.StdSimplex.map_map]
  rw [hstep, hJ, hR]

/-! ### 2. The ideal embedded pair law is the conditional deck fiber -/

/-- The two-pile block 0 is exactly the left positions (symbolically, even at empty piles). -/
theorem twoPilePartition_zero_eq_leftPositions (N m : Nat) (hm : m ≤ N) :
    twoPilePartition N m 0 = leftPositions N m hm := by
  ext x
  constructor
  · intro hx
    exact (memLeftPositions_val N m hm x).mpr ((twoPilePartition_mem_zero N m hm x).mp hx)
  · intro hx
    exact (twoPilePartition_mem_zero N m hm x).mpr ((memLeftPositions_val N m hm x).mp hx)

/-- The pile-0 card set of the observed allocation is exactly the left-card set. -/
theorem pileCard_obsAlloc_zero (P : Fin 2 → Finset (Fin N)) (hP : IsPartition P)
    (hP0 : P 0 = leftPositions N m hm) (e : Deck N) :
    pileCard (obsAlloc P hP e) 0 = leftCards N m hm e := by
  simp only [obsAlloc_pileCard, hP0]
  rfl

/-- Two allocations over `Fin 2` with equal pile-0 card sets are equal. -/
theorem alloc2_eq_of_zero_eq {N : Nat} {n : Fin 2 → Nat}
    (A B : Allocation N 2 n)
    (h : pileCard A 0 = pileCard B 0) : A = B := by
  apply Subtype.ext
  funext x
  have hmem : x ∈ pileCard A 0 ↔ x ∈ pileCard B 0 := by rw [h]
  have hx : (A.val x = 0) ↔ (B.val x = 0) := by
    simpa only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  by_cases hA : A.val x = 0
  · exact hA.trans (hx.mp hA).symm
  · have hB : B.val x ≠ 0 := fun hB => hA (hx.mpr hB)
    have ha0 : (A.val x).val ≠ 0 := fun h0 => hA (Fin.ext h0)
    have hb0 : (B.val x).val ≠ 0 := fun h0 => hB (Fin.ext h0)
    have ha1 : (A.val x).val = 1 := by
      have := (A.val x).isLt
      omega
    have hb1 : (B.val x).val = 1 := by
      have := (B.val x).isLt
      omega
    exact Fin.ext (by omega)

/-- The obs fiber (equality of allocations) and the left-card fiber are the same
underlying decks. -/
theorem obs_eq_iff_leftCards_eq (N m : Nat) (hm : m ≤ N) (d e : Deck N) :
    obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) e =
      obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d ↔
      leftCards N m hm e = leftCards N m hm d := by
  have hP := twoPilePartition_isPartition N m hm
  have hP0 : twoPilePartition N m 0 = leftPositions N m hm :=
    twoPilePartition_zero_eq_leftPositions N m hm
  constructor
  · intro heq
    have h1 : pileCard (obsAlloc (twoPilePartition N m) hP e) 0 =
        pileCard (obsAlloc (twoPilePartition N m) hP d) 0 :=
      congrArg (fun A => pileCard A 0) heq
    rw [obsAlloc_pileCard, hP0, obsAlloc_pileCard, hP0] at h1
    exact h1
  · intro heq
    apply alloc2_eq_of_zero_eq _ _
    have h1 : pileCard (obsAlloc (twoPilePartition N m) hP e) 0 =
        pileCard (obsAlloc (twoPilePartition N m) hP d) 0 := by
      rw [obsAlloc_pileCard, hP0, obsAlloc_pileCard, hP0]
      exact heq
    exact h1

/-! ### 2.2 The ideal pair law equals the conditional fiber map -/

/-- The obs-fiber equivalence: changing only the proof field between the
left-card fiber and the obs fiber. -/
noncomputable def obsFiberEquiv (N m : Nat) (hm : m ≤ N) (d : Deck N) :
    { e : Deck N // leftCards N m hm e = leftCards N m hm d } ≃
    { e : Deck N // obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) e =
        obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d } where
  toFun e := ⟨e.val, (obs_eq_iff_leftCards_eq N m hm d e).mpr e.property⟩
  invFun e := ⟨e.val, (obs_eq_iff_leftCards_eq N m hm d e).mp e.property⟩
  left_inv _e := Subtype.ext rfl
  right_inv _e := Subtype.ext rfl

/-- The fiber-orbit equivalence composed with the obs-fiber proof-change equivalence. -/
noncomputable def fiberOrbitObsEquiv (N m : Nat) (hm : m ≤ N) (d : Deck N) :
    (Equiv.Perm (Fin m) × Equiv.Perm (Fin (N - m))) ≃
    { e : Deck N // obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) e =
        obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d } :=
  (fiberOrbit_equiv N m hm d).trans (obsFiberEquiv N m hm d)

/-- The evaluation lemma: the underlying deck of the composed equivalence is the
embedded within-pile pair applied to `d`. -/
theorem fiberOrbitObsEquiv_val (N m : Nat) (hm : m ≤ N) (d : Deck N)
    (u : Equiv.Perm (Fin m) × Equiv.Perm (Fin (N - m))) :
    (fiberOrbitObsEquiv N m hm d u).val = (roundEmbedMap N m hm u).trans d := by
  simp only [fiberOrbitObsEquiv, Equiv.trans_apply, fiberOrbit_equiv]
  show ((fiberMap N m hm d u).val) = (roundEmbedMap N m hm u).trans d
  rfl

/-- **The ideal pair law is the conditional fiber map** (§2.2): the uniform product law
on the within-pile pair pushed through the pile embedding and the cut `d` is the
ideal source-reset kernel — the uniform law on the deck fiber at this deck's allocation. -/
theorem uniformPair_map_roundEmbedMap_trans_d (N m : Nat) (hm : m ≤ N)
    (d : Deck N) :
    (distProduct (GSR.uniformDist (Equiv.Perm (Fin m)))
                 (GSR.uniformDist (Equiv.Perm (Fin (N - m))))).map
      (fun u => (roundEmbedMap N m hm u).trans d) =
      sourceIdealResetKernel (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d := by
  -- rewrite the outer map to use the composed fiber-orbit equivalence
  rw [show (fun u => (roundEmbedMap N m hm u).trans d) =
      (fun u => (fiberOrbitObsEquiv N m hm d u).val) from
    funext fun u => (fiberOrbitObsEquiv_val N m hm d u).symm]
  -- map = map over the equivalence, then fiber uniform map
  rw [← Convexity.StdSimplex.map_map]
  haveI : Nonempty (Equiv.Perm (Fin m) × Equiv.Perm (Fin (N - m))) :=
    ⟨⟨Equiv.refl (Fin m), Equiv.refl (Fin (N - m))⟩⟩
  haveI : Nonempty {e : Deck N // obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) e =
      obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d} :=
    ⟨⟨d, rfl⟩⟩
  rw [Optimizer.distProduct_uniformDist_eq_uniformDist]
  rw [GSR.map_bijective_uniformDist (fiberOrbitObsEquiv N m hm d)]
  rw [uniformFiberMapEqFiberLaw (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm))
    (obsAlloc_surj (twoPilePartition N m) (twoPilePartition_isPartition N m hm))
    (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d)]
  rfl

/-! ### 3. The allocation mixture laws, uniform reference, and quantitative bound -/

/-- The fixed-kk map composition for the pre-stage law: the actual finite pre-stage
kernel's deck law (finite corrected U) followed by the sampled cut and the
observation equals the per-cut law of the pull-pair map. -/
theorem observed_actual_mixture_eq (N m : Nat) (hm : m ≤ N) (d : Deck N)
    (aL : Nat) (haL : 0 < aL) (aR : Nat) (haR : 0 < aR)
    (hLpos : 0 < m) (hRpos : 0 < N - m) :
    ((FiniteKernel.apply
        (permutationActionKernel
          (rhoRoundFiniteCorrectedU N m hm hLpos hRpos aL haL aR haR) d)
        (randomBlockCutKernel N m hm)).map
      (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)))
  =
    FiniteKernel.apply (twoPileWK N m hm)
      (fun kk => (distProduct
          (BinaryStableSort.pullLaw m aL haL hLpos)
          (BinaryStableSort.pullLaw (N - m) aR haR hRpos)).map
        (fun u => cutObs N m hm d kk u)) := by
  rw [apply_randomBlockCutKernel_map_obs]
  congr 1
  funext kk
  simp only [permutationActionKernel]
  simp only [rhoRoundFiniteCorrectedU]
  simp only [Convexity.StdSimplex.map_map]
  rfl

/-- The ideal embedded pair law followed by the sampled cut: the ideal mixture map
equals the wK-mixture of the per-cut pair laws. -/
theorem observed_ideal_mixture_eq (N m : Nat) (hm : m ≤ N) (d : Deck N) :
    ((FiniteKernel.apply
        (sourceIdealResetKernel (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d)
        (randomBlockCutKernel N m hm)).map
      (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)))
  =
    FiniteKernel.apply (twoPileWK N m hm)
      (fun kk => (distProduct
          (GSR.uniformDist (Equiv.Perm (Fin m)))
          (GSR.uniformDist (Equiv.Perm (Fin (N - m))))).map
        (fun u => cutObs N m hm d kk u)) := by
  rw [apply_randomBlockCutKernel_map_obs]
  congr 1
  funext kk
  rw [← uniformPair_map_roundEmbedMap_trans_d N m hm d]
  rw [Convexity.StdSimplex.map_map]
  rfl

/-- The ideal allocation mixture is exactly the literal k-indexed destination-cut
mixture — no new Fubini or hypergeometric combinatorics is needed. -/
theorem observed_ideal_mixture_eq_precutMixture (N m : Nat) (hm : m ≤ N) (d : Deck N) :
    ((FiniteKernel.apply
        (sourceIdealResetKernel (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d)
        (randomBlockCutKernel N m hm)).map
      (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)))
  =
    twoPilePrecutMixture N m hm d := by
  rw [apply_randomBlockCutKernel_map_obs]
  congr 1

/-- Any constant-mass law on a nonempty finite type equals the uniform law. -/
theorem dist_eq_uniform_of_constant_mass {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (μ : Dist X) (c : Rat) (hc : ∀ x, μ.mass x = c) :
    μ = GSR.uniformDist X := by
  have hs := Dist.sum_mass μ
  have hsum : (Fintype.card X : Rat) * c = 1 := by
    calc
      _ = ∑ _x : X, c := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x : X, μ.mass x := by simp_rw [hc]
      _ = 1 := hs
  have hcard : (Fintype.card X : Rat) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card X ≠ 0)
  have hc' : c = (Fintype.card X : Rat)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hcard).2 (by simpa [mul_comm] using hsum)
  ext x
  change μ.mass x = (GSR.uniformDist X).mass x
  rw [hc, hc', GSR.mass_uniformDist]

/-- The ideal mixture equals the allocation marginal of global uniform: the
constant-mass law on the allocation carrier is the uniform law. -/
theorem ideal_mixture_eq_uniform_pushforward (N m : Nat) (hm : m ≤ N) (d : Deck N) :
    twoPilePrecutMixture N m hm d =
      (GSR.uniformDist (Deck N)).map
        (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)) := by
  letI : Nonempty (Allocation N 2 (fun j => (twoPilePartition N m j).card)) :=
    Allocation.nonemptyOfPartition (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
  have hconst : ∀ A : Allocation N 2 (fun j => (twoPilePartition N m j).card),
      Dist.mass (twoPilePrecutMixture N m hm d) A = 1 / (Nat.choose N m : Rat) := by
    intro A
    exact twoPile_randomCut_mixture_mass N m hm d A
  have h1 := dist_eq_uniform_of_constant_mass (twoPilePrecutMixture N m hm d)
    (1 / (Nat.choose N m : Rat)) hconst
  rw [h1]
  rw [uniformDeck_pushforward_eq_uniformAlloc_isPartition (twoPilePartition N m)
      (twoPilePartition_isPartition N m hm)]
  rfl

/-! ### 3.3 The generic physical allocation TV bound -/

private theorem fair_tie_mixture_eq_uniform_pair_mixture (N m : Nat) (hm : m ≤ N) (d : Deck N)
    (a : Nat) (ha : 0 < a) (hLpos : 0 < m) (hRpos : 0 < N - m) :
    FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource (fun _ => (a:Rat)⁻¹) (fun _ => (a:Rat)⁻¹) ha ha
            m (N - m) hLpos hRpos (fairNonneg ha) (fairTotal ha) (fairNonneg ha) (fairTotal ha)).map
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
        (fun _ => (a:Rat)⁻¹) (fun _ => (a:Rat)⁻¹) ha (fairNonneg ha) (fairTotal ha)
        (fairNonneg ha) (fairTotal ha)]

private theorem fair_plain_mixture_eq_pull_pair_mixture (N m : Nat) (hm : m ≤ N) (d : Deck N)
    (a : Nat) (ha : 0 < a) (hLpos : 0 < m) (hRpos : 0 < N - m) :
    FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (distProduct
            (BinaryStableSort.pullLaw m a ha hLpos)
            (BinaryStableSort.pullLaw (N - m) a ha hRpos)).map
          (fun u => cutObs N m hm d kk u)) =
      FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource (fun _ => (a:Rat)⁻¹) (fun _ => (a:Rat)⁻¹) ha ha
            m (N - m) hLpos hRpos (fairNonneg ha) (fairTotal ha) (fairNonneg ha) (fairTotal ha)).map
          (fun z => plainCutAllocMap d hLpos hRpos hm kk.val
            (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
            (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
            z)) := by
  congr 1
  funext kk
  rw [show (BinaryStableSort.pullLaw m a ha hLpos) =
      (biasedRankLaw (fun _ => (a:Rat)⁻¹) ha hLpos (fairNonneg ha) (fairTotal ha)).map (fun r => r.symm)
    from pullLaw_eq_map_symm_uniform_biasedRankLaw m a ha hLpos]
  rw [show (BinaryStableSort.pullLaw (N - m) a ha hRpos) =
      (biasedRankLaw (fun _ => (a:Rat)⁻¹) ha hRpos (fairNonneg ha) (fairTotal ha)).map (fun r => r.symm)
    from pullLaw_eq_map_symm_uniform_biasedRankLaw (N - m) a ha hRpos]
  rw [← map_plainCutAllocMap_eq_map_pullPair N m hm d a hLpos hRpos kk
        (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
        (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
        (fun _ => (a:Rat)⁻¹) (fun _ => (a:Rat)⁻¹) ha (fairNonneg ha) (fairTotal ha)
        (fairNonneg ha) (fairTotal ha)]

/-- The fair-alphabet physical allocation bound: the actual two-pile random-size
cut law (fair alphabet `a`) is at most `m/(4·a) + (N-m)/(4·a)` in TV from the
global uniform allocation law, via the existing tie/plain wK-averaged bound. -/
theorem actual_mixture_tv_le_fair (N m : Nat) (hm : m ≤ N) (d : Deck N)
    (a : Nat) (ha : 0 < a) (hLpos : 0 < m) (hRpos : 0 < N - m) :
    Dist.tv
      ((FiniteKernel.apply
        (permutationActionKernel
          (rhoRoundFiniteCorrectedU N m hm hLpos hRpos a ha a ha) d)
        (randomBlockCutKernel N m hm)).map
        (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)))
      ((GSR.uniformDist (Deck N)).map
        (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)))
    ≤ (m : Rat) * (a : Rat)⁻¹ / 4 + ((N - m : Nat) : Rat) * (a : Rat)⁻¹ / 4 := by
  -- The actual law is the plain (biased) mixture with fair probabilities.
  rw [observed_actual_mixture_eq N m hm d a ha a ha hLpos hRpos]
  rw [fair_plain_mixture_eq_pull_pair_mixture N m hm d a ha hLpos hRpos]
  -- The uniform marginal is the tie (ideal) mixture.
  rw [← ideal_mixture_eq_uniform_pushforward N m hm d]
  rw [← observed_ideal_mixture_eq_precutMixture N m hm d]
  rw [observed_ideal_mixture_eq N m hm d]
  rw [← fair_tie_mixture_eq_uniform_pair_mixture N m hm d a ha hLpos hRpos]
  -- the (tie, plain) bound via the existing wK-averaged theorem
  have hbound : Dist.tv
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource (fun _ => (a:Rat)⁻¹) (fun _ => (a:Rat)⁻¹) ha ha
            m (N - m) hLpos hRpos (fairNonneg ha) (fairTotal ha) (fairNonneg ha) (fairTotal ha)).map
          (fun z => tieCutAllocMap d hLpos hRpos hm kk.val
            (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
            (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
            z)))
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource (fun _ => (a:Rat)⁻¹) (fun _ => (a:Rat)⁻¹) ha ha
            m (N - m) hLpos hRpos (fairNonneg ha) (fairTotal ha) (fairNonneg ha) (fairTotal ha)).map
          (fun z => plainCutAllocMap d hLpos hRpos hm kk.val
            (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
            (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
            z)))
      ≤ (m : Rat) * (a : Rat)⁻¹ / 4 + ((N - m : Nat) : Rat) * (a : Rat)⁻¹ / 4 :=
    @twoPile_cutAlloc_tv_le_union_wK_biased N m 0 a N m hm d
      (fun _ => (a:Rat)⁻¹) (fun _ => (a:Rat)⁻¹) ha hLpos hRpos
      (fairNonneg ha) (fairTotal ha) (fairNonneg ha) (fairTotal ha)
      (a : Rat)⁻¹ (a : Rat)⁻¹ (fun _ => le_rfl) (fun _ => le_rfl)
  rw [Dist.tv_comm]
  exact hbound

end FiniteDeck
end Shufflemath
