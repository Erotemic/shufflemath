module

public import Shufflemath.FiniteDeck.TwoPileExchangeBridge
public import Shufflemath.FiniteDeck.TwoPileFamily
public import Shufflemath.FiniteDeck.DeterministicCutCertificate
public import Shufflemath.FiniteDeck.BLRefinement
public import Shufflemath.FiniteDeck.FixedPairExchange
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.Redistribution
public import Shufflemath.FiniteDeck.IdealResetBridge
public import Shufflemath.FiniteDeck.A3KernelLaw
public import Shufflemath.PhysicalExchangeReduction
public import Shufflemath.FiniteDeck.TwoPile
public import Shufflemath.FiniteDeck.SignedPairEigenfunction
public import Shufflemath.FiniteDeck.ArbitraryPileLift
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath.FiniteDeck

open Finset BernoulliLaplaceGeneral

/-!
# The general two-pile ideal leg: family bound via the exchange chain

This module proves the general `(n, m, k, X)` ideal-leg bound that turns the
certified N = 99 four-phase descent into a statement about *every* headline
two-pile row.  The new content is a fully generic allocation square

```
(R ; C) ; D  =  D ; K
```

where `R = sourceIdealResetKernel (twoPilePartition N m)` is the ideal reset,
`C = deterministic (fixedCutDeck …)` the contiguous cut, `D = deterministic
(membership N m)` the membership read-back and `K = subsetExchangeMembershipKernel`
the perfect-local `k`-exchange.  Pushing the square through the forget map
`allocationForgetMembershipGen` and a new generic pushforward
`fixedPair_forget_pushforward` yields the membership-level square, from which the
peeling identities `R C R = E`, `E R = E`, `(ν E) C R = (ν E) E` collapse the
ideal riffle-interleave chain `[I C]^X I` to `run E X`, where

```
E = exchangeThenLocalReset (membership) (localLift) (rawExchange p) = rawExchange p
  = D ; K ; L.
```

The collapse is proved **generically** over abstract `R`, `C`, `E` with only the
two algebraic hypotheses `(R ; C) ; R = E` and `E ; R = E`, so the inducting
kernels never capture the admissibility hypotheses as explicit parameters.  The
two-pile instance supplies `twoPileResetKernel`, `twoPileCutKernel` and
`twoPileChainKernel = D ; K ; L` and discharges `twoPile_rcr` / `twoPile_elcr`
through the membership-level square.

**Status of the TV bound.**  `twoPileIdealLeg_collapse` identifies the ideal-leg
pushforward from an *arbitrary* start law `mu` with `run E (n+1)`.  Turning this
into the headline bound `TV ≤ exchangeChainTV N m k X + (X+1)·telescope` is
increment 2b-step-3b/4: it must route `run E (n+1) (pointMass d)` through the
certified bridge `two_pile_physical_exchange_chain_tv_eq_exchangeChainTV` (whose
start is the *segregated* deck) and then add the phase telescope budget.  The
start-independence obstruction named in earlier drafts is resolved in the
`StartIndependence` section: `twoPileChain_run_unroll_tv` unrolls the deck
chain `E = D ; K ; L` to the membership chain, `twoPileExchangeKernel_run_perm`
gives run equivariance under card relabelling,
`twoPile_marginalLaw_perm_invariant` shows the membership marginal law is
invariant under the same relabelling, `membershipPerm_transitive` gives
transitivity of the relabelling action on size-`m` card sets (via
`Equiv.Perm.exists_map_finset_eq`), and `twoPileChain_run_deck_start_independence`
concludes that the deck-level TV to uniform is the same from **every** point-mass
start.  The scalar routing through the certified bridge and the telescope
assembly remain the next increment.
-/

section TwoPileIdealLeg

variable {N m k : Nat}

/-- The generic forget map: an allocation of the two-pile partition to its
left-pile (pile-0) membership.  Generic counterpart of the N = 99
`allocationForgetMembership`. -/
noncomputable def allocationForgetMembershipGen (hm : m ≤ N)
    (A : Allocation N 2 (fun i => (twoPilePartition N m i).card)) : Membership N m :=
  ⟨pileCard A 0, by
    rw [pileCard_card]
    have hcard := twoPilePartition_card N m hm (0 : Fin 2)
    rw [hcard]
    simp⟩

theorem allocationForgetMembershipGen_injective (hm : m ≤ N)
    {A B : Allocation N 2 (fun i => (twoPilePartition N m i).card)}
    (h : allocationForgetMembershipGen hm A = allocationForgetMembershipGen hm B) :
    A = B := by
  apply Subtype.ext
  funext x
  have hset : pileCard A 0 = pileCard B 0 := congrArg Subtype.val h
  have hmem : A.val x = 0 ↔ B.val x = 0 := by
    constructor
    · intro hA
      have h : x ∈ pileCard A 0 := by
        simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hA
      rw [hset] at h
      simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    · intro hB
      have h : x ∈ pileCard B 0 := by
        simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hB
      rw [← hset] at h
      simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
  apply Fin.eq_of_val_eq
  have h1 : (A.val x).val = 0 ↔ (B.val x).val = 0 := by
    constructor
    · intro hA0
      have hA : A.val x = 0 := by apply Fin.eq_of_val_eq; exact hA0
      have hB : B.val x = 0 := hmem.mp hA
      simp [hB]
    · intro hB0
      have hB : B.val x = 0 := by apply Fin.eq_of_val_eq; exact hB0
      have hA : A.val x = 0 := hmem.mpr hB
      simp [hA]
  by_cases hA0 : (A.val x).val = 0
  · have hB0 : (B.val x).val = 0 := h1.mp hA0
    exact hA0.trans hB0.symm
  · have hB0 : ¬ (B.val x).val = 0 := fun hh => hA0 (h1.mpr hh)
    have hA1 : (A.val x).val = 1 := by
      have h2 : (A.val x).val < 2 := Fin.is_lt _
      omega
    have hB1 : (B.val x).val = 1 := by
      have h2 : (B.val x).val < 2 := Fin.is_lt _
      omega
    exact hA1.trans hB1.symm

theorem forget_obsAlloc_gen (hm : m ≤ N) (d : Deck N) :
    allocationForgetMembershipGen hm
      (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d) =
    membership N m hm d := by
  apply Subtype.ext
  show pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d) 0 =
    leftCards N m hm d
  rw [obsAlloc_pileCard, twoPilePartition_zero_eq_leftPositions N m hm]
  rfl

theorem obsP_eq_iff_membership (hm : m ≤ N) (e d : Deck N) :
    obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) e =
      obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d ↔
    membership N m hm e = membership N m hm d := by
  constructor
  · intro h
    have h' := congrArg (allocationForgetMembershipGen hm) h
    simpa only [forget_obsAlloc_gen] using h'
  · intro h
    apply allocationForgetMembershipGen_injective hm
    rw [forget_obsAlloc_gen, forget_obsAlloc_gen, h]

/-- The ideal two-pile reset is the membership read-back followed by the local
lift: `R = D ; L`.  Generic counterpart of `reset99_eq_idealLocalReset`. -/
theorem resetP_twoPile_eq_D_L (hm : m ≤ N) :
    sourceIdealResetKernel (twoPilePartition N m) (twoPilePartition_isPartition N m hm) =
    FiniteKernel.comp (FiniteKernel.deterministic (membership N m hm)) (localLift N m hm) := by
  classical
  rw [GSR.comp_deterministic_left]
  funext d
  have hfib :
      FiberDisintegration.fiberSet
        (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm))
        ((obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)) d) =
      FiberDisintegration.fiberSet (membership N m hm) (membership N m hm d) := by
    ext e
    simp only [FiberDisintegration.fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact obsP_eq_iff_membership hm e d
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro e
  show Dist.mass
      (FiberDisintegration.fiberLaw
        (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm))
        (obsAlloc_surj (twoPilePartition N m) (twoPilePartition_isPartition N m hm))
        ((obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)) d)) e =
    Dist.mass
      (FiberDisintegration.fiberLaw (membership N m hm) (membership_surjective N m hm)
        (membership N m hm d)) e
  rw [FiberDisintegration.fiberLaw_mass, FiberDisintegration.fiberLaw_mass]
  simp only [hfib, obsP_eq_iff_membership hm]

/-- Transporting a `pileCardSet` element back through `mapPickEquiv` and
re-mapping gives the original card set. -/
theorem mapPick_mapPickEquiv_symm {N p : Nat} {n : Fin p → Nat}
    (A : Allocation N p n) (i : Fin p) (k : Nat) (W : pileCardSet A i k) :
    mapPick A i ((mapPickEquiv A i k).symm W) = W.1 :=
  congrArg Subtype.val (Equiv.apply_symm_apply (mapPickEquiv A i k) W)

/-- The complement of pile 0 is pile 1 for a two-pile allocation. -/
theorem pileCard_two_compl {N : Nat} {n : Fin 2 → Nat} (A : Allocation N 2 n) :
    (Finset.univ : Finset (Fin N)) \ pileCard A 0 = pileCard A 1 := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, pileCard, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h
    have hne : (A.val x).val ≠ 0 := fun hh => h (Fin.eq_of_val_eq hh)
    have hlt : (A.val x).val < 2 := Fin.isLt _
    have : (A.val x).val = 1 := by omega
    exact Fin.eq_of_val_eq this
  · intro h h0
    have hcontra : (1 : Fin 2) = 0 := h.symm.trans h0
    exact absurd hcontra (by decide)

/-- **The generic cut-then-forget pushforward.**  Pushing the fixed-pair
allocation law through the membership forget map lands exactly on the perfect
local `k`-exchange law `subsetExchangeMembershipKernel`: the cut picks a uniform
`k`-subset from each pile and swaps them, which is a bijection onto the
reachable `m`-piles, each hit with mass `1 / (C(m,k)·C(N−m,k))` — exactly the T3
weight. -/
theorem fixedPair_forget_pushforward (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k) (d : Deck N) :
    (fixedPairKernel
        (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d)
        0 1 k (by decide)
        (by
          have hh : (twoPilePartition N m 0).card = m := twoPilePartition_card N m hm 0
          rw [hh]; exact hk0)
        (by
          have hh : (twoPilePartition N m 1).card = N - m := by
            rw [twoPilePartition_card N m hm]
            simp
          rw [hh]; exact hk1)).map
      (allocationForgetMembershipGen hm) =
    subsetExchangeMembershipKernel (exchangeAdm N m k hm0 hmn hkpos (by omega))
      (membership N m hm d) := by
  classical
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro T
  show Dist.mass ((fixedPairKernel
      (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d)
      0 1 k (by decide)
      (by
        have hh : (twoPilePartition N m 0).card = m := twoPilePartition_card N m hm 0
        rw [hh]; exact hk0)
      (by
        have hh : (twoPilePartition N m 1).card = N - m := by
          rw [twoPilePartition_card N m hm]
          simp
        rw [hh]; exact hk1)).map
      (allocationForgetMembershipGen hm)) T =
    Dist.mass (subsetExchangeMembershipKernel (exchangeAdm N m k hm0 hmn hkpos (by omega))
      (membership N m hm d)) T
  set A := obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d with hAdef
  set S := pileCard A 0 with hSdef
  have hcard0 : (twoPilePartition N m 0).card = m := twoPilePartition_card N m hm 0
  have hcard1 : (twoPilePartition N m 1).card = N - m := by
    rw [twoPilePartition_card N m hm]; simp
  haveI : Nonempty (Pick (twoPilePartition N m 0).card k × Pick (twoPilePartition N m 1).card k) :=
    fixedPair_nonempty A 0 1 k (by decide) (by rw [hcard0]; exact hk0)
      (by rw [hcard1]; exact hk1)
  have hS : S = (membership N m hm d).1 := by
    have hmem : (membership N m hm d).1 = leftCards N m hm d := rfl
    rw [hmem, hSdef, hAdef, obsAlloc_pileCard, twoPilePartition_zero_eq_leftPositions N m hm]
    rfl
  have hdisjSP1 : Disjoint S (pileCard A 1) := by
    rw [hSdef]; exact pileCard_disjoint A (by decide)
  have hTcard : T.1.card = m := T.property
  have hScard : S.card = m := by
    rw [hS]; exact (membership N m hm d).property
  -- The reachable condition on memberships.
  have hcond : (∃ z : Pick (twoPilePartition N m 0).card k × Pick (twoPilePartition N m 1).card k,
      allocationForgetMembershipGen hm (fixedPairAlloc A 0 1 k (by decide) z) = T) ↔
      (S \ T.1).card = k ∧ (T.1 \ S).card = k := by
    constructor
    · rintro ⟨z, hz⟩
      have hT : pileCard (fixedPairAlloc A 0 1 k (by decide) z) 0 = T.1 :=
        congrArg Subtype.val hz
      have hfilt : pileCard (fixedPairAlloc A 0 1 k (by decide) z) 0 =
          (S \ mapPick A 0 z.1) ∪ mapPick A 1 z.2 := by
        show (Finset.univ.filter (fun x => (fixedPairAlloc A 0 1 k (by decide) z).val x = 0)) = _
        have hval : (fixedPairAlloc A 0 1 k (by decide) z).val = fixedPairOwner A 0 1 k z := rfl
        rw [hval, fixedPairOwner_filter_i A 0 1 k (by decide) z, ← hSdef]
      have hTeq : T.1 = (S \ mapPick A 0 z.1) ∪ mapPick A 1 z.2 := hT.symm.trans hfilt
      have hUsub : mapPick A 0 z.1 ⊆ S := by
        rw [hSdef]; exact mapPick_subset A 0 z.1
      have hVsub : mapPick A 1 z.2 ⊆ pileCard A 1 := mapPick_subset A 1 z.2
      have hVnS : Disjoint (mapPick A 1 z.2) S := by
        rw [Finset.disjoint_left]
        intro a ha
        exact Finset.disjoint_left.mp hdisjSP1.symm (hVsub ha)
      have hUVdisj : Disjoint (mapPick A 0 z.1) (mapPick A 1 z.2) := by
        rw [Finset.disjoint_left]
        intro a ha
        have haS : a ∈ S := hUsub ha
        intro ha1
        exact Finset.disjoint_left.mp hdisjSP1.symm (hVsub ha1) haS
      have hsetA : S \ ((S \ mapPick A 0 z.1) ∪ mapPick A 1 z.2) = mapPick A 0 z.1 := by
        apply Finset.ext; intro x
        have hUV : x ∈ mapPick A 0 z.1 → x ∉ mapPick A 1 z.2 :=
          fun hx => Finset.disjoint_left.mp hUVdisj hx
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxS, hxnot⟩
          by_contra hnu
          exact hxnot (Or.inl ⟨hxS, hnu⟩)
        · intro hxU
          refine ⟨hUsub hxU, ?_⟩
          rintro (h | h)
          · exact h.2 hxU
          · exact hUV hxU h
      have hsetB : ((S \ mapPick A 0 z.1) ∪ mapPick A 1 z.2) \ S = mapPick A 1 z.2 := by
        apply Finset.ext; intro x
        have hVS : x ∈ mapPick A 1 z.2 → x ∉ S :=
          fun hx => Finset.disjoint_left.mp hVnS hx
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hX, hnotS⟩
          cases hX with
          | inl h => exact absurd h.1 hnotS
          | inr h => exact h
        · intro hxV
          exact ⟨Or.inr hxV, hVS hxV⟩
      constructor
      · rw [hTeq, hsetA]; exact mapPick_card A 0 z.1
      · rw [hTeq, hsetB]; exact mapPick_card A 1 z.2
    · rintro ⟨h1, h2⟩
      have hUsub : S \ T.1 ⊆ S := fun x hx => (Finset.mem_sdiff.mp hx).1
      have hVsub : T.1 \ S ⊆ pileCard A 1 := by
        have hsub : T.1 \ S ⊆ (Finset.univ : Finset (Fin N)) \ S := by
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
        have hcomp : (Finset.univ : Finset (Fin N)) \ S = pileCard A 1 := by
          rw [hSdef]; exact pileCard_two_compl A
        rw [hcomp] at hsub
        exact hsub
      refine ⟨⟨(mapPickEquiv A 0 k).symm ⟨S \ T.1, hUsub, h1⟩,
        (mapPickEquiv A 1 k).symm ⟨T.1 \ S, hVsub, h2⟩⟩, ?_⟩
      have hU : mapPick A 0 ((mapPickEquiv A 0 k).symm ⟨S \ T.1, hUsub, h1⟩) = S \ T.1 :=
        mapPick_mapPickEquiv_symm A 0 k ⟨S \ T.1, hUsub, h1⟩
      have hV : mapPick A 1 ((mapPickEquiv A 1 k).symm ⟨T.1 \ S, hVsub, h2⟩) = T.1 \ S :=
        mapPick_mapPickEquiv_symm A 1 k ⟨T.1 \ S, hVsub, h2⟩
      have hfilt : pileCard (fixedPairAlloc A 0 1 k (by decide)
          ⟨(mapPickEquiv A 0 k).symm ⟨S \ T.1, hUsub, h1⟩,
            (mapPickEquiv A 1 k).symm ⟨T.1 \ S, hVsub, h2⟩⟩) 0 =
          (S \ (S \ T.1)) ∪ (T.1 \ S) := by
        show (Finset.univ.filter (fun x =>
            (fixedPairAlloc A 0 1 k (by decide) _).val x = 0)) = _
        have hval : (fixedPairAlloc A 0 1 k (by decide)
            ⟨(mapPickEquiv A 0 k).symm ⟨S \ T.1, hUsub, h1⟩,
              (mapPickEquiv A 1 k).symm ⟨T.1 \ S, hVsub, h2⟩⟩).val =
            fixedPairOwner A 0 1 k
            ⟨(mapPickEquiv A 0 k).symm ⟨S \ T.1, hUsub, h1⟩,
              (mapPickEquiv A 1 k).symm ⟨T.1 \ S, hVsub, h2⟩⟩ := rfl
        rw [hval, fixedPairOwner_filter_i A 0 1 k (by decide) _, hU, hV, ← hSdef]
      have hset : (S \ (S \ T.1)) ∪ (T.1 \ S) = T.1 := by
        apply Finset.ext; intro x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (h | h)
          · by_contra hnt
            exact h.2 ⟨h.1, hnt⟩
          · exact h.1
        · intro hxT
          by_cases hxS : x ∈ S
          · exact Or.inl ⟨hxS, fun h => h.2 hxT⟩
          · exact Or.inr ⟨hxT, hxS⟩
      rw [hset] at hfilt
      apply Subtype.ext
      exact hfilt
  -- LHS mass.
  have hLHS : Dist.mass
      ((fixedPairKernel
          A
          0 1 k (by decide)
          (by
            have hh : (twoPilePartition N m 0).card = m := twoPilePartition_card N m hm 0
            rw [hh]; exact hk0)
          (by
            have hh : (twoPilePartition N m 1).card = N - m := by
              rw [twoPilePartition_card N m hm]
              simp
            rw [hh]; exact hk1)).map
        (allocationForgetMembershipGen hm)) T =
      (if ∃ z : Pick (twoPilePartition N m 0).card k × Pick (twoPilePartition N m 1).card k,
          allocationForgetMembershipGen hm (fixedPairAlloc A 0 1 k (by decide) z) = T
        then (Fintype.card
            (Pick (twoPilePartition N m 0).card k × Pick (twoPilePartition N m 1).card k) : Rat)⁻¹
        else 0) := by
    have hmap : (fixedPairKernel
          A
          0 1 k (by decide)
          (by
            have hh : (twoPilePartition N m 0).card = m := twoPilePartition_card N m hm 0
            rw [hh]; exact hk0)
          (by
            have hh : (twoPilePartition N m 1).card = N - m := by
              rw [twoPilePartition_card N m hm]
              simp
            rw [hh]; exact hk1)).map
        (allocationForgetMembershipGen hm) =
      (GSR.uniformDist
          (Pick (twoPilePartition N m 0).card k × Pick (twoPilePartition N m 1).card k)).map
        (fun z => allocationForgetMembershipGen hm (fixedPairAlloc A 0 1 k (by decide) z)) := by
      unfold fixedPairKernel
      rw [Convexity.StdSimplex.map_map]
    rw [hmap]
    have hfinj : Function.Injective
        (fun z => allocationForgetMembershipGen hm (fixedPairAlloc A 0 1 k (by decide) z)) := by
      intro z1 z2 hz
      have hA : fixedPairAlloc A 0 1 k (by decide) z1 = fixedPairAlloc A 0 1 k (by decide) z2 :=
        allocationForgetMembershipGen_injective hm hz
      exact fixedPairAlloc_injective A 0 1 k (by decide) hA
    exact GSR.map_injective_uniform_mass _ hfinj T
  -- RHS mass.
  have hRHS : Dist.mass
      (subsetExchangeMembershipKernel (exchangeAdm N m k hm0 hmn hkpos (by omega))
        (membership N m hm d)) T =
      (if (S \ T.1).card = k ∧ (T.1 \ S).card = k
        then (Nat.choose m k * Nat.choose (N - m) k : Rat)⁻¹
        else 0) := by
    show subsetExchangeKernel N m k (Nat.le_of_lt hmn) hk0 hk1
        (membership N m hm d).1 T.1 =
      (if (S \ T.1).card = k ∧ (T.1 \ S).card = k
        then (Nat.choose m k * Nat.choose (N - m) k : Rat)⁻¹
        else 0)
    rw [← hS]
    dsimp only [subsetExchangeKernel]
    simp only [hScard, hTcard, true_and]
  -- Cardinality of the noise space.
  have hcardF : Fintype.card
      (Pick (twoPilePartition N m 0).card k × Pick (twoPilePartition N m 1).card k) =
      Nat.choose m k * Nat.choose (N - m) k := by
    rw [Fintype.card_prod, Pick.card, Pick.card, hcard0, hcard1]
  -- Assemble.
  rw [hLHS, hRHS]
  simp only [hcond, hcardF, Nat.cast_mul]

/-- **The generic membership-level square.**  Resetting the ideal two-pile
kernel, cutting, and reading membership equals reading membership and then
performing the perfect local `k`-exchange: `(R ; C) ; D = D ; K`.  This pushes
the allocation-level `fixedCut_afterReset_obs_square` through the forget map and
the generic pushforward. -/
theorem resetP_cut_D_eq_D_K (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k) :
    FiniteKernel.comp
      (FiniteKernel.comp
        (sourceIdealResetKernel (twoPilePartition N m) (twoPilePartition_isPartition N m hm))
        (FiniteKernel.deterministic (fixedCutDeck hm hk0 hk1)))
      (FiniteKernel.deterministic (membership N m hm)) =
    fun d => subsetExchangeMembershipKernel (exchangeAdm N m k hm0 hmn hkpos (by omega))
      (membership N m hm d) := by
  classical
  funext d
  change FiniteKernel.apply
      (FiniteKernel.apply
        (sourceIdealResetKernel (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d)
        (FiniteKernel.deterministic (fixedCutDeck hm hk0 hk1)))
      (FiniteKernel.deterministic (membership N m hm)) =
    subsetExchangeMembershipKernel (exchangeAdm N m k hm0 hmn hkpos (by omega))
      (membership N m hm d)
  rw [GSR.apply_deterministic]
  have hs := fixedCut_afterReset_obs_square N m k hm hk0 hk1
  rw [GSR.comp_deterministic_left] at hs
  have hrow := congrFun hs d
  change FiniteKernel.apply
      (FiniteKernel.apply
        (sourceIdealResetKernel (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d)
        (FiniteKernel.deterministic (fixedCutDeck hm hk0 hk1)))
      (FiniteKernel.deterministic
        (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm))) = _ at hrow
  rw [GSR.apply_deterministic] at hrow
  have h := congrArg
    (fun (mu : Dist (Allocation N 2 (fun i => (twoPilePartition N m i).card))) =>
      mu.map (allocationForgetMembershipGen hm)) hrow
  rw [Convexity.StdSimplex.map_map] at h
  have hforget : (fun e => allocationForgetMembershipGen hm
      (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) e)) =
      membership N m hm := by
    funext e
    exact forget_obsAlloc_gen hm e
  rw [hforget] at h
  exact h.trans (fixedPair_forget_pushforward hm hk0 hk1 hm0 hmn hkpos d)

end TwoPileIdealLeg

/-! ### The general two-pile ideal-leg collapse

The collapse is proved **generically** over three abstract kernels `R`, `C`, `E`
on a common type, using only the two algebraic hypotheses
`hrcr : (R ; C) ; R = E` and `helcr : E ; R = E`.  Keeping the induction
hypothesis-free means the composed kernels never capture the admissibility
hypotheses as explicit parameters (which would break higher-order `comp`).  The
two-pile instance is then obtained by supplying the concrete
`twoPileResetKernel` / `twoPileCutKernel` / `twoPileChainKernel` and proving the
two algebraic identities for them.

The ideal leg with `X` cuts is the flat kernel list `(R ; C) ; … ; R` with `X`
occurrences of `C` and `X + 1` of `R`, i.e. `idealLegList R C X`.  The collapse
theorem identifies its pushforward with `run E X`.
-/

/-- `compList` distributes over append (public, homogeneous-kernel version of the
private `PhysicalProtocol.compList_append'`). -/
theorem compList_append_gen {alpha : Type*} (xs ys : List (FiniteKernel alpha alpha)) :
    compList (xs ++ ys) = FiniteKernel.comp (compList xs) (compList ys) := by
  induction xs with
  | nil => simp [compList]
  | cons K xs ih =>
    show compList (K :: xs ++ ys) = _
    rw [List.cons_append, compList_cons, ih, ← FiniteKernel.comp_assoc]
    rfl

/-- The ideal two-pile leg with `n` cuts: `[R, C, R, C, …, R]`, `n` copies of `C`
and `n + 1` copies of `R`. -/
def idealLegList {alpha : Type*} (R C : FiniteKernel alpha alpha) :
    Nat -> List (FiniteKernel alpha alpha)
  | 0 => [R]
  | n + 1 => idealLegList R C n ++ [C, R]

/-- **Family-assembly connection.**  The `(j + 1)`-phase ideal family kernel
`twoPileInterleaveIdeal j ; pileIdealProtocol` (the `j` interleaved
`(idealPhase, cut)` pairs followed by the final ideal phase, exactly the ideal
side of `twoPileFamily_phases_tv_le`) is the flat ideal-leg kernel list
`compList (idealLegList (pileIdealProtocol) cut j)` — `j` cuts and `j + 1`
ideal phases.  Combined with the ideal-leg collapse (`twoPileIdealLeg_collapse`)
this routes the family's ideal side into `run E j`, and hence (via the
exchange-chain bridge) into `exchangeChainTV`. -/
theorem twoPileInterleaveIdeal_comp_protocol (N : Nat) (n : Fin 2 → Nat)
    (hsum : (∑ k, n k) = N) (t : Fin 2 → Nat)
    (cutK : FiniteKernel (Deck N) (Deck N)) (j : Nat) :
    FiniteKernel.comp (twoPileInterleaveIdeal N n hsum t cutK j)
      (pileIdealProtocol N 2 n hsum) =
    compList (idealLegList (pileIdealProtocol N 2 n hsum) cutK j) := by
  induction j with
  | zero =>
      rw [twoPileInterleaveIdeal_zero N n hsum t cutK]
      have h : idealLegList (pileIdealProtocol N 2 n hsum) cutK 0
          = [pileIdealProtocol N 2 n hsum] := rfl
      rw [h, compList_cons, compList_nil,
        FiniteKernel.comp_id_right, FiniteKernel.comp_id_left]
  | succ j ih =>
      calc FiniteKernel.comp (twoPileInterleaveIdeal N n hsum t cutK (j + 1))
            (pileIdealProtocol N 2 n hsum)
          = FiniteKernel.comp (twoPileInterleaveIdeal N n hsum t cutK j)
              (FiniteKernel.comp
                (FiniteKernel.comp (pileIdealProtocol N 2 n hsum) cutK)
                (pileIdealProtocol N 2 n hsum)) := by
            rw [twoPileInterleaveIdeal_succ N n hsum t cutK j,
              FiniteKernel.comp_assoc]
        _ = FiniteKernel.comp
              (FiniteKernel.comp (twoPileInterleaveIdeal N n hsum t cutK j)
                (pileIdealProtocol N 2 n hsum))
              (FiniteKernel.comp cutK (pileIdealProtocol N 2 n hsum)) := by
            rw [FiniteKernel.comp_assoc (pileIdealProtocol N 2 n hsum) cutK
                (pileIdealProtocol N 2 n hsum),
              ← FiniteKernel.comp_assoc (twoPileInterleaveIdeal N n hsum t cutK j)
                (pileIdealProtocol N 2 n hsum)
                (FiniteKernel.comp cutK (pileIdealProtocol N 2 n hsum))]
        _ = FiniteKernel.comp
              (compList (idealLegList (pileIdealProtocol N 2 n hsum) cutK j))
              (FiniteKernel.comp cutK (pileIdealProtocol N 2 n hsum)) := by
            rw [ih]
        _ = FiniteKernel.comp
              (compList (idealLegList (pileIdealProtocol N 2 n hsum) cutK j))
              (compList [cutK, pileIdealProtocol N 2 n hsum]) := by
            rw [show FiniteKernel.comp cutK (pileIdealProtocol N 2 n hsum) =
                compList [cutK, pileIdealProtocol N 2 n hsum] from by
              simp [compList]]
        _ = compList (idealLegList (pileIdealProtocol N 2 n hsum) cutK (j + 1)) := by
            rw [show idealLegList (pileIdealProtocol N 2 n hsum) cutK (j + 1) =
                idealLegList (pileIdealProtocol N 2 n hsum) cutK j ++
                  [cutK, pileIdealProtocol N 2 n hsum] from rfl,
              compList_append_gen]

section IdealLegCollapse

variable {alpha : Type*}
variable {R C E : FiniteKernel alpha alpha}

/-- `(mu ; R ; C ; R) = mu ; E`. -/
theorem apply_reset_cut_reset_gen (hrcr : FiniteKernel.comp (FiniteKernel.comp R C) R = E)
    (mu : Dist alpha) :
    FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply mu R) C) R =
      FiniteKernel.apply mu E := by
  calc
    _ = FiniteKernel.apply mu (FiniteKernel.comp (FiniteKernel.comp R C) R) := by
      rw [← FiniteKernel.apply_comp, ← FiniteKernel.apply_comp]
    _ = _ := by rw [hrcr]

/-- Idempotence of `E` under the reset: `(nu ; E) ; R = nu ; E`. -/
theorem apply_E_reset_gen (helcr : FiniteKernel.comp E R = E) (nu : Dist alpha) :
    FiniteKernel.apply (FiniteKernel.apply nu E) R = FiniteKernel.apply nu E := by
  rw [FiniteKernel.apply_comp, helcr]

/-- The peeling square at the chain kernel: `((nu ; E) ; C) ; R = nu ; E ; E`. -/
theorem apply_E_cut_reset_gen (hrcr : FiniteKernel.comp (FiniteKernel.comp R C) R = E)
    (helcr : FiniteKernel.comp E R = E) (nu : Dist alpha) :
    FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply nu E) C) R =
      FiniteKernel.apply (FiniteKernel.apply nu E) E := by
  have h : FiniteKernel.apply (FiniteKernel.apply nu E) R = FiniteKernel.apply nu E :=
    apply_E_reset_gen helcr nu
  calc
    _ = FiniteKernel.apply (FiniteKernel.apply
          (FiniteKernel.apply (FiniteKernel.apply nu E) R) C) R := by rw [h]
    _ = _ := apply_reset_cut_reset_gen hrcr (FiniteKernel.apply nu E)

/-- `((nu ; E) ; (C ; R)) = nu ; E ; E`. -/
theorem crE_gen (hrcr : FiniteKernel.comp (FiniteKernel.comp R C) R = E)
    (helcr : FiniteKernel.comp E R = E) (nu : Dist alpha) :
    FiniteKernel.apply (FiniteKernel.apply nu E) (FiniteKernel.comp C R) =
      FiniteKernel.apply (FiniteKernel.apply nu E) E := by
  rw [← FiniteKernel.apply_comp]
  exact apply_E_cut_reset_gen hrcr helcr nu

/-- **The general ideal-leg collapse.** The ideal leg with `n` cuts pushforwards
to `run E n`. -/
theorem idealLeg_collapse_gen (hrcr : FiniteKernel.comp (FiniteKernel.comp R C) R = E)
    (helcr : FiniteKernel.comp E R = E) (n : Nat) (mu : Dist alpha) :
    FiniteKernel.apply mu (compList (idealLegList R C (n + 1))) =
      FiniteKernel.run E (n + 1) mu := by
  induction n with
  | zero =>
    have h1 : idealLegList R C 1 = [R, C, R] := by simp [idealLegList]
    have hcr3 : compList [R, C, R] = E := by
      have h : compList [R, C, R] = FiniteKernel.comp R (FiniteKernel.comp C R) := by
        simp [compList, compList_nil, FiniteKernel.comp_id_right]
      rw [h, ← FiniteKernel.comp_assoc, hrcr]
    rw [h1, hcr3]
    simp [FiniteKernel.run_succ_add]
  | succ n ih =>
    have hleg : idealLegList R C (n + 2) = idealLegList R C (n + 1) ++ [C, R] := by
      simp [idealLegList]
    have hCR : compList [C, R] = FiniteKernel.comp C R := by
      simp [compList, compList_nil, FiniteKernel.comp_id_right]
    have hnu : FiniteKernel.run E (n + 1) mu =
        FiniteKernel.apply (FiniteKernel.run E n mu) E :=
      FiniteKernel.run_succ_add n E mu
    rw [hleg, compList_append_gen, hCR, ← FiniteKernel.apply_comp, ih, hnu,
      crE_gen hrcr helcr (FiniteKernel.run E n mu)]
    rw [show FiniteKernel.run E (n + 2) mu =
        FiniteKernel.apply (FiniteKernel.run E (n + 1) mu) E from
        FiniteKernel.run_succ_add (n + 1) E mu, hnu]

end IdealLegCollapse

/-- Two admissibility proofs for the same `(N, m, k)` give the same membership
kernel: the `subsetExchangeKernel` body only reads `N`, `m`, `k` and the two
Finsets, so the `ExchangeAdmissible` proof fields are irrelevant. -/
theorem subsetExchangeMembershipKernel_congr (N m k : Nat) (hm0 : 0 < m) (hmn : m < N)
    (hkpos : 0 < k) {hkA hkB : k ≤ min m (N - m)} :
    subsetExchangeMembershipKernel (exchangeAdm N m k hm0 hmn hkpos hkA) =
      subsetExchangeMembershipKernel (exchangeAdm N m k hm0 hmn hkpos hkB) := by
  funext j
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro S
  rfl

/-- Ideal two-pile reset at the canonical split proof. -/
noncomputable def twoPileResetKernel (N m : Nat) (hmn : m < N) :
    FiniteKernel (Deck N) (Deck N) :=
  sourceIdealResetKernel (twoPilePartition N m)
    (twoPilePartition_isPartition N m (Nat.le_of_lt hmn))

/-- Membership read-back at the canonical split proof. -/
noncomputable def twoPileDetMembership (N m : Nat) (hmn : m < N) :
    FiniteKernel (Deck N) (Membership N m) :=
  FiniteKernel.deterministic (membership N m (Nat.le_of_lt hmn))

/-- Local lift at the canonical split proof. -/
noncomputable def twoPileLocalLift (N m : Nat) (hmn : m < N) :
    FiniteKernel (Membership N m) (Deck N) :=
  localLift N m (Nat.le_of_lt hmn)

/-- Contiguous cut at the canonical split proof. -/
noncomputable def twoPileCutKernel (N m k : Nat) (hmn : m < N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    FiniteKernel (Deck N) (Deck N) :=
  FiniteKernel.deterministic (fixedCutDeck (Nat.le_of_lt hmn) hk0 hk1)

/-- Perfect-local `k`-exchange on memberships. -/
noncomputable def twoPileExchangeKernel (N m k : Nat) (hm0 : 0 < m) (hmn : m < N)
    (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    FiniteKernel (Membership N m) (Membership N m) :=
  subsetExchangeMembershipKernel (exchangeAdm N m k hm0 hmn hkpos (by omega))

/-- The composed exchange-chain kernel `E = D ; K ; L`, definitionally
`rawExchange (exchangeAdm N m k hm0 hmn hkpos _)`. -/
noncomputable def twoPileChainKernel (N m k : Nat) (hm0 : 0 < m) (hmn : m < N)
    (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m) : FiniteKernel (Deck N) (Deck N) :=
  FiniteKernel.comp
    (FiniteKernel.comp (twoPileDetMembership N m hmn)
      (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1))
    (twoPileLocalLift N m hmn)

/-- **The two-pile chain kernel is the deck-level physical `k`-exchange.**
`twoPileChainKernel N m k … = rawExchange (exchangeAdm N m k …)`: the composed
kernel `D ; K ; L` (membership read-back, perfect-local `k`-exchange, local
lift) is exactly the generic physical exchange `rawExchange`, whose body is the
same three-fold composition (A3KernelLaw).  This is the kernel identity that
routes the ideal-leg collapse's `run E (n+1)` into the certified exchange-chain
bridge `two_pile_physical_exchange_chain_tv_eq_exchangeChainTV`. -/
theorem twoPileChainKernel_eq_rawExchange (N m k : Nat) (hm0 : 0 < m) (hmn : m < N)
    (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (hkmin : k ≤ min m (N - m)) :
    twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1 =
      rawExchange (exchangeAdm N m k hm0 hmn hkpos hkmin) := by
  have hK : twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1 =
      subsetExchangeMembershipKernel (exchangeAdm N m k hm0 hmn hkpos hkmin) := by
    unfold twoPileExchangeKernel
    exact subsetExchangeMembershipKernel_congr N m k hm0 hmn hkpos
  have hrw : rawExchange (exchangeAdm N m k hm0 hmn hkpos hkmin) =
      FiniteKernel.comp
        (FiniteKernel.comp
          (FiniteKernel.deterministic (membership N m (Nat.le_of_lt hmn)))
          (subsetExchangeMembershipKernel (exchangeAdm N m k hm0 hmn hkpos hkmin)))
        (localLift N m (Nat.le_of_lt hmn)) := by
    simp [rawExchange]
  have hL : twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1 =
      FiniteKernel.comp
        (FiniteKernel.comp
          (FiniteKernel.deterministic (membership N m (Nat.le_of_lt hmn)))
          (subsetExchangeMembershipKernel (exchangeAdm N m k hm0 hmn hkpos hkmin)))
        (localLift N m (Nat.le_of_lt hmn)) := by
    unfold twoPileChainKernel twoPileDetMembership twoPileLocalLift
    rw [hK]
    rfl
  exact hL.trans hrw.symm

/-- **Reset-collapse kernel algebra.**  For kernels `A : X → Y`, `B : Y → Y`,
`C : Y → X` with `C ; A = identity` (the local lift followed by the membership
read-back is the identity), the composite `(A ; B ; C) ; (A ; C)` collapses to
`A ; B ; C`:
`comp (comp (comp A B) C) (comp A C) = comp (comp A B) C`.  This is the algebra
behind `exchangeThenLocalReset … (rawExchange p) = rawExchange p` — the trailing
`localReset` is absorbed because `rawExchange` already ends in the local lift. -/
theorem exchange_reset_collapse {X Y : Type*} (A : FiniteKernel X Y)
    (B : FiniteKernel Y Y) (C : FiniteKernel Y X)
    (h : FiniteKernel.comp C A = FiniteKernel.identity) :
    FiniteKernel.comp (FiniteKernel.comp (FiniteKernel.comp A B) C)
      (FiniteKernel.comp A C) =
    FiniteKernel.comp (FiniteKernel.comp A B) C := by
  calc FiniteKernel.comp (FiniteKernel.comp (FiniteKernel.comp A B) C)
        (FiniteKernel.comp A C)
      = FiniteKernel.comp (FiniteKernel.comp A B)
          (FiniteKernel.comp C (FiniteKernel.comp A C)) :=
        FiniteKernel.comp_assoc (FiniteKernel.comp A B) C (FiniteKernel.comp A C)
    _ = FiniteKernel.comp (FiniteKernel.comp A B)
          (FiniteKernel.comp (FiniteKernel.comp C A) C) := by
        rw [(FiniteKernel.comp_assoc C A C).symm]
    _ = FiniteKernel.comp (FiniteKernel.comp A B)
          (FiniteKernel.comp FiniteKernel.identity C) := by rw [h]
    _ = FiniteKernel.comp (FiniteKernel.comp A B) C := by
        rw [FiniteKernel.comp_id_left]

/-- **Bridge-kernel corollary.**  The two-pile chain kernel `E = twoPileChainKernel`
is a fixed point of the exchange bridge's per-step map: appending the trailing
`localReset` after `E` changes nothing, because `E` already ends in the local lift
and `localLift ; membership-read-back = identity`.  Concretely
`exchangeThenLocalReset (membership) (localLift) (twoPileChainKernel …) = twoPileChainKernel …`,
which (via `twoPileChainKernel_eq_rawExchange`) is exactly
`exchangeThenLocalReset (membership) (localLift) (rawExchange p) = rawExchange p`.
This is what routes the ideal-leg collapse's `run E (n+1)` into the exchange-chain
bridge at the same kernel. -/
theorem twoPile_exchangeThenLocalReset_chainKernel (N m k : Nat) (hm0 : 0 < m) (hmn : m < N)
    (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    PhysicalExchangeReduction.exchangeThenLocalReset
      (membership N m (Nat.le_of_lt hmn)) (localLift N m (Nat.le_of_lt hmn))
      (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) =
    twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1 := by
  have hcollapse := exchange_reset_collapse
    (twoPileDetMembership N m hmn)
    (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1)
    (twoPileLocalLift N m hmn)
    (localLift_preserves_membership N m (Nat.le_of_lt hmn))
  show FiniteKernel.comp
      (FiniteKernel.comp
        (FiniteKernel.comp (twoPileDetMembership N m hmn)
          (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1))
        (twoPileLocalLift N m hmn))
      (FiniteKernel.comp (twoPileDetMembership N m hmn) (twoPileLocalLift N m hmn)) =
    FiniteKernel.comp
      (FiniteKernel.comp (twoPileDetMembership N m hmn)
        (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1))
      (twoPileLocalLift N m hmn)
  exact hcollapse

/-- **Bridge-kernel corollary, rawExchange form.**  Restating
`twoPile_exchangeThenLocalReset_chainKernel` in terms of `rawExchange (exchangeAdm …)`
(the kernel the exchange-chain bridge actually runs): the trailing `localReset` is
absorbed, so the bridge's per-step map is the identity on `rawExchange`. -/
theorem twoPile_exchangeThenLocalReset_rawExchange (N m k : Nat) (hm0 : 0 < m)
    (hmn : m < N) (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (hkmin : k ≤ min m (N - m)) :
    PhysicalExchangeReduction.exchangeThenLocalReset
      (membership N m (Nat.le_of_lt hmn)) (localLift N m (Nat.le_of_lt hmn))
      (rawExchange (exchangeAdm N m k hm0 hmn hkpos hkmin)) =
    rawExchange (exchangeAdm N m k hm0 hmn hkpos hkmin) := by
  rw [(twoPileChainKernel_eq_rawExchange N m k hm0 hmn hkpos hk0 hk1 hkmin).symm]
  exact twoPile_exchangeThenLocalReset_chainKernel N m k hm0 hmn hkpos hk0 hk1

section TwoPileIdealLegInstance

variable {N m k : Nat}

/-- The ideal reset is the membership read-back followed by the local lift. -/
theorem twoPileResetKernel_eq_D_L (hmn : m < N) :
    twoPileResetKernel N m hmn =
      FiniteKernel.comp (twoPileDetMembership N m hmn) (twoPileLocalLift N m hmn) :=
  resetP_twoPile_eq_D_L (Nat.le_of_lt hmn)

/-- The local lift followed by the membership read-back is the identity. -/
theorem twoPileLocalLift_comp_D (hmn : m < N) :
    FiniteKernel.comp (twoPileLocalLift N m hmn) (twoPileDetMembership N m hmn) =
      FiniteKernel.identity :=
  localLift_preserves_membership N m (Nat.le_of_lt hmn)

/-- **The membership-level square, folded.** `(R ; C) ; D = D ; K`. -/
theorem twoPile_square (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    FiniteKernel.comp
      (FiniteKernel.comp (twoPileResetKernel N m hmn) (twoPileCutKernel N m k hmn hk0 hk1))
      (twoPileDetMembership N m hmn) =
      FiniteKernel.comp (twoPileDetMembership N m hmn)
        (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1) := by
  have hfold : FiniteKernel.comp (twoPileDetMembership N m hmn)
      (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1) =
      fun d => twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1
        (membership N m (Nat.le_of_lt hmn) d) := by
    funext d
    show FiniteKernel.apply (twoPileDetMembership N m hmn d)
        (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1) =
        twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1
          (membership N m (Nat.le_of_lt hmn) d)
    rw [show twoPileDetMembership N m hmn d =
        Dist.pointMass (membership N m (Nat.le_of_lt hmn) d) from rfl]
    rw [FiniteKernel.apply_pointMass]
  rw [hfold]
  exact resetP_cut_D_eq_D_K (Nat.le_of_lt hmn) hk0 hk1 hm0 hmn hkpos

/-- **The peeling square.** `(R ; C) ; R = E`. -/
theorem twoPile_rcr (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    FiniteKernel.comp
      (FiniteKernel.comp (twoPileResetKernel N m hmn) (twoPileCutKernel N m k hmn hk0 hk1))
      (twoPileResetKernel N m hmn) =
      twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1 := by
  have hstep :
      FiniteKernel.comp
        (FiniteKernel.comp (twoPileResetKernel N m hmn) (twoPileCutKernel N m k hmn hk0 hk1))
        (twoPileResetKernel N m hmn) =
      FiniteKernel.comp
        (FiniteKernel.comp (twoPileResetKernel N m hmn) (twoPileCutKernel N m k hmn hk0 hk1))
        (FiniteKernel.comp (twoPileDetMembership N m hmn) (twoPileLocalLift N m hmn)) :=
    congrArg _ (twoPileResetKernel_eq_D_L hmn)
  calc
    FiniteKernel.comp
      (FiniteKernel.comp (twoPileResetKernel N m hmn) (twoPileCutKernel N m k hmn hk0 hk1))
      (twoPileResetKernel N m hmn)
      = FiniteKernel.comp
        (FiniteKernel.comp (twoPileResetKernel N m hmn) (twoPileCutKernel N m k hmn hk0 hk1))
        (FiniteKernel.comp (twoPileDetMembership N m hmn) (twoPileLocalLift N m hmn)) := hstep
    _ = FiniteKernel.comp
          (FiniteKernel.comp
            (FiniteKernel.comp (twoPileResetKernel N m hmn)
              (twoPileCutKernel N m k hmn hk0 hk1))
            (twoPileDetMembership N m hmn))
          (twoPileLocalLift N m hmn) := by rw [← FiniteKernel.comp_assoc]
    _ = FiniteKernel.comp
          (FiniteKernel.comp (twoPileDetMembership N m hmn)
            (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1))
          (twoPileLocalLift N m hmn) := by
          rw [twoPile_square hm0 hmn hkpos hk0 hk1]
    _ = twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1 := rfl

/-- **Idempotence under reset.** `E ; R = E`. -/
theorem twoPile_elcr (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    FiniteKernel.comp (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1)
      (twoPileResetKernel N m hmn) =
      twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1 := by
  have hLD : FiniteKernel.comp (twoPileLocalLift N m hmn) (twoPileDetMembership N m hmn) =
      FiniteKernel.identity := twoPileLocalLift_comp_D hmn
  rw [twoPileResetKernel_eq_D_L hmn]
  show FiniteKernel.comp
    (FiniteKernel.comp (FiniteKernel.comp (twoPileDetMembership N m hmn)
      (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1)) (twoPileLocalLift N m hmn))
    (FiniteKernel.comp (twoPileDetMembership N m hmn) (twoPileLocalLift N m hmn)) =
    twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1
  rw [FiniteKernel.comp_assoc]
  rw [show FiniteKernel.comp (twoPileLocalLift N m hmn)
      (FiniteKernel.comp (twoPileDetMembership N m hmn) (twoPileLocalLift N m hmn)) =
      FiniteKernel.comp
        (FiniteKernel.comp (twoPileLocalLift N m hmn) (twoPileDetMembership N m hmn))
        (twoPileLocalLift N m hmn) from
      (FiniteKernel.comp_assoc (twoPileLocalLift N m hmn) (twoPileDetMembership N m hmn)
        (twoPileLocalLift N m hmn)).symm]
  rw [hLD, FiniteKernel.comp_id_left]
  rfl

/-- **The two-pile ideal-leg collapse.** The ideal leg with `n` cuts on a deck of
size `N` split `(m, N - m)` with `k`-exchange pushforwards to `run E (n + 1)`,
where `E` is the certified exchange-chain kernel. -/
theorem twoPileIdealLeg_collapse (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) (n : Nat) (mu : Dist (Deck N)) :
    FiniteKernel.apply mu (compList (idealLegList (twoPileResetKernel N m hmn)
        (twoPileCutKernel N m k hmn hk0 hk1) (n + 1))) =
      FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) (n + 1) mu :=
  idealLeg_collapse_gen (twoPile_rcr hm0 hmn hkpos hk0 hk1)
    (twoPile_elcr hm0 hmn hkpos hk0 hk1) n mu

section IdealLegIdentity

/-- `pileIdealProtocol` is congruent in the capacity function and its sum proof. -/
theorem pileIdealProtocol_congr (p : Nat) (n n' : Fin p → Nat)
    (h : n = n') (hs : (∑ i, n i) = N) (hs' : (∑ i, n' i) = N) :
    pileIdealProtocol N p n hs = pileIdealProtocol N p n' hs' := by
  subst n'
  rfl

/-- **Ideal-leg identity at the two-pile split.** When the family capacity
function is the two-pile capacity `n = (m, N - m)`, the sequential ideal
protocol `pileIdealProtocol` equals the ideal two-pile reset kernel
`twoPileResetKernel`. -/
theorem pileIdealProtocol_twoPile_eq_reset (hmn : m < N)
    (n : Fin 2 → Nat) (hsum : (∑ k, n k) = N)
    (hn : n = (fun i : Fin 2 => if i = 0 then m else N - m)) :
    pileIdealProtocol N 2 n hsum = twoPileResetKernel N m hmn := by
  calc
    pileIdealProtocol N 2 n hsum
      = pileIdealProtocol N 2 (fun i : Fin 2 => if i = 0 then m else N - m)
          (twoPilePartition_sum N m (Nat.le_of_lt hmn)) :=
        pileIdealProtocol_congr 2 n _ hn hsum (twoPilePartition_sum N m (Nat.le_of_lt hmn))
    _ = twoPileResetKernel N m hmn := by
        rw [pileIdealProtocol_eq_reset]
        rfl

/-- **Family ideal side = exchange-chain run.** At the two-pile split with the
block-swap cut, the `(j + 2)`-phase ideal family kernel — `j + 1` interleaved
`(idealPhase, cut)` pairs followed by the final ideal phase, exactly the ideal
side of `twoPileFamily_phases_tv_le` at interleaving count `j + 1` — applied to
`μ` is the `j + 1`-step exchange-chain run `run E (j + 1)` from `μ`. -/
theorem twoPileFamily_ideal_side_eq_run (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) (j : Nat) (t : Fin 2 → Nat)
    (μ : Dist (Deck N)) :
    FiniteKernel.apply
      (FiniteKernel.apply μ
        (twoPileInterleaveIdeal N (fun i : Fin 2 => if i = 0 then m else N - m)
          (twoPilePartition_sum N m (Nat.le_of_lt hmn)) t
          (twoPileCutKernel N m k hmn hk0 hk1) (j + 1)))
      (pileIdealProtocol N 2 (fun i : Fin 2 => if i = 0 then m else N - m)
        (twoPilePartition_sum N m (Nat.le_of_lt hmn))) =
    FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) (j + 1) μ := by
  have hid : pileIdealProtocol N 2 (fun i : Fin 2 => if i = 0 then m else N - m)
      (twoPilePartition_sum N m (Nat.le_of_lt hmn)) = twoPileResetKernel N m hmn :=
    pileIdealProtocol_twoPile_eq_reset hmn
      (fun i : Fin 2 => if i = 0 then m else N - m)
      (twoPilePartition_sum N m (Nat.le_of_lt hmn)) rfl
  rw [FiniteKernel.apply_comp,
    twoPileInterleaveIdeal_comp_protocol N (fun i : Fin 2 => if i = 0 then m else N - m)
      (twoPilePartition_sum N m (Nat.le_of_lt hmn)) t
      (twoPileCutKernel N m k hmn hk0 hk1) (j + 1),
    hid]
  exact twoPileIdealLeg_collapse hm0 hmn hkpos hk0 hk1 j μ

/-- **Start-independence core (marginal form).**  One step of the chain kernel
`E = D ; K ; L` factors as `L ; K ; D`, so `run E 1 μ` depends on `μ` only
through its membership pushforward `μ.map D`.  Hence for any `Y`, two start laws
with the same membership pushforward have the same `run E (Y + 1)`: the base
case `Y = 0` is the factorization, and the inductive step pushes the equality
through one more application.  This is the structural core of the two-pile
start-gap collapse — any two starts whose left-pile membership read-back agrees
produce the same exchange-chain law. -/
theorem twoPileChain_run_marginal (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) (Y : Nat)
    (μ1 μ2 : Dist (Deck N))
    (hD : FiniteKernel.apply μ1 (twoPileDetMembership N m hmn) =
        FiniteKernel.apply μ2 (twoPileDetMembership N m hmn)) :
    FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) (Y + 1) μ1 =
      FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) (Y + 1) μ2 := by
  induction Y with
  | zero =>
      have hE : ∀ μ : Dist (Deck N),
          FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) 1 μ =
            FiniteKernel.apply
              (FiniteKernel.apply
                (FiniteKernel.apply μ (twoPileDetMembership N m hmn))
                (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1))
              (twoPileLocalLift N m hmn) := by
        intro μ
        have hr : FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) 1 μ =
            FiniteKernel.apply μ (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) := by
          rw [show FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) 1 μ =
              FiniteKernel.apply
                (FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) 0 μ)
                (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1)
              from FiniteKernel.run_succ_add 0 _ _,
            show FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) 0 μ = μ
              from rfl]
        rw [hr]
        show FiniteKernel.apply μ (FiniteKernel.comp
            (FiniteKernel.comp (twoPileDetMembership N m hmn)
              (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1))
            (twoPileLocalLift N m hmn)) =
          FiniteKernel.apply
            (FiniteKernel.apply
              (FiniteKernel.apply μ (twoPileDetMembership N m hmn))
              (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1))
            (twoPileLocalLift N m hmn)
        rw [← FiniteKernel.apply_comp, ← FiniteKernel.apply_comp]
      rw [hE μ1, hE μ2, hD]
  | succ Y ih =>
      have h1 := FiniteKernel.run_succ_add (Y + 1)
        (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) μ1
      have h2 := FiniteKernel.run_succ_add (Y + 1)
        (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) μ2
      rw [h1, h2, ih]

end IdealLegIdentity

section StartIndependence

/-- **Membership read-back of a point mass.**  `D` sends `pointMass d` to the
point mass on the membership `membership d`. -/
theorem twoPileDetMembership_pointMass (hmn : m < N) (d : Deck N) :
    FiniteKernel.apply (Dist.pointMass d) (twoPileDetMembership N m hmn) =
      Dist.pointMass (membership N m (Nat.le_of_lt hmn) d) := by
  have h1 : FiniteKernel.apply (Dist.pointMass d) (twoPileDetMembership N m hmn) =
      twoPileDetMembership N m hmn d :=
    FiniteKernel.apply_pointMass d (twoPileDetMembership N m hmn)
  have h2 : twoPileDetMembership N m hmn d =
      Dist.pointMass (membership N m (Nat.le_of_lt hmn) d) := rfl
  exact h1.trans h2

/-- **`L ; D` collapses.**  Applying the local lift and then reading the
membership back is the identity on membership distributions
(`twoPileLocalLift_comp_D`). -/
theorem twoPile_apply_L_then_D (hmn : m < N) (μ : Dist (Membership N m)) :
    FiniteKernel.apply (FiniteKernel.apply μ (twoPileLocalLift N m hmn))
      (twoPileDetMembership N m hmn) = μ := by
  rw [FiniteKernel.apply_comp, twoPileLocalLift_comp_D hmn, FiniteKernel.apply_id_left]

/-- **One step of `E` from any deck distribution.**  `E = D ; K ; L`, so
`apply μ E = apply (apply (apply μ D) K) L`. -/
theorem twoPile_apply_chainKernel (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) (μ : Dist (Deck N)) :
    FiniteKernel.apply μ (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) =
      FiniteKernel.apply
        (FiniteKernel.apply
          (FiniteKernel.apply μ (twoPileDetMembership N m hmn))
          (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1))
        (twoPileLocalLift N m hmn) := by
  show FiniteKernel.apply μ (FiniteKernel.comp
      (FiniteKernel.comp (twoPileDetMembership N m hmn)
        (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1))
      (twoPileLocalLift N m hmn)) =
    FiniteKernel.apply
      (FiniteKernel.apply
        (FiniteKernel.apply μ (twoPileDetMembership N m hmn))
        (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1))
      (twoPileLocalLift N m hmn)
  rw [← FiniteKernel.apply_comp, ← FiniteKernel.apply_comp]

/-- **Chain unrolling.**  One step of `E = D ; K ; L` from a point mass reads the
membership and ends in the local lift, and every intermediate `D ; L` pair
collapses by `localLift ; membership-read-back = identity`
(`twoPileLocalLift_comp_D`).  Hence `j + 1` steps from `pointMass d` are exactly
the local lift of `j + 1` exchange-kernel steps from the membership
`membership d`:

`run E (j+1) (pointMass d) = apply (run K (j+1) (pointMass (membership d))) L`.

This is the bridge that reduces the **deck-level** exchange-chain TV to the
**membership-level** TV: combined with `fiberLaw_apply_tv_eq_marginal_tv`
(`L = fiberLaw membership`), it gives

`TV(run E (j+1) (pointMass d) → uniform) = TV(run K (j+1) (pointMass (membership d)) → marginalLaw)`,

so the deck-level start-gap question collapses to the membership-level one. -/
theorem twoPileChain_run_unroll (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) (j : Nat) (d : Deck N) :
    FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass d) =
      FiniteKernel.apply
        (FiniteKernel.run (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1) (j + 1)
          (Dist.pointMass (membership N m (Nat.le_of_lt hmn) d)))
        (twoPileLocalLift N m hmn) := by
  induction j with
  | zero =>
      -- run E (0+1) (pointMass d) = apply (run K (0+1) μ₀) L
      have h0 : FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) 0
          (Dist.pointMass d) = Dist.pointMass d := rfl
      rw [FiniteKernel.run_succ_add 0
          (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) (Dist.pointMass d),
        h0, twoPile_apply_chainKernel hm0 hmn hkpos hk0 hk1,
        twoPileDetMembership_pointMass hmn d,
        FiniteKernel.run_succ_add 0
          (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1)
          (Dist.pointMass (membership N m (Nat.le_of_lt hmn) d))]
      rfl
  | succ j ih =>
      -- run E (j+1+1) (pointMass d) = apply (run K (j+1+1) μ₀) L
      rw [FiniteKernel.run_succ_add (j + 1)
          (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) (Dist.pointMass d),
        ih, twoPile_apply_chainKernel hm0 hmn hkpos hk0 hk1,
        twoPile_apply_L_then_D hmn,
        FiniteKernel.run_succ_add (j + 1)
          (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1)
          (Dist.pointMass (membership N m (Nat.le_of_lt hmn) d))]

/-- **Deck-level TV = membership-level TV.**  The chain unrolling plus the
fiber-lift TV invariance (`fiberLaw_apply_tv_eq_marginal_tv`, since
`twoPileLocalLift = fiberLaw (membership …)`) reduce the deck-level exchange
TV — the chain run from `pointMass d` compared to the uniform deck law — to
the membership-level TV of the exchange chain from the membership point mass
compared to the marginal (uniform-over-subsets) law:

`TV(run E (j+1) (pointMass d) → uniform) =
 TV(run K (j+1) (pointMass (membership d)) → marginalLaw)`.

This is the bridge that makes the deck-level start-gap question collapse to
the membership-level one, where `K`-equivariance makes it constant over the
size-`m` subset. -/
theorem twoPileChain_run_unroll_tv (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) (j : Nat) (d : Deck N) :
    Dist.tv
      (FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass d))
      (GSR.uniformDist (Deck N)) =
    Dist.tv
      (FiniteKernel.run (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass (membership N m (Nat.le_of_lt hmn) d)))
      (FiberDisintegration.marginalLaw (membership N m (Nat.le_of_lt hmn))) := by
  rw [twoPileChain_run_unroll hm0 hmn hkpos hk0 hk1 j d]
  have hL : twoPileLocalLift N m hmn =
      FiberDisintegration.fiberLaw (membership N m (Nat.le_of_lt hmn))
        (membership_surjective N m (Nat.le_of_lt hmn)) := rfl
  rw [hL]
  exact FiberDisintegration.fiberLaw_apply_tv_eq_marginal_tv
    (membership N m (Nat.le_of_lt hmn))
    (membership_surjective N m (Nat.le_of_lt hmn))
    (FiniteKernel.run (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1) (j + 1)
      (Dist.pointMass (membership N m (Nat.le_of_lt hmn) d)))

/-- **Row mass of the exchange kernel.**  The mass of `twoPileExchangeKernel` at
a target membership is the T3 subset-exchange kernel value on the underlying
`Finset`s, with the ambient `hk0`/`hk1` proofs.  The `exchangeAdm` carried inside
the kernel has its own `by omega` proof fields; since `subsetExchangeKernel`'s
body is an `ite` on the four cardinality conditions and never reads the proof
arguments, unfolding makes the two sets of proofs irrelevant and the values agree. -/
theorem twoPileExchangeKernel_mass (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) (S T : Membership N m) :
    Dist.mass (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1 S) T =
      subsetExchangeKernel N m k (Nat.le_of_lt hmn) hk0 hk1 S.1 T.1 := by
  simp only [twoPileExchangeKernel, subsetExchangeMembershipKernel, Dist.mass_ofFun,
    exchangeAdm_N, exchangeAdm_m, exchangeAdm_k, subsetExchangeKernel]
  rfl

/-- **Row equivariance of the exchange kernel.**  The perfect-local `k`-exchange
kernel commutes with the card-relabeling action on `Membership N m`: relabelling
the input pile by `σ` and then exchanging gives the same law as exchanging and
then relabelling the output by `σ`.  This lifts the pointwise T4 equivariance
`subsetExchangeKernel_equivariant` to the row-distribution level. -/
theorem twoPileExchangeKernel_perm_row_equivariant (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) (σ : Equiv.Perm (Fin N)) (S : Membership N m) :
    twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1 (membershipPermEquiv N m σ S) =
      (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1 S).map
        (membershipPermEquiv N m σ) := by
  apply (Convexity.StdSimplex.weights_inj
    (f := twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1
      (membershipPermEquiv N m σ S))
    (g := (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1 S).map
      (membershipPermEquiv N m σ))).mp
  apply Finsupp.ext
  intro T
  rw [← Dist.mass, ← Dist.mass]
  -- RHS: an equiv pushforward reads the source at `σ⁻¹`.
  have hmap : Dist.mass
      ((twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1 S).map
        (membershipPermEquiv N m σ)) T
      = Dist.mass (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1 S)
        ((membershipPermEquiv N m σ).symm T) := by
    dsimp only [Dist.mass, Convexity.StdSimplex.map]
    rw [Finsupp.mapDomain_equiv_apply]
  rw [hmap]
  rw [twoPileExchangeKernel_mass hm0 hmn hkpos hk0 hk1,
    twoPileExchangeKernel_mass hm0 hmn hkpos hk0 hk1]
  -- Projections of the relabelling action (the pre-existing `SignedPairEigenfunction`
  -- equivalence; its `symm` is the `σ⁻¹`-action by construction).
  have hp1 : (membershipPermEquiv N m σ S).1 = S.1.image σ :=
    membershipPermEquiv_toFun_val N m σ S
  have hp2 : ((membershipPermEquiv N m σ).symm T).1 = T.1.image σ.symm := rfl
  rw [hp1, hp2]
  -- Core: T4 equivariance with the target re-indexed by `σ⁻¹`.
  have h2 := subsetExchangeKernel_equivariant N m k (Nat.le_of_lt hmn) hk0 hk1 σ
    S.1 (T.1.image σ.symm)
  have h3 : (T.1.image σ.symm).image σ = T.1 := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, hzy⟩, hxy⟩
      have hxz : x = z := by rw [← hxy, ← hzy]; exact σ.apply_symm_apply z
      rw [hxz]; exact hz
    · rintro hx
      exact ⟨σ.symm x, ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩
  rw [h3] at h2
  exact h2

/-- **Mapping a join by an element map.**  For a distribution of distributions and
a function on the element type, relabelling each row and then joining equals
joining and then relabelling: both sides are the `g`-image of the joined law,
because `map` is linear (an affine pushforward) and `join` is the convex
combination of the rows.  This is the public form of the monad interchange law
(Mathlib proves it privately as `StdSimplex.map_join`). -/
theorem map_dist_join {β γ : Type*} (nu : Dist (Dist β)) (g : β → γ) :
    (nu.join).map g = (nu.map (fun d => d.map g)).join := by
  ext1
  simp [Finsupp.mapDomain, add_smul, Finsupp.sum_sum_index, Finsupp.sum_smul_index,
    Finsupp.smul_sum]

/-- **Kernel application commutes with a card-relabeling pushforward.**  For the
exchange kernel and a deck permutation `σ` acting on memberships, applying the
kernel to a membership distribution `μ` and then pushing the result forward by `σ`
is the same as pushing each kernel row forward by `σ` and then applying to `μ`.
This is the `join`/`map` commutation `map_dist_join` together with `map_map`,
specialised to the exchange kernel. -/
theorem twoPile_apply_map_perm (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) (σ : Equiv.Perm (Fin N))
    (μ : Dist (Membership N m)) :
    (FiniteKernel.apply μ (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1)).map
        (membershipPermEquiv N m σ) =
      FiniteKernel.apply μ
        (fun S => (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1 S).map
          (membershipPermEquiv N m σ)) := by
  show ((μ.map (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1)).join).map
      (membershipPermEquiv N m σ) =
    (μ.map (fun S => (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1 S).map
      (membershipPermEquiv N m σ))).join
  rw [map_dist_join, Convexity.StdSimplex.map_map]

/-- **Run equivariance under card relabelling.**  Iterating the exchange kernel
`n` times from the relabelled membership `σ(S)` is the same as iterating from
`S` and then relabelling the outcome by `σ`:

`run K n (pointMass (σ·S)) = (run K n (pointMass S)).map σ`.

Proved by induction on `n`: the base case is the point-mass pushforward
`map_single`, and the step pushes the equality through one more kernel
application using `apply_map_kernel`, the row equivariance
`twoPileExchangeKernel_perm_row_equivariant`, and the `apply`/`map` commutation
`twoPile_apply_map_perm`.  This is the equivariance half of the membership
start-independence: the whole `n`-step chain law commutes with the card
relabeling action. -/
theorem twoPileExchangeKernel_run_perm (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) (σ : Equiv.Perm (Fin N)) (S : Membership N m) :
    ∀ n : Nat,
      FiniteKernel.run (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1) n
          (Dist.pointMass (membershipPermEquiv N m σ S)) =
        (FiniteKernel.run (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1) n
          (Dist.pointMass S)).map (membershipPermEquiv N m σ) := by
  intro n
  induction n with
  | zero =>
      show Dist.pointMass (membershipPermEquiv N m σ S) =
        (Dist.pointMass S).map (membershipPermEquiv N m σ)
      simp [Dist.pointMass, Convexity.StdSimplex.map_single]
  | succ n ih =>
      conv_lhs => rw [FiniteKernel.run_succ]
      rw [ih, GSR.apply_map_kernel]
      have hfun : (fun T => twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1
            (membershipPermEquiv N m σ T)) =
          (fun T => (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1 T).map
            (membershipPermEquiv N m σ)) := by
        funext T
        exact twoPileExchangeKernel_perm_row_equivariant hm0 hmn hkpos hk0 hk1 σ T
      rw [hfun, ← twoPile_apply_map_perm hm0 hmn hkpos hk0 hk1 σ]
      conv_lhs => rw [← FiniteKernel.run_succ]

/-- **Deck relabelling as a deck equivalence.**  Left-composition by the card
permutation `σ`: `τ(d)(p) = σ (d p)`, i.e. `τ d = d.trans σ`, with inverse
`d ↦ d.trans σ⁻¹`.  This is the deck-level form of the card-relabeling action
that realises `membershipPermEquiv` on memberships: relabelling a deck's cards
and then reading its left pile is the same as reading the left pile and then
relabeling it (`membership_comp_deckRelabel`). -/
noncomputable def deckRelabelEquiv (σ : Equiv.Perm (Fin N)) : Deck N ≃ Deck N where
  toFun d := d.trans σ
  invFun d := d.trans σ.symm
  left_inv d := by
    show Equiv.trans (Equiv.trans d σ) σ.symm = d
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]
  right_inv d := by
    show Equiv.trans (Equiv.trans d σ.symm) σ = d
    rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]

@[simp] theorem deckRelabelEquiv_toFun (σ : Equiv.Perm (Fin N)) (d : Deck N) :
    (deckRelabelEquiv σ) d = d.trans σ := rfl

/-- **Card relabelling commutes with the membership read-out.**
`membershipPermEquiv σ ∘ membership = membership ∘ deckRelabelEquiv σ`: the left
cards of `τ d = d.trans σ` are the `σ`-images of the left cards of `d`, so both
underlying card sets are `leftPositions.image (σ ∘ d)` by `Finset.image_image`. -/
theorem membership_comp_deckRelabel (hm : m ≤ N) (σ : Equiv.Perm (Fin N)) :
    (fun d => membershipPermEquiv N m σ (membership N m hm d))
      = fun d => membership N m hm (deckRelabelEquiv σ d) := by
  funext d
  apply Subtype.ext
  simp only [membershipPermEquiv_toFun_val, membership, leftCards, deckRelabelEquiv_toFun]
  rw [Finset.image_image]
  rfl

/-- **The membership marginal law is invariant under card relabelling.**
`marginalLaw (membership …)` is the uniform pushforward of the deck law
(`marginalLaw_eq_uniform_pushforward`); deck relabelling `τ = deckRelabelEquiv σ`
preserves the uniform deck law (`GSR.map_bijective_uniformDist`); and the
relabeling commutes with the membership read-out
(`membership_comp_deckRelabel`), so the two pushforwards agree. -/
theorem twoPile_marginalLaw_perm_invariant (hm : m ≤ N) (σ : Equiv.Perm (Fin N)) :
    (FiberDisintegration.marginalLaw (membership N m hm)).map
        (membershipPermEquiv N m σ) =
      FiberDisintegration.marginalLaw (membership N m hm) := by
  classical
  rw [marginalLaw_eq_uniform_pushforward, Convexity.StdSimplex.map_map,
    membership_comp_deckRelabel hm,
    ← Convexity.StdSimplex.map_map (GSR.uniformDist (Deck N))
      (deckRelabelEquiv σ : Deck N → Deck N) (membership N m hm),
    GSR.map_bijective_uniformDist (deckRelabelEquiv σ)]

/-- **Transitivity of the card-relabeling action on memberships.**  Any two
size-`m` card sets are related by a card permutation: for `S1 S2 : Membership N m`
there is `σ` with `σ • S2 = S1`.  This is Mathlib's
`Equiv.Perm.exists_map_finset_eq` (same-cardinality finsets are related by a
permutation), restated at the membership subtype. -/
theorem membershipPerm_transitive (S1 S2 : Membership N m) :
    ∃ σ : Equiv.Perm (Fin N), membershipPermEquiv N m σ S2 = S1 := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S2.1 S1.1 (by rw [S2.2, S1.2])
  refine ⟨σ, Subtype.ext ?_⟩
  rw [membershipPermEquiv_toFun_val]
  have hmap : S2.1.image σ = S2.1.map σ.toEmbedding := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hx
      exact Finset.mem_map.mpr ⟨a, ha, hab⟩
    · intro hx
      obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp hx
      exact Finset.mem_image.mpr ⟨a, ha, hab⟩
  rw [hmap, hσ]

/-- **The exchange-chain membership TV is constant over starting memberships.**
For every step count `j + 1` and any two size-`m` memberships `S1`, `S2`,

`TV(run K (j+1) (pointMass S1) → marginalLaw) = TV(run K (j+1) (pointMass S2) → marginalLaw)`.

Transitivity of the relabelling action (`membershipPerm_transitive`) supplies `σ`
with `σ•S2 = S1`; run equivariance (`twoPileExchangeKernel_run_perm`) turns the
`S1`-start into the pushforward of the `S2`-start; the marginal law is invariant
under the same relabelling (`twoPile_marginalLaw_perm_invariant`); and
`Dist.tv_map_eq_injective` cancels the injective pushforward on both sides. -/
theorem twoPileChain_run_marginal_const (hm0 : 0 < m) (hmn : m < N) (hkpos : 0 < k)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) (j : Nat) (S1 S2 : Membership N m) :
    Dist.tv
      (FiniteKernel.run (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass S1))
      (FiberDisintegration.marginalLaw (membership N m (Nat.le_of_lt hmn))) =
    Dist.tv
      (FiniteKernel.run (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass S2))
      (FiberDisintegration.marginalLaw (membership N m (Nat.le_of_lt hmn))) := by
  classical
  obtain ⟨σ, hσ⟩ := membershipPerm_transitive S1 S2
  have hrun : FiniteKernel.run (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass S1) =
      (FiniteKernel.run (twoPileExchangeKernel N m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass S2)).map (membershipPermEquiv N m σ) := by
    rw [← hσ]
    exact twoPileExchangeKernel_run_perm hm0 hmn hkpos hk0 hk1 σ S2 (j + 1)
  have hinvar : (FiberDisintegration.marginalLaw (membership N m (Nat.le_of_lt hmn))).map
        (membershipPermEquiv N m σ) =
      FiberDisintegration.marginalLaw (membership N m (Nat.le_of_lt hmn)) :=
    twoPile_marginalLaw_perm_invariant (Nat.le_of_lt hmn) σ
  rw [hrun]
  conv_lhs => rw [← hinvar]
  exact Dist.tv_map_eq_injective _ _ _ (membershipPermEquiv N m σ).injective

/-- **Deck-level start-independence of the ideal-leg chain.**  The TV of the
`j+1`-step ideal-leg chain `E = D ; K ; L` from a point-mass deck start to the
uniform deck law does not depend on the start deck: unroll to the membership
level (`twoPileChain_run_unroll_tv`) and apply membership constancy
(`twoPileChain_run_marginal_const`). -/
theorem twoPileChain_run_deck_start_independence (hm0 : 0 < m) (hmn : m < N)
    (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (j : Nat) (d1 d2 : Deck N) :
    Dist.tv
      (FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass d1))
      (GSR.uniformDist (Deck N)) =
    Dist.tv
      (FiniteKernel.run (twoPileChainKernel N m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass d2))
      (GSR.uniformDist (Deck N)) := by
  rw [twoPileChain_run_unroll_tv hm0 hmn hkpos hk0 hk1 j d1,
    twoPileChain_run_unroll_tv hm0 hmn hkpos hk0 hk1 j d2]
  exact twoPileChain_run_marginal_const hm0 hmn hkpos hk0 hk1 j
    (membership N m (Nat.le_of_lt hmn) d1) (membership N m (Nat.le_of_lt hmn) d2)

end StartIndependence

end TwoPileIdealLegInstance

section ScalarRouting

/-! ## Scalar routing: from any point-mass start to the certified exchange chain

This section completes the routing planned in addendum 35: the certified
bridge `two_pile_physical_exchange_chain_tv_eq_exchangeChainTV` computes the
TV of the physical exchange chain from the *segregated* start, and the
start-independence theorem of the previous section moves any point-mass start
there.  The bridge's start law is `apply (pointMass segState) (UCFM ; localLift)`;
at `r = m` the count fiber is the singleton `{markedSet}`, so that start law is
`fiberLaw (membership) markedSet`, which has the same membership pushforward
`pointMass markedSet` as `pointMass d0` for any deck `d0` with that membership
(`twoPileChain_run_marginal`), and the bridge kernel collapses to
`twoPileChainKernel` (`exchange_reset_collapse`).  Chaining these gives
`tv (run E (j+1) (pointMass d) → uniform) = exchangeChainTV n m k (j+1)` for
every start deck `d`, and the family theorem then bounds the physical
`(j+2)`-phase two-pile family from any point-mass start by
`exchangeChainTV n m k (j+1) + (j+2) * pileTelescopeBoundExact`. -/

/-- **Cardinality characterization of the segregated fiber.**  At `r = m` (all
special cards in the left pile), a pile `S` has marked count `m` iff `S` is
exactly the marked set: `(S.1 ∩ markedSet).card = m` forces `S.1 = markedSet`
because the intersection already has cardinality `m` and both sets have
cardinality `m`. -/
theorem countInPileVal_segState_iff (n m : Nat) (hmn : m < n) (S : Membership n m) :
    countInPileVal n m m (Nat.le_of_lt hmn) (Nat.le_of_lt hmn) S = m ↔
      S = ⟨markedSet n m (Nat.le_of_lt hmn),
        markedSet_card n m (Nat.le_of_lt hmn)⟩ := by
  constructor
  · intro hS
    have hM : (markedSet n m (Nat.le_of_lt hmn)).card = m :=
      markedSet_card n m (Nat.le_of_lt hmn)
    have hScard : S.1.card = m := S.2
    -- omega cannot see through the `countInPileVal` abbreviation, so hand it
    -- the intersection cardinality in unfolded (definitionally equal) form.
    have hIntercard : (S.1 ∩ markedSet n m (Nat.le_of_lt hmn)).card = m := hS
    have hsub : S.1 ∩ markedSet n m (Nat.le_of_lt hmn) =
        markedSet n m (Nat.le_of_lt hmn) :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hMsub : markedSet n m (Nat.le_of_lt hmn) ⊆ S.1 := by
      rw [← hsub]
      exact Finset.inter_subset_left
    have hSeq : S.1 = markedSet n m (Nat.le_of_lt hmn) :=
      (Finset.eq_of_subset_of_card_le hMsub (by omega)).symm
    exact Subtype.ext hSeq
  · intro hS
    rw [hS]
    simp [countInPileVal, markedSet_card]

/-- **The count fiber at the segregated start state is a singleton.**  With
`r = m` and the start state carrying all `m` special cards, the hypergeometric
fiber cardinality `countFiberMemb_card` gives `choose m m * choose (n - m) 0 = 1`. -/
theorem countFiberMemb_segState_card (n m : Nat) (hmn : m < n) :
    (countFiberMemb n m m (Nat.le_of_lt hmn) (segState n m hmn)).card = 1 := by
  rw [countFiberMemb_card n m m (Nat.le_of_lt hmn) (Nat.le_of_lt hmn)
    (segState n m hmn), segState_val, Nat.choose_self, Nat.sub_self,
    Nat.choose_zero_right, Nat.mul_one]

/-- **The uniform count-fiber membership at the segregated start state is the
point mass at the marked set.**  Since `r = m`, the fiber of piles with marked
count `m` is the singleton `{markedSet}`, and the uniform law on it is the
point mass. -/
theorem uniformCountFiberMembership_segState_eq_pointMass (n m k : Nat) (hm0 : 0 < m)
    (hmn : m < n) (hk0 : 0 < k) (hk : k ≤ min m (n - m)) :
    uniformCountFiberMembership (exchangeAdm n m k hm0 hmn hk0 hk) (segState n m hmn) =
      Dist.pointMass
        ⟨markedSet n m (Nat.le_of_lt hmn),
          markedSet_card n m (Nat.le_of_lt hmn)⟩ := by
  classical
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro S
  show Dist.mass (uniformCountFiberMembership (exchangeAdm n m k hm0 hmn hk0 hk)
      (segState n m hmn)) S =
    Dist.mass (Dist.pointMass
      ⟨markedSet n m (Nat.le_of_lt hmn),
        markedSet_card n m (Nat.le_of_lt hmn)⟩) S
  rw [uniformCountFiberMembership_mass_ite
    (exchangeAdm n m k hm0 hmn hk0 hk) (segState n m hmn) S]
  -- Normalize the `exchangeAdm` field projections by definitional equality:
  -- the raw rewrite leaves unreduced projections, which make the goal
  -- ill-typed under implicit transparency and break later `rw` pattern
  -- search (`kabstract` aborts on the whole target).
  show (if (countInPileVal n m m (Nat.le_of_lt hmn) (Nat.le_of_lt hmn)) S = m
        then (1 : Rat) / ↑(countFiberMemb n m m (Nat.le_of_lt hmn)
          (segState n m hmn)).card
        else 0) =
    Dist.mass (Dist.pointMass
      ⟨markedSet n m (Nat.le_of_lt hmn),
        markedSet_card n m (Nat.le_of_lt hmn)⟩) S
  rw [countFiberMemb_segState_card n m hmn, Nat.cast_one, div_one,
    Dist.mass_pointMass]
  -- The `ite` condition carries a `Decidable` instance that mentions the
  -- condition, so plain `rw` cannot form the rewrite motive; `if_congr`
  -- takes the instance as an implicit argument and unifies directly.
  exact if_congr (countInPileVal_segState_iff n m hmn S) rfl rfl

/-- **Bridge kernel = two-pile chain kernel.**  The certified bridge kernel
`exchangeThenLocalReset (membership) (localLift) (rawExchange p)` collapses to
`rawExchange p` — the trailing local reset is absorbed because `rawExchange`
already ends in the local lift (`exchange_reset_collapse`) — and
`rawExchange (exchangeAdm …) = twoPileChainKernel`. -/
theorem twoPile_bridge_kernel_eq_twoPileChainKernel (n m k : Nat) (hm0 : 0 < m) (hmn : m < n)
    (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ n - m) (hkmin : k ≤ min m (n - m)) :
    PhysicalExchangeReduction.exchangeThenLocalReset
        (membership n m (Nat.le_of_lt hmn))
        (localLift n m (Nat.le_of_lt hmn))
        (rawExchange (exchangeAdm n m k hm0 hmn hkpos hkmin)) =
    twoPileChainKernel n m k hm0 hmn hkpos hk0 hk1 := by
  rw [twoPileChainKernel_eq_rawExchange n m k hm0 hmn hkpos hk0 hk1 hkmin]
  simp only [PhysicalExchangeReduction.exchangeThenLocalReset,
    PhysicalExchangeReduction.localReset, rawExchange,
    exchangeAdm_N, exchangeAdm_m]
  exact exchange_reset_collapse
    (FiniteKernel.deterministic (membership n m (Nat.le_of_lt hmn)))
    (subsetExchangeMembershipKernel (exchangeAdm n m k hm0 hmn hkpos hkmin))
    (localLift n m (Nat.le_of_lt hmn))
    (localLift_preserves_membership n m (Nat.le_of_lt hmn))

/-- **Bridge start law = fiber law at the marked set.**  The bridge's start
law `apply (pointMass segState) (UCFM ; localLift)` equals
`fiberLaw (membership) markedSet`: the count fiber at `segState` is the
singleton `{markedSet}`, and the local lift of a point mass is its fiber law. -/
theorem twoPile_bridge_start_law_eq_fiberLaw (n m k : Nat) (hm0 : 0 < m) (hmn : m < n)
    (hkpos : 0 < k) (hkmin : k ≤ min m (n - m)) :
    FiniteKernel.apply (Dist.pointMass (segState n m hmn))
      (FiniteKernel.comp
        (uniformCountFiberMembership (exchangeAdm n m k hm0 hmn hkpos hkmin))
        (localLift n m (Nat.le_of_lt hmn))) =
    FiberDisintegration.fiberLaw (membership n m (Nat.le_of_lt hmn))
      (membership_surjective n m (Nat.le_of_lt hmn))
      ⟨markedSet n m (Nat.le_of_lt hmn),
        markedSet_card n m (Nat.le_of_lt hmn)⟩ := by
  -- Peeling the point mass must happen in term mode: the `exchangeAdm`
  -- projections in `uniformCountFiberMembership`'s kernel type reduce only
  -- at default transparency, which tactic `rw` pattern matching does not
  -- use (it aborts the whole pattern search on the type mismatch).  Then
  -- unfold `comp`, evaluate the count fiber at the segregated state, and
  -- fold back through `apply`.
  have h1 : FiniteKernel.apply (Dist.pointMass (segState n m hmn))
      (FiniteKernel.comp
        (uniformCountFiberMembership (exchangeAdm n m k hm0 hmn hkpos hkmin))
        (localLift n m (Nat.le_of_lt hmn))) =
    FiniteKernel.comp
      (uniformCountFiberMembership (exchangeAdm n m k hm0 hmn hkpos hkmin))
      (localLift n m (Nat.le_of_lt hmn))
      (segState n m hmn) :=
    FiniteKernel.apply_pointMass (segState n m hmn)
      (FiniteKernel.comp
        (uniformCountFiberMembership (exchangeAdm n m k hm0 hmn hkpos hkmin))
        (localLift n m (Nat.le_of_lt hmn)))
  rw [h1]
  simp only [FiniteKernel.comp]
  rw [uniformCountFiberMembership_segState_eq_pointMass n m k hm0 hmn hkpos hkmin]
  show FiniteKernel.apply
    (Dist.pointMass ⟨markedSet n m (Nat.le_of_lt hmn),
      markedSet_card n m (Nat.le_of_lt hmn)⟩)
    (localLift n m (Nat.le_of_lt hmn)) =
    FiberDisintegration.fiberLaw (membership n m (Nat.le_of_lt hmn))
      (membership_surjective n m (Nat.le_of_lt hmn))
      ⟨markedSet n m (Nat.le_of_lt hmn),
        markedSet_card n m (Nat.le_of_lt hmn)⟩
  rw [FiniteKernel.apply_pointMass]
  rfl

/-- **Fiber-law start = point-mass start for the chain run.**  For any deck
`d0` whose membership is the marked set, the `(j+1)`-step chain run from the
fiber law at the marked set equals the run from `pointMass d0`: both start
distributions have the same membership pushforward `pointMass markedSet`
(`twoPileChain_run_marginal`). -/
theorem twoPileChain_run_fiberLaw_segStart_eq_pointMass (n m k : Nat) (hm0 : 0 < m)
    (hmn : m < n) (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ n - m) (j : Nat)
    (d0 : Deck n)
    (hd0 : membership n m (Nat.le_of_lt hmn) d0 =
      ⟨markedSet n m (Nat.le_of_lt hmn),
        markedSet_card n m (Nat.le_of_lt hmn)⟩) :
    FiniteKernel.run
      (twoPileChainKernel n m k hm0 hmn hkpos hk0 hk1) (j + 1)
      (FiberDisintegration.fiberLaw (membership n m (Nat.le_of_lt hmn))
        (membership_surjective n m (Nat.le_of_lt hmn))
        ⟨markedSet n m (Nat.le_of_lt hmn),
          markedSet_card n m (Nat.le_of_lt hmn)⟩) =
    FiniteKernel.run
      (twoPileChainKernel n m k hm0 hmn hkpos hk0 hk1) (j + 1)
      (Dist.pointMass d0) := by
  apply twoPileChain_run_marginal hm0 hmn hkpos hk0 hk1 j
  have hrow : FiniteKernel.apply
      (FiberDisintegration.fiberLaw (membership n m (Nat.le_of_lt hmn))
        (membership_surjective n m (Nat.le_of_lt hmn))
        ⟨markedSet n m (Nat.le_of_lt hmn),
          markedSet_card n m (Nat.le_of_lt hmn)⟩)
      (FiniteKernel.deterministic (membership n m (Nat.le_of_lt hmn))) =
      Dist.pointMass
        ⟨markedSet n m (Nat.le_of_lt hmn),
          markedSet_card n m (Nat.le_of_lt hmn)⟩ :=
    congrFun (localLift_preserves_membership n m (Nat.le_of_lt hmn))
      ⟨markedSet n m (Nat.le_of_lt hmn),
        markedSet_card n m (Nat.le_of_lt hmn)⟩
  simp only [twoPileDetMembership]
  rw [hrow, FiniteKernel.deterministic_apply_pointMass, hd0]

/-- **Routing theorem: from any point-mass start, the chain TV equals the
certified exchange-chain value.**  For every deck `d`, the TV distance from
the `(j+1)`-step exchange-chain run started at `pointMass d` to the uniform
deck distribution equals `exchangeChainTV n m k (j+1)`: start-independence
moves the start to a deck `d0` whose membership is the marked set, the
fiber-law start gives the same law, the kernel identity routes into the
certified bridge, and the bridge pins the value. -/
theorem twoPileChain_run_pointMass_tv_eq_exchangeChainTV (n m k : Nat) (hm0 : 0 < m)
    (hmn : m < n) (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ n - m)
    (hkmin : k ≤ min m (n - m)) (j : Nat) (d : Deck n) :
    Dist.tv
      (FiniteKernel.run (twoPileChainKernel n m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass d))
      (GSR.uniformDist (Deck n)) =
    exchangeChainTV n m k (j + 1) := by
  obtain ⟨d0, hd0⟩ := membership_surjective n m (Nat.le_of_lt hmn)
    ⟨markedSet n m (Nat.le_of_lt hmn),
      markedSet_card n m (Nat.le_of_lt hmn)⟩
  rw [twoPileChain_run_deck_start_independence hm0 hmn hkpos hk0 hk1 j d d0,
    ← twoPileChain_run_fiberLaw_segStart_eq_pointMass n m k hm0 hmn hkpos hk0 hk1 j d0 hd0,
    ← twoPile_bridge_kernel_eq_twoPileChainKernel n m k hm0 hmn hkpos hk0 hk1 hkmin,
    ← twoPile_bridge_start_law_eq_fiberLaw n m k hm0 hmn hkpos hkmin]
  exact two_pile_physical_exchange_chain_tv_eq_exchangeChainTV n m k (j + 1)
    hm0 hmn hkpos hkmin

/-- **TV invariance of the two-pile cut kernel.**  `twoPileCutKernel` is the
deterministic kernel of `fixedCutDeck`, a bijection on decks, so it preserves
TV distance (the `hcut` hypothesis of the family bound, at the two-pile split). -/
theorem twoPileCutKernel_tv_invariant (n m k : Nat) (hmn : m < n) (hk0 : k ≤ m)
    (hk1 : k ≤ n - m) (μ1 μ2 : Dist (Deck n)) :
    Dist.tv (FiniteKernel.apply μ1 (twoPileCutKernel n m k hmn hk0 hk1))
        (FiniteKernel.apply μ2 (twoPileCutKernel n m k hmn hk0 hk1)) =
      Dist.tv μ1 μ2 := by
  classical
  simp only [twoPileCutKernel]
  rw [FiniteKernel.apply_deterministic_eq_map, FiniteKernel.apply_deterministic_eq_map]
  exact Dist.tv_map_eq_injective _ _ _
    (fixedCutDeck_injective (Nat.le_of_lt hmn) hk0 hk1)

/-- **Family theorem with scalar routing.**  The physical `(j+2)`-phase
two-pile family — `j + 1` interleaved `(phase, cut)` pairs followed by the
final phase — from any point-mass start `d` is within
`exchangeChainTV n m k (j+1) + (j+2) * pileTelescopeBoundExact` of the
uniform deck distribution.  The family bound gives the physical-vs-ideal gap,
the ideal side is the exchange-chain run (`twoPileFamily_ideal_side_eq_run`),
and the routing theorem pins the run's TV to the certified `exchangeChainTV`.
This is the machine-checked family U-side assembly: ideal two-pile family +
certified exchange chain + telescope. -/
theorem twoPileFamily_physical_from_pointMass_tv_le (n m k : Nat) (hm0 : 0 < m)
    (hmn : m < n) (hkpos : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ n - m)
    (hkmin : k ≤ min m (n - m)) (j : Nat) (t : Fin 2 → Nat) (d : Deck n) :
    Dist.tv
      (FiniteKernel.apply
        (FiniteKernel.apply (Dist.pointMass d)
          (twoPileInterleave n (fun i : Fin 2 => if i = 0 then m else n - m)
            (twoPilePartition_sum n m (Nat.le_of_lt hmn)) t
            (twoPileCutKernel n m k hmn hk0 hk1) (j + 1)))
        (twoPilePhaseKernel n (fun i : Fin 2 => if i = 0 then m else n - m)
          (twoPilePartition_sum n m (Nat.le_of_lt hmn)) t))
      (GSR.uniformDist (Deck n)) ≤
    exchangeChainTV n m k (j + 1) +
      ((j + 2 : Nat) : Rat) *
        pileTelescopeBoundExact 2 (fun i : Fin 2 => if i = 0 then m else n - m) t := by
  have hn : ∀ i : Fin 2, 0 < (fun i : Fin 2 => if i = 0 then m else n - m) i := by
    intro i
    by_cases h : i = 0
    · simp [h]
      exact hm0
    · simp [h]
      omega
  have hph := twoPileFamily_phases_tv_le n
    (fun i : Fin 2 => if i = 0 then m else n - m)
    (twoPilePartition_sum n m (Nat.le_of_lt hmn)) t hn
    (twoPileCutKernel n m k hmn hk0 hk1)
    (twoPileCutKernel_tv_invariant n m k hmn hk0 hk1)
    (j + 1) (Dist.pointMass d)
  rw [twoPileFamily_ideal_side_eq_run hm0 hmn hkpos hk0 hk1 j t
    (Dist.pointMass d)] at hph
  have hroute : Dist.tv
      (FiniteKernel.run (twoPileChainKernel n m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass d))
      (GSR.uniformDist (Deck n)) = exchangeChainTV n m k (j + 1) :=
    twoPileChain_run_pointMass_tv_eq_exchangeChainTV n m k hm0 hmn hkpos hk0 hk1 hkmin j d
  have htri := Dist.tv_triangle
    (FiniteKernel.apply
      (FiniteKernel.apply (Dist.pointMass d)
        (twoPileInterleave n (fun i : Fin 2 => if i = 0 then m else n - m)
          (twoPilePartition_sum n m (Nat.le_of_lt hmn)) t
          (twoPileCutKernel n m k hmn hk0 hk1) (j + 1)))
      (twoPilePhaseKernel n (fun i : Fin 2 => if i = 0 then m else n - m)
        (twoPilePartition_sum n m (Nat.le_of_lt hmn)) t))
    (FiniteKernel.run (twoPileChainKernel n m k hm0 hmn hkpos hk0 hk1) (j + 1)
      (Dist.pointMass d))
    (GSR.uniformDist (Deck n))
  have hcast : ((j + 1 + 1 : Nat) : Rat) *
      pileTelescopeBoundExact 2 (fun i : Fin 2 => if i = 0 then m else n - m) t =
      ((j + 2 : Nat) : Rat) *
        pileTelescopeBoundExact 2 (fun i : Fin 2 => if i = 0 then m else n - m) t := by
    rw [show j + 1 + 1 = j + 2 from by omega]
  have hbound : Dist.tv
      (FiniteKernel.apply
        (FiniteKernel.apply (Dist.pointMass d)
          (twoPileInterleave n (fun i : Fin 2 => if i = 0 then m else n - m)
            (twoPilePartition_sum n m (Nat.le_of_lt hmn)) t
            (twoPileCutKernel n m k hmn hk0 hk1) (j + 1)))
        (twoPilePhaseKernel n (fun i : Fin 2 => if i = 0 then m else n - m)
          (twoPilePartition_sum n m (Nat.le_of_lt hmn)) t))
      (FiniteKernel.run (twoPileChainKernel n m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass d)) +
    Dist.tv
      (FiniteKernel.run (twoPileChainKernel n m k hm0 hmn hkpos hk0 hk1) (j + 1)
        (Dist.pointMass d))
      (GSR.uniformDist (Deck n)) ≤
    ((j + 2 : Nat) : Rat) *
      pileTelescopeBoundExact 2 (fun i : Fin 2 => if i = 0 then m else n - m) t +
    exchangeChainTV n m k (j + 1) := by
    rw [← hcast]
    exact add_le_add hph (le_of_eq hroute)
  exact (htri.trans hbound).trans (le_of_eq (add_comm _ _))

end ScalarRouting