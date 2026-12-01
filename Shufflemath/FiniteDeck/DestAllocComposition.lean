module

public import Shufflemath.FiniteDeck.BiasedRankLaw
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.Redistribution
public import Shufflemath.FiniteDeck.WithinPileOrbit

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

/-!
# §4.4 — the allocation-level metric coupling (map + contraction)

The deck-level two-pile sensitivity law (`biasedTwoPileDeckLaw`) pushed through the
physical destination-allocation observation — the deterministic cut
`twoPileSwap` followed by `obsAlloc` over the two-pile partition — is the
composition map that the §4.4 metric coupling routes through.  This module lands
that map and the **contraction bridge** `twoPile_destAlloc_tv_le_deck`
(the TV of the destination allocations is bounded by the TV of the deck laws, since
both sides pass through the same deterministic observation), together with the
deck-map contraction `twoPile_deck_tv_le_twoPileRankLaw` (both deck laws are
pushforwards of the two-pile rank laws through the same deck map), the product
triangle `twoPile_rankLaw_tv_le_perPile` (the two-pile rank-law TV is bounded by the
sum of the per-pile rank-law TVs) and their composition
`twoPile_destAlloc_tv_le_perPile_rankLaw` (the destination-allocation TV is bounded by
the per-pile rank-law TVs). Since the deck map is injective, the composition routes
through the exact middle step `twoPile_destAlloc_tv_le_twoPileRankLaw` (the
destination-allocation TV is bounded by the two-pile rank-law TV, the deck-map
equality at the middle).

The §4.4 deck map is injective in the pair of within-pile permutations
(`twoPileDeck_pair_injective`), so the deck-map contraction is lossless in
information (the deck carries no hidden information beyond the pair): the
companion lossless equality `twoPile_deck_tv_eq_twoPileRankLaw` — the TV of the
deck laws equals the TV of the two-pile rank laws, via `Dist.tv_map_eq_injective`
(TV-invariance under an injective map) — upgrades `twoPile_deck_tv_le_twoPileRankLaw`
to an equality.

**Honest frontier (CORRECTED, 2026-12-01).** The §4.4 coupling used to route the
deck-level `m·pmaxL/4 + n·pmaxR/4` bound through the per-pile rank-law TV
`TV(biasedRankLaw p, gsrPermutationLaw n) ≤ n·pmax/4`. That unprojected bound is
**FALSE** (point-mass labels at `n=3`, `a ≥ 7`: the tie rank is the identity a.s.,
so `TV = 1 − choose(a+n−1,n)/a^n = 37/49 > 3/4` for `a = 7`), and the plain
contraction through the rank map is in any event too loose (the label-law TV exceeds
`n·pmax/4`). The correct L5 target is the **projected** prefix/suffix bound
`TV((L_p.map R).map (rankPrefix k), U.map (rankPrefix k)) ≤ min(1, n·pmax/4)`,
which is valid for all `n ≥ 1`, `a ≥ 1` (including zeros in `p`). That projected
bound is landed in `PrefixExpectation.lean` (`twoPile_prefixTV_le_union` and its
fair/wK specializations) and `TwoPileComposition.lean`
(`twoPile_cutAlloc_tv_le_union`, the allocation-valued fixed-cut theorem). The
`twoPile_destAlloc_tv_le_perPile_rankLaw` composition in this file remains a valid
conditional statement — it bounds the destination-allocation TV by the per-pile
rank-law TVs — but it must NOT be used to close the deck-level bound: the
per-pile rank-law bound that would close it is not true. The deck-level bound does
not close through this composition; it closes through the projected prefix union bound.
-/

/-- The destination-allocation observation map: cut the deck through `twoPileSwap`
and observe the allocation.  This is the shared deterministic observation the §4.4
composition routes both the actual and the ideal deck laws through. -/
noncomputable def destAllocMap (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Deck N → Allocation N 2 (fun i => (twoPilePartition N m i).card) :=
  fun d => obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
    ((twoPileSwap N m k hm hk0 hk1).trans d)

/-- The uniform two-pile rank law — the per-pile uniform label law `fun _ => (a:Rat)⁻¹`
pushed through the sorted-key permutation and the sum-product deck map.  The uniform
specialization of `biasedTwoPileRankLaw`; the uniform specialization of the two-pile
biased rank law. -/
noncomputable def uniformTwoPileRankLaw (a : Nat) (ha : 0 < a) (m n : Nat)
    (hm : 0 < m) (hn : 0 < n) : Dist ((Equiv.Perm (Fin m)) × (Equiv.Perm (Fin n))) :=
  biasedTwoPileRankLaw (fun _ => (a : Rat)⁻¹) (fun _ => (a : Rat)⁻¹) ha m n hm hn
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg a))
    (by
      have hcard : (a : Rat) ≠ 0 := by exact_mod_cast ha.ne'
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard])
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg a))
    (by
      have hcard : (a : Rat) ≠ 0 := by exact_mod_cast ha.ne'
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard])

/-- The uniform two-pile rank law factors as the independent product of the two
uniform rank laws (the uniform specialization of `biasedTwoPileRankLaw` via
`biasedRankLaw_uniform`). -/
theorem uniformTwoPileRankLaw_eq_distProduct (a : Nat) (ha : 0 < a) (m n : Nat)
    (hm : 0 < m) (hn : 0 < n) :
    uniformTwoPileRankLaw a ha m n hm hn =
      distProduct (PermutationLaw.gsrPermutationLaw m a ha hm)
        (PermutationLaw.gsrPermutationLaw n a ha hn) := by
  unfold uniformTwoPileRankLaw biasedTwoPileRankLaw
  rw [biasedRankLaw_uniform m a ha hm, biasedRankLaw_uniform n a ha hn]

/-- The uniform two-pile deck law — the uniform two-pile rank law pushed through the
deck map `fun z => twoPileDeck N m hm z.1 z.2`. -/
noncomputable def uniformTwoPileDeckLaw (a : Nat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m) : Dist (Deck N) :=
  (uniformTwoPileRankLaw a ha m (N - m) hnm hnr).map
    (fun z => twoPileDeck N m hm z.1 z.2)

/-- The actual destination allocation law — the biased deck law pushed through the
destination-allocation observation. -/
noncomputable def twoPileDestAllocLaw (pL pR : Fin a → Rat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (k : Nat) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Dist (Allocation N 2 (fun i => (twoPilePartition N m i).card)) :=
  (biasedTwoPileDeckLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
    (destAllocMap N m k hm hk0 hk1)

/-- The ideal destination allocation law — the uniform deck law pushed through the
same destination-allocation observation. -/
noncomputable def twoPileIdealDestAllocLaw (a : Nat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (k : Nat) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Dist (Allocation N 2 (fun i => (twoPilePartition N m i).card)) :=
  (uniformTwoPileDeckLaw a ha m N hm hnm hnr).map
    (destAllocMap N m k hm hk0 hk1)

/-- The contraction bridge of the §4.4 allocation-level composition: the TV of the
destination allocations is bounded by the TV of the deck laws, since both sides pass
through the same deterministic observation `destAllocMap`.  This is the
map-through-the-observation + contraction step of the §4.4 metric coupling. -/
theorem twoPile_destAlloc_tv_le_deck (pL pR : Fin a → Rat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (k : Nat) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Dist.tv
      (twoPileDestAllocLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total k hk0 hk1)
      (twoPileIdealDestAllocLaw a ha m N hm hnm hnr k hk0 hk1) ≤
    Dist.tv
      (biasedTwoPileDeckLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total)
      (uniformTwoPileDeckLaw a ha m N hm hnm hnr) := by
  exact Dist.tv_map_contraction
    (biasedTwoPileDeckLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total)
    (uniformTwoPileDeckLaw a ha m N hm hnm hnr)
    (destAllocMap N m k hm hk0 hk1)

/-- The deck map is injective in the pair of within-pile permutations: the deck
determines both within-pile permutations.  This is the injectivity fact that the
deck-map contraction `twoPile_deck_tv_le_twoPileRankLaw` is lossless in (the deck
map carries no hidden information).  The construction is the sumCongr sandwich;
the cancellation is the same as `embed_m_pairInjective`. -/
theorem twoPileDeck_pair_injective (N m : Nat) (hm : m ≤ N)
    (pl pl' : Equiv.Perm (Fin m)) (pr pr' : Equiv.Perm (Fin (N - m))) :
    twoPileDeck N m hm pl pr = twoPileDeck N m hm pl' pr' → pl = pl' ∧ pr = pr' := by
  intro h
  dsimp only [twoPileDeck] at h
  set A := (twoPilePosEquiv N m hm).symm
  set B := Equiv.sumCongr pl pr
  set B' := Equiv.sumCongr pl' pr'
  have hBB' : B = B' := by
    apply Equiv.ext
    intro z
    have hx := congrArg (fun (e : Fin N ≃ Fin N) => e (A.symm z)) h
    simpa using hx
  simpa [B, B'] using sumCongr_pairInjective N m hm pl pl' pr pr' hBB'

/-- The deck-map contraction of the §4.4 composition: both deck laws are pushforwards of
the two-pile rank laws through the same deck map, so the TV of the deck laws is at most
the TV of the two-pile rank laws. -/
theorem twoPile_deck_tv_le_twoPileRankLaw (pL pR : Fin a → Rat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    Dist.tv
      (biasedTwoPileDeckLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total)
      (uniformTwoPileDeckLaw a ha m N hm hnm hnr) ≤
    Dist.tv
      (biasedTwoPileRankLaw pL pR ha m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total)
      (uniformTwoPileRankLaw a ha m (N - m) hnm hnr) := by
  unfold biasedTwoPileDeckLaw uniformTwoPileDeckLaw
  exact Dist.tv_map_contraction _ _ _

/-- The deck-map is TV-invariant in the pair of within-pile permutations (the §4.4 deck
map is injective): the deck-law TV equals the two-pile rank-law TV, the lossless form of
`twoPile_deck_tv_le_twoPileRankLaw`. -/
theorem twoPile_deck_tv_eq_twoPileRankLaw (pL pR : Fin a → Rat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    Dist.tv
      (biasedTwoPileDeckLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total)
      (uniformTwoPileDeckLaw a ha m N hm hnm hnr) =
    Dist.tv
      (biasedTwoPileRankLaw pL pR ha m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total)
      (uniformTwoPileRankLaw a ha m (N - m) hnm hnr) := by
  have hinj : Function.Injective (fun z : (Equiv.Perm (Fin m)) × (Equiv.Perm (Fin (N - m))) =>
      twoPileDeck N m hm z.1 z.2) := by
    intro z₁ z₂ h
    exact Prod.ext (twoPileDeck_pair_injective N m hm z₁.1 z₂.1 z₁.2 z₂.2 h).1
      (twoPileDeck_pair_injective N m hm z₁.1 z₂.1 z₁.2 z₂.2 h).2
  unfold biasedTwoPileDeckLaw uniformTwoPileDeckLaw
  exact Dist.tv_map_eq_injective _ _ _ hinj

/-- The contraction bridge with the lossless deck map: the TV of the destination
allocations is at most the TV of the two-pile rank laws (the deck-map step is an
equality, via `twoPile_deck_tv_eq_twoPileRankLaw`). -/
theorem twoPile_destAlloc_tv_le_twoPileRankLaw (pL pR : Fin a → Rat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (k : Nat) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Dist.tv
      (twoPileDestAllocLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total k hk0 hk1)
      (twoPileIdealDestAllocLaw a ha m N hm hnm hnr k hk0 hk1) ≤
    Dist.tv
      (biasedTwoPileRankLaw pL pR ha m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total)
      (uniformTwoPileRankLaw a ha m (N - m) hnm hnr) := by
  exact (twoPile_destAlloc_tv_le_deck pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total k hk0 hk1).trans
    ((twoPile_deck_tv_eq_twoPileRankLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).le)

/-- The product triangle of the §4.4 composition: the TV of the two-pile rank laws is at
most the sum of the per-pile rank-law TVs (`distProduct_tv_subadditive` on the uniform
factor). -/
theorem twoPile_rankLaw_tv_le_perPile (pL pR : Fin a → Rat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    Dist.tv
      (biasedTwoPileRankLaw pL pR ha m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total)
      (uniformTwoPileRankLaw a ha m (N - m) hnm hnr) ≤
    Dist.tv (biasedRankLaw pL ha hnm hpL_nonneg hpL_total)
        (PermutationLaw.gsrPermutationLaw m a ha hnm) +
      Dist.tv (biasedRankLaw pR ha hnr hpR_nonneg hpR_total)
        (PermutationLaw.gsrPermutationLaw (N - m) a ha hnr) := by
  unfold biasedTwoPileRankLaw
  rw [uniformTwoPileRankLaw_eq_distProduct]
  exact distProduct_tv_subadditive _ _ _ _

/-- The §4.4 composition chain, steps 1–3 (conditional on the per-pile rank-law TVs):
the TV of the destination allocations is bounded by the sum of the per-pile rank-law
TVs through the contraction bridge, the deck-map contraction and the product triangle.
Note: the unprojected per-pile rank-law bound `TV(biasedRankLaw p, gsrPermutationLaw n)
≤ n·pmax/4` used to close this composition is FALSE (point-mass counterexample); this
theorem is a valid conditional statement and must not be used to close the deck-level
bound. Use the projected prefix union bound (`twoPile_prefixTV_le_union`,
`twoPile_cutAlloc_tv_le_union`) instead. -/
theorem twoPile_destAlloc_tv_le_perPile_rankLaw (pL pR : Fin a → Rat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (k : Nat) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Dist.tv
      (twoPileDestAllocLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total k hk0 hk1)
      (twoPileIdealDestAllocLaw a ha m N hm hnm hnr k hk0 hk1) ≤
    Dist.tv (biasedRankLaw pL ha hnm hpL_nonneg hpL_total)
        (PermutationLaw.gsrPermutationLaw m a ha hnm) +
      Dist.tv (biasedRankLaw pR ha hnr hpR_nonneg hpR_total)
        (PermutationLaw.gsrPermutationLaw (N - m) a ha hnr) :=
  (twoPile_destAlloc_tv_le_twoPileRankLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total k hk0 hk1).trans
    (twoPile_rankLaw_tv_le_perPile pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total)

end FiniteDeck
end Shufflemath
