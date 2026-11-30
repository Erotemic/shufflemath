module

public import Shufflemath.FiniteDeck.BiasedRankLaw
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.Redistribution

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
that map and its first half: the **contraction bridge** `twoPile_destAlloc_tv_le_deck`
(the TV of the destination allocations is bounded by the TV of the deck laws, since
both sides pass through the same deterministic observation).

The full §4.4 coupling (bounding the deck-level TV by `m·pmaxL/4 + n·pmaxR/4` via the
per-pile cut-selection bound) is NOT landed here — it is the remaining §4.4 work.
-/

/-- The destination-allocation observation map: cut the deck through `twoPileSwap`
and observe the allocation.  This is the shared deterministic observation the §4.4
composition routes both the actual and the ideal deck laws through. -/
noncomputable def destAllocMap (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Deck N → Allocation N 2 (fun i => (twoPilePartition N m i).card) :=
  fun d => obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
    ((twoPileSwap N m k hm hk0 hk1).trans d)

/-- The uniform two-pile deck law — the per-pile uniform label law `fun _ => (a:Rat)⁻¹`
pushed through the deck map. -/
noncomputable def uniformTwoPileDeckLaw (a : Nat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m) : Dist (Deck N) :=
  biasedTwoPileDeckLaw (fun _ => (a : Rat)⁻¹) (fun _ => (a : Rat)⁻¹) ha m N hm hnm hnr
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg a))
    (by
      have hcard : (a : Rat) ≠ 0 := by exact_mod_cast ha.ne'
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard])
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg a))
    (by
      have hcard : (a : Rat) ≠ 0 := by exact_mod_cast ha.ne'
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard])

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

end FiniteDeck
end Shufflemath
