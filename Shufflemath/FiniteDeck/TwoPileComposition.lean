module

public import Shufflemath.FiniteDeck.Redistribution
public import Shufflemath.FiniteDeck.WithinPileOrbit
public import Shufflemath.FiniteDeck.ProjectedBound

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# The two-pile fixed-cut allocation composition (§3.1)

Two deterministic, source-level theorems that make the §3.1 fixed-k deck-level
composition land:

* `twoPile_cut_prefix_membership` — card-level membership of the left pile of the
  cut deck, in terms of the two local prefixes: for `E(l,r,d) = (embed_m l.symm r.symm).trans d`
  and `Z(l,r,d,k) = obsAlloc (twoPileSwap … E(l,r,d))`, card `x` lands in the left pile of
  `Z` iff `d.symm x` splits to `inl i` with `(l i).val < m - k`, or to `inr j` with
  `(r j).val < k` (the left-pile prefix `[0, m - k)` and the right-pile prefix `[0, k)`).
* `twoPile_alloc_eq_of_prefix_eq` — the deterministic F = G step of the §3.1 composition:
  two start decks built from two pairs of local permutations whose LEFT and RIGHT
  prefixes agree (`rankPrefix (m - k) l_a = rankPrefix (m - k) l_i` and
  `rankPrefix k r_a = rankPrefix k r_i`) have identical post-cut observed allocations.

The prefixes are the only information used (the unmoved blocks match automatically),
so this is the exact deterministic content the card-owner extensionality argument needs.

Standard axioms only.
-/

variable {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)

/-- Card-level left-pile membership for the cut deck built from the within-pile
embedding of the local permutations `(l, r)` (§3.1): `x` lands in pile 0 of the
post-cut deck iff its local left index is below `m - k` or its local right index
is below `k`.  The left pile receives the left prefix `[0, m - k)` (the un-moved
left block) and the right prefix `[0, k)` (the positions moved from `[m, m + k)`). -/
theorem twoPile_cut_prefix_membership (N m k : Nat) (hm : m ≤ N)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (l : Equiv.Perm (Fin m)) (r : Equiv.Perm (Fin (N - m))) (d : Deck N) (x : Fin N) :
    x ∈ pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l.symm r.symm).trans d))) ⟨0, by decide⟩ ↔
    match finSplit N m hm (d.symm x) with
    | Sum.inl i => i ∈ rankPrefix (m - k) l
    | Sum.inr j => j ∈ rankPrefix k r := by
  classical
  rw [twoPile_obsAlloc_zero_mem_start N m k hm hk0 hk1
    ((embed_m N m hm l.symm r.symm).trans d) x]
  have hE : ((embed_m N m hm l.symm r.symm).trans d).symm x =
      embed_m N m hm l r (d.symm x) := by
    rw [Equiv.symm_trans_apply]
    have hsymm_embed : (embed_m N m hm l.symm r.symm).symm = embed_m N m hm l r := by
      simp only [embed_m, Equiv.symm_trans, Equiv.symm_symm, Equiv.sumCongr_symm]
      rw [← Equiv.trans_assoc]
    rw [hsymm_embed]
  rw [hE]
  cases h : finSplit N m hm (d.symm x) with
  | inl i =>
    have hs : d.symm x = leftPosition N m hm i := by
      have hv := congrArg (finSplit N m hm).symm h
      rw [Equiv.symm_apply_apply, finSplit_symm_left] at hv
      exact hv
    have hEleft : embed_m N m hm l r (d.symm x) = leftPosition N m hm (l i) := by
      rw [hs]
      exact embed_m_left N m hm l r i
    rw [hEleft, leftPosition_val]
    simp only [rankPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpos : (l i).val < m := (l i).isLt
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · exfalso
        have h4 : m ≤ (l i).val := h1
        have h5 : (l i).val < m := hpos
        omega
    · intro h
      exact Or.inl h
  | inr j =>
    have hs : d.symm x = rightPosition N m hm j := by
      have hv := congrArg (finSplit N m hm).symm h
      rw [Equiv.symm_apply_apply, finSplit_symm_right] at hv
      exact hv
    have hEright : embed_m N m hm l r (d.symm x) = rightPosition N m hm (r j) := by
      rw [hs]
      exact embed_m_right N m hm l r j
    rw [hEright, rightPosition_val]
    simp only [rankPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpos : (r j).val < N - m := (r j).isLt
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exfalso
        have h4 : m + (r j).val < m - k := h
        omega
      · exact by omega
    · intro h
      exact Or.inr ⟨by simp, by omega⟩

/-- **The deterministic F = G step (§3.1)**: two start decks built from two pairs
of local permutations whose LEFT and RIGHT prefixes agree have identical
post-cut observed allocations.  The prefix-agreement hypothesis
`rankPrefix (m - k) l_a = rankPrefix (m - k) l_i` and `rankPrefix k r_a = rankPrefix k r_i`
is exactly the card-owner extensionality condition of the §3.1 composition — the
unmoved blocks match automatically once the prefix sets agree. -/
theorem twoPile_alloc_eq_of_prefix_eq (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (l_a l_i : Equiv.Perm (Fin m)) (r_a r_i : Equiv.Perm (Fin (N - m))) (d : Deck N)
    (hL : rankPrefix (m - k) l_a = rankPrefix (m - k) l_i)
    (hR : rankPrefix k r_a = rankPrefix k r_i) :
    obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_a.symm r_a.symm).trans d)) =
    obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_i.symm r_i.symm).trans d)) := by
  apply Subtype.ext
  funext x
  have hmem : x ∈ pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_a.symm r_a.symm).trans d))) ⟨0, by decide⟩ ↔
      x ∈ pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_i.symm r_i.symm).trans d))) ⟨0, by decide⟩ := by
    rw [twoPile_cut_prefix_membership N m k hm hk0 hk1 l_a r_a d x,
        twoPile_cut_prefix_membership N m k hm hk0 hk1 l_i r_i d x]
    cases h : finSplit N m hm (d.symm x) with
    | inl i =>
      simp
      have hLi : (i ∈ rankPrefix (m - k) l_a) ↔ (i ∈ rankPrefix (m - k) l_i) := by
        rw [hL]
      exact hLi
    | inr j =>
      simp
      have hRi : (j ∈ rankPrefix k r_a) ↔ (j ∈ rankPrefix k r_i) := by
        rw [hR]
      exact hRi
  have hv0 : ((obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_a.symm r_a.symm).trans d))).val x
      = 0) ↔
      ((obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_i.symm r_i.symm).trans d))).val x
      = 0) := by
    simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  by_cases h0 : (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_a.symm r_a.symm).trans d))).val x = 0
  · rw [h0, hv0.mp h0]
  · have h1 : (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_i.symm r_i.symm).trans d))).val x ≠ 0 := by
      intro heq
      exact h0 (hv0.mpr heq)
    have hval_ne : ((obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_a.symm r_a.symm).trans d))).val x).val ≠ 0 := by
      intro heq
      exact h0 (by exact Fin.ext heq)
    have hval_ne_1 : ((obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_i.symm r_i.symm).trans d))).val x).val ≠ 0 := by
      intro heq
      exact h1 (by exact Fin.ext heq)
    have hval_a : ((obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_a.symm r_a.symm).trans d))).val x).val = 1 := by
      have := ((obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_a.symm r_a.symm).trans d))).val x).isLt
      omega
    have hval_i : ((obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_i.symm r_i.symm).trans d))).val x).val = 1 := by
      have := ((obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        ((twoPileSwap N m k hm hk0 hk1).trans ((embed_m N m hm l_i.symm r_i.symm).trans d))).val x).isLt
      omega
    exact Fin.ext (by rw [hval_a, hval_i])


/-- The tie-broken (physical) post-cut allocation map of the two-pile `k`-cut,
relative to a deterministic start deck `d`: the within-pile deck is built from the
tie-broken ranks `(tieRank l, tieRank r)` applied to `d` and observed through the
same deterministic `twoPileSwap` cut and `obsAlloc`. -/
noncomputable def tieCutAllocMap {a : Nat} {N m : Nat} (d : Deck N)
    (hnm : 0 < m) (hnr : 0 < N - m)
    (hm : m ≤ N) (k : Nat) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (z : ((Fin m → Fin a) × Equiv.Perm (Fin m)) × ((Fin (N - m) → Fin a) × Equiv.Perm (Fin (N - m)))) :
    Allocation N 2 (fun i => (twoPilePartition N m i).card) :=
  obsAlloc (twoPilePartition N m)
    (twoPilePartition_isPartition N m hm)
    ((twoPileSwap N m k hm hk0 hk1).trans
      ((embed_m N m hm
        (tieRank m a hnm z.1.1 z.1.2).symm (tieRank (N - m) a hnr z.2.1 z.2.2).symm).trans
        d))

/-- The plain (stable) post-cut allocation map of the two-pile `k`-cut, relative to
a deterministic start deck `d`: the within-pile deck is built from the plain ranks
`(rankEquiv l, rankEquiv r)` applied to `d` and observed through the same deterministic
`twoPileSwap` cut and `obsAlloc`. -/
noncomputable def plainCutAllocMap {a : Nat} {N m : Nat} (d : Deck N)
    (hnm : 0 < m) (hnr : 0 < N - m)
    (hm : m ≤ N) (k : Nat) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (z : ((Fin m → Fin a) × Equiv.Perm (Fin m)) × ((Fin (N - m) → Fin a) × Equiv.Perm (Fin (N - m)))) :
    Allocation N 2 (fun i => (twoPilePartition N m i).card) :=
  obsAlloc (twoPilePartition N m)
    (twoPilePartition_isPartition N m hm)
    ((twoPileSwap N m k hm hk0 hk1).trans
      ((embed_m N m hm
        (rankEquiv m a hnm z.1.1).symm (rankEquiv (N - m) a hnr z.2.1).symm).trans
        d))

/-- **The allocation-valued fixed-cut bound (§3.1)**: for the two per-pile joint
biased-label/uniform-priority product source, the TV of the two post-cut observed
allocation laws — the tie-broken (physical) deck law against the plain (stable)
deck law, both built from the same label words and observed through the same
deterministic `k`-cut, relative to any deterministic start deck `d` — is bounded by
the sum of the per-pile mismatch budgets
`m·pmaxL/4 + n·pmaxR/4`.  The deterministic agreement
(`twoPile_alloc_eq_of_prefix_eq`) reduces the whole comparison to the two marginal
prefix-mismatch masses, each bounded by `mismatchMass_le_budget`. -/
theorem twoPile_cutAlloc_tv_le_union {a : Nat} {N m : Nat} (d : Deck N) (pL pR : Fin a → Rat) (ha : 0 < a)
    (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (pmaxL pmaxR : Rat) (hpmaxL : ∀ j, pL j ≤ pmaxL) (hpmaxR : ∀ j, pR j ≤ pmaxR)
    (hm : m ≤ N) (k : Nat) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Dist.tv
      ((twoPilePrefixSource pL pR ha ha m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (tieCutAllocMap d hnm hnr hm k hk0 hk1))
      ((twoPilePrefixSource pL pR ha ha m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (plainCutAllocMap d hnm hnr hm k hk0 hk1))
      ≤ (m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4 := by
  haveI : Nonempty (Fin m → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  haveI : Nonempty (Fin (N - m) → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  haveI : Nonempty ((Fin m → Fin a) × Equiv.Perm (Fin m)) :=
    ⟨⟨fun _ => ⟨0, ha⟩, Equiv.refl (Fin m)⟩⟩
  haveI : Nonempty ((Fin (N - m) → Fin a) × Equiv.Perm (Fin (N - m))) :=
    ⟨⟨fun _ => ⟨0, ha⟩, Equiv.refl (Fin (N - m))⟩⟩
  have hcond : ∀ z : ((Fin m → Fin a) × Equiv.Perm (Fin m)) × ((Fin (N - m) → Fin a) × Equiv.Perm (Fin (N - m))),
      tieRankSelected m a hnm (m - k) z.1.1 z.1.2 = selectedPrefix m a hnm (m - k) z.1.1 →
      tieRankSelected (N - m) a hnr k z.2.1 z.2.2 = selectedPrefix (N - m) a hnr k z.2.1 →
      tieCutAllocMap d hnm hnr hm k hk0 hk1 z = plainCutAllocMap d hnm hnr hm k hk0 hk1 z := by
    intro z hL hR
    have hLq : rankPrefix (m - k) (tieRank m a hnm z.1.1 z.1.2) = rankPrefix (m - k) (rankEquiv m a hnm z.1.1) := by
      rw [← tieRankSelected_eq_rankPrefix, ← selectedPrefix_eq_rankPrefix]
      exact hL
    have hRq : rankPrefix k (tieRank (N - m) a hnr z.2.1 z.2.2) = rankPrefix k (rankEquiv (N - m) a hnr z.2.1) := by
      rw [← tieRankSelected_eq_rankPrefix, ← selectedPrefix_eq_rankPrefix]
      exact hR
    exact twoPile_alloc_eq_of_prefix_eq N m k hm hk0 hk1
      (tieRank m a hnm z.1.1 z.1.2) (rankEquiv m a hnm z.1.1)
      (tieRank (N - m) a hnr z.2.1 z.2.2) (rankEquiv (N - m) a hnr z.2.1)
      d hLq hRq
  have h1 := tv_maps_le_marginal_mismatch_sum_gen
    (jointBiasedSource (p := pL) ha hnm hpL_nonneg hpL_total)
    (jointBiasedSource (p := pR) ha hnr hpR_nonneg hpR_total)
    (fun z => tieRankSelected m a hnm (m - k) z.1 z.2)
    (fun z => selectedPrefix m a hnm (m - k) z.1)
    (fun z => tieRankSelected (N - m) a hnr k z.1 z.2)
    (fun z => selectedPrefix (N - m) a hnr k z.1)
    (tieCutAllocMap d hnm hnr hm k hk0 hk1)
    (plainCutAllocMap d hnm hnr hm k hk0 hk1)
    hcond
  have hBudgetL := mismatchMass_le_budget pL ha hnm hpL_nonneg hpL_total pmaxL hpmaxL (m - k) (Nat.sub_le m k)
  have hBudgetR := mismatchMass_le_budget pR ha hnr hpR_nonneg hpR_total pmaxR hpmaxR k hk1
  exact le_trans h1 (add_le_add hBudgetL hBudgetR)

/-- **Random-size cut (§3.3), allocation-valued form**: for the wK-averaged sampled
cut, the TV of the tie-broken (physical) deck law against the plain (stable) deck
law — both through the same deterministic `twoPileSwap` cut and `obsAlloc`, relative
to any deterministic start deck `d` — is at most the sum of the per-pile budgets
`m·pmaxL/4 + n·pmaxR/4`.  The per-`k` bound is `k`-independent, so the wK average
collapses to the same bound (`Dist.pairedMixtureTV` + `Dist.sum_mass`).  This is the
allocation-valued form of the §4.4 wK-averaged prefix bound consumed by the
physical random-size-cut certificate (§3.4). -/
theorem twoPile_cutAlloc_tv_le_union_wK_biased {a : Nat} (N m : Nat) (hm : m ≤ N) (d : Deck N)
    (pL pR : Fin a → Rat) (ha : 0 < a)
    (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (pmaxL pmaxR : Rat) (hpmaxL : ∀ j, pL j ≤ pmaxL) (hpmaxR : ∀ j, pR j ≤ pmaxR) :
    Dist.tv
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha ha m (N - m) hnm hnr hpL_nonneg hpL_total
          hpR_nonneg hpR_total).map
          (fun z => tieCutAllocMap d hnm hnr hm kk.val
            (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
            (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
            z)))
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha ha m (N - m) hnm hnr hpL_nonneg hpL_total
          hpR_nonneg hpR_total).map
          (fun z => plainCutAllocMap d hnm hnr hm kk.val
            (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
            (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
            z)))
      ≤ (m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4 := by
  have h1 := Dist.pairedMixtureTV (twoPileWK N m hm)
    (fun kk => (twoPilePrefixSource pL pR ha ha m (N - m) hnm hnr hpL_nonneg hpL_total
      hpR_nonneg hpR_total).map
      (fun z => tieCutAllocMap d hnm hnr hm kk.val
        (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
        (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
        z))
    (fun kk => (twoPilePrefixSource pL pR ha ha m (N - m) hnm hnr hpL_nonneg hpL_total
      hpR_nonneg hpR_total).map
      (fun z => plainCutAllocMap d hnm hnr hm kk.val
        (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
        (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
        z))
  have hbound : ∀ kk : TwoPileK N m,
      Dist.tv ((twoPilePrefixSource pL pR ha ha m (N - m) hnm hnr hpL_nonneg hpL_total
          hpR_nonneg hpR_total).map
        (fun z => tieCutAllocMap d hnm hnr hm kk.val
          (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
          (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
          z))
        ((twoPilePrefixSource pL pR ha ha m (N - m) hnm hnr hpL_nonneg hpL_total
          hpR_nonneg hpR_total).map
        (fun z => plainCutAllocMap d hnm hnr hm kk.val
          (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
          (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
          z))
        ≤ (m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4 := by
    intro kk
    have hKm : kk.val ≤ m := by
      have h := kk.isLt
      have hmin := min_le_left m (N - m)
      omega
    have hK : kk.val ≤ N - m := by
      have h := kk.isLt
      have hmin := min_le_right m (N - m)
      omega
    exact twoPile_cutAlloc_tv_le_union d pL pR ha hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total
      pmaxL pmaxR hpmaxL hpmaxR hm kk.val hKm hK
  have hsum : Dist.tv (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha ha m (N - m) hnm hnr hpL_nonneg hpL_total
          hpR_nonneg hpR_total).map
          (fun z => tieCutAllocMap d hnm hnr hm kk.val
            (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
            (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
            z)))
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha ha m (N - m) hnm hnr hpL_nonneg hpL_total
          hpR_nonneg hpR_total).map
          (fun z => plainCutAllocMap d hnm hnr hm kk.val
            (by have h := kk.isLt; have hmin := min_le_left m (N - m); omega)
            (by have h := kk.isLt; have hmin := min_le_right m (N - m); omega)
            z)))
      ≤ ∑ kk : TwoPileK N m, Dist.mass (twoPileWK N m hm) kk *
        ((m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4) :=
    le_trans h1 (Finset.sum_le_sum
      (fun kk _ => mul_le_mul_of_nonneg_left (hbound kk) (Dist.mass_nonneg _ _)))
  rw [← Finset.sum_mul, Dist.sum_mass, one_mul] at hsum
  exact hsum

end FiniteDeck
end Shufflemath