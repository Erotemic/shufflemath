module

public import Shufflemath.FiniteDeck.MixedOptimizer
public import Shufflemath.FiniteDeck.PhysicalFixedPair
public import Shufflemath.FiniteDeck.BlockPartition
public import Shufflemath.FiniteDeck.RiffleSchedule
public import Shufflemath.Cost
public import Shufflemath.ProtocolCertificate
public import Shufflemath.FiniteDeck.BLRefinement
public import Shufflemath.FiniteDeck.BLDisintegration
public import Shufflemath.FiberDisintegration
public import Shufflemath.KernelReset
public import Shufflemath.FiniteDeck.TerminalCertificate
public import Shufflemath.FiniteDeck.TerminalReset
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# The literal mixed physical protocol (WO4b, guide §4.2)

This module constructs the **literal costed physical protocol** of a mixed
candidate: one cost-1 physical exchange per exchange-size in the candidate
sequence (a uniform independent pick of a `k`-subset of each pile, exchanged
card-wise — `physicalFixedPairKernel`, never the ideal `rawExchange`), followed
by exactly `r` left and `s` right within-pile binary-riffle steps.

The unit-cost export `mixedPhysicalList_cost` proves
`CostedKernel.protocolCost = (mixedCostProd c : Rat)`; the semantic TV bound
(`mixedPhysicalList_sound` and the feasibility corollary) is the next increment
of this work order.
-/

open MixedOptimizer

/-- The two-pile position capacities of the canonical 99-card domain:
left pile 50, right pile 49. -/
def mixedTwoPileCap : Fin 2 → Nat := fun i => if i.val = 0 then 50 else 49

theorem mixedTwoPileCap_sum : (∑ i : Fin 2, mixedTwoPileCap i) = 99 := by decide

/-- The two-pile block partition of the 99-card deck: pile 0 is positions
`0..49`, pile 1 is positions `50..98`. -/
def mixedPileBlock : Fin 2 → Finset (Fin 99) := blockCap 99 2 mixedTwoPileCap

theorem mixedPileBlock_isPartition : IsPartition mixedPileBlock :=
  blockIsPartition 99 2 mixedTwoPileCap mixedTwoPileCap_sum

theorem mixedPileBlock_card0 : (mixedPileBlock 0).card = 50 := by
  show (blockCap 99 2 mixedTwoPileCap (0 : Fin 2)).card = 50
  rw [blockCap_card 99 2 mixedTwoPileCap mixedTwoPileCap_sum]
  rfl

theorem mixedPileBlock_card1 : (mixedPileBlock 1).card = 49 := by
  show (blockCap 99 2 mixedTwoPileCap (1 : Fin 2)).card = 49
  rw [blockCap_card 99 2 mixedTwoPileCap mixedTwoPileCap_sum]
  rfl

/-- One literal cost-1 physical exchange of size `k` between the two piles:
a uniform independent pick of a `k`-subset of each pile, exchanged card-wise
through the physical swap involution. Requires `k ≤ 49`, the smaller pile
capacity. -/
noncomputable def mixedPhysicalExchange (k : Nat) (hk : k ≤ 49) :
    CostedKernel (Deck 99) where
  step :=
    physicalFixedPairKernel mixedPileBlock mixedPileBlock_isPartition
      (0 : Fin 2) (1 : Fin 2) k (by decide)
      (by rw [mixedPileBlock_card0]; exact hk.trans (by norm_num))
      (by rw [mixedPileBlock_card1]; exact hk)
  cost := 1
  cost_nonneg := by norm_num

/-- One cost-1 left-pile binary-riffle step: the physical within-pile riffle on
the left pile (50 cards) into two halves, expressed through the physical pile
kernel so it matches the terminal product-TV machinery. -/
noncomputable def mixedPhysicalLeftRiffle : CostedKernel (Deck 99) where
  step := physicalPileKernel 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) 2
    (by norm_num)
  cost := 1
  cost_nonneg := by norm_num

/-- One cost-1 right-pile binary-riffle step: the physical within-pile riffle on
the right pile (49 cards) into two halves. -/
noncomputable def mixedPhysicalRightRiffle : CostedKernel (Deck 99) where
  step := physicalPileKernel 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) 2
    (by norm_num)
  cost := 1
  cost_nonneg := by norm_num

/-- The literal mixed physical protocol of a candidate: one cost-1 physical
exchange per exchange-size in `seq` (in order), followed by exactly `r` left
and `s` right within-pile binary-riffle steps. -/
noncomputable def mixedPhysicalList (c : MixedCandidate) (hk : ∀ k ∈ c.seq, k ≤ 49) :
    List (CostedKernel (Deck 99)) :=
  c.seq.attach.map (fun x => mixedPhysicalExchange x.val (hk x.val x.property)) ++
    List.replicate c.r mixedPhysicalLeftRiffle ++
    List.replicate c.s mixedPhysicalRightRiffle

/-- The exchange-only prefix of the mixed physical protocol: the cost-1 physical
exchanges, without the terminal within-pile riffles. -/
noncomputable def mixedExchangeList (c : MixedCandidate) (hk : ∀ k ∈ c.seq, k ≤ 49) :
    List (CostedKernel (Deck 99)) :=
  c.seq.attach.map (fun x => mixedPhysicalExchange x.val (hk x.val x.property))

theorem mixedPhysicalList_eq_exchange_append_riffle (c : MixedCandidate)
    (hk : ∀ k ∈ c.seq, k ≤ 49) :
    mixedPhysicalList c hk =
      mixedExchangeList c hk ++
        List.replicate c.r mixedPhysicalLeftRiffle ++
          List.replicate c.s mixedPhysicalRightRiffle := by
  simp [mixedPhysicalList, mixedExchangeList]

/-- The mixed physical protocol's kernel factors as the exchange prefix applied
first, then the terminal within-pile riffles.  This is the structural split the
total-variation triangle inequality in `mixedPhysicalList_sound` is built on. -/
theorem mixedPhysicalList_kernel_split (c : MixedCandidate)
    (hk : ∀ k ∈ c.seq, k ≤ 49) :
    ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk) =
      FiniteKernel.comp
        (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk))
        (ProtocolCertificate.kernelOfCosted
          (List.replicate c.r mixedPhysicalLeftRiffle ++
            List.replicate c.s mixedPhysicalRightRiffle)) := by
  rw [mixedPhysicalList_eq_exchange_append_riffle, List.append_assoc,
    kernelOfCosted_append]

/-- A costed-kernel list whose every element has cost `1` has total cost equal
to its length. -/
theorem protocolCost_map_cost_one {α : Type*} (l : List α)
    (f : α → CostedKernel (Deck 99)) (hf : ∀ x, (f x).cost = 1) :
    CostedKernel.protocolCost (l.map f) = (l.length : Rat) := by
  induction l with
  | nil => simp [CostedKernel.protocolCost]
  | cons a l ih =>
      simp only [List.map_cons, CostedKernel.protocolCost_cons, List.length_cons, hf, ih]
      push_cast
      ring

/-- A list of `n` copies of a cost-1 kernel has total cost `n`. -/
theorem protocolCost_replicate_cost_one (n : Nat) (K : CostedKernel (Deck 99))
    (hK : K.cost = 1) :
    CostedKernel.protocolCost (List.replicate n K) = (n : Rat) := by
  have hmap : (List.replicate n K).map CostedKernel.cost = List.replicate n (1 : Rat) := by
    rw [List.map_replicate, hK]
  rw [CostedKernel.protocolCost, hmap, List.sum_replicate, nsmul_eq_mul, mul_one]

/-- The unit-cost export: the literal protocol's total cost is exactly the
production unit cost of the candidate. -/
theorem mixedPhysicalList_cost (c : MixedCandidate) (hk : ∀ k ∈ c.seq, k ≤ 49) :
    CostedKernel.protocolCost (mixedPhysicalList c hk) = (mixedCostProd c : Rat) := by
  have hE : CostedKernel.protocolCost
      (c.seq.attach.map (fun x => mixedPhysicalExchange x.val (hk x.val x.property))) =
      (c.seq.length : Rat) := by
    have h := protocolCost_map_cost_one c.seq.attach
      (fun x => mixedPhysicalExchange x.val (hk x.val x.property)) (fun _ => rfl)
    rw [List.length_attach] at h
    exact h
  have hL : CostedKernel.protocolCost (List.replicate c.r mixedPhysicalLeftRiffle) =
      (c.r : Rat) := protocolCost_replicate_cost_one c.r mixedPhysicalLeftRiffle rfl
  have hR : CostedKernel.protocolCost (List.replicate c.s mixedPhysicalRightRiffle) =
      (c.s : Rat) := protocolCost_replicate_cost_one c.s mixedPhysicalRightRiffle rfl
  simp only [mixedPhysicalList, CostedKernel.protocolCost_append, hE, hL, hR, mixedCostProd]
  push_cast
  ring

/-! ### Terminal identification (WO4b, guide §4.2)

The terminal leg of the mixed physical protocol — `r` left and `s` right
within-pile binary riffles — is *exactly* the corrected finite kernel
`rhoRoundFiniteCorrectedU` with left labels `2^r` and right labels `2^s`.
The per-row terminal error is therefore the exact product-TV scalar
`productTVNum 50 49 (2^r) (2^s) / productTVDen 50 49 (2^r) (2^s)` of
`rowTV_correctedU_exactProductTV` — the same scalar `mixedCertifiedBudget`
charges, so the terminal leg of `mixedPhysicalList_sound` preserves the
computed bound exactly. -/

theorem mixedTwoPileCap0_val : mixedTwoPileCap (0 : Fin 2) = 50 := by decide

theorem mixedTwoPileCap1_val : mixedTwoPileCap (1 : Fin 2) = 49 := by decide

theorem mixedTwoPileCap_prefix0 : prefixCap 2 mixedTwoPileCap (0 : Fin 2) = 0 := by decide

theorem mixedTwoPileCap_prefix1 : prefixCap 2 mixedTwoPileCap (1 : Fin 2) = 50 := by decide

theorem mixedPileBlock0_mem_iff (x : Fin 99) : x ∈ mixedPileBlock (0 : Fin 2) ↔ x.val < 50 := by
  simp only [mixedPileBlock, memBlockCap_iff, mixedTwoPileCap_prefix0, mixedTwoPileCap0_val]
  omega

theorem mixedPileBlock1_mem_iff (x : Fin 99) : x ∈ mixedPileBlock (1 : Fin 2) ↔ 50 ≤ x.val := by
  simp only [mixedPileBlock, memBlockCap_iff, mixedTwoPileCap_prefix1, mixedTwoPileCap1_val]
  have hlt := x.isLt
  omega

/-- The block enumeration's position value, pile 0: `blockEnumeration 0` sends
`y` to deck position `y.val`. -/
theorem blockEnumeration_val_mixed0 (y : Fin 50) :
    ((blockEnumeration 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) y).val).val = y.val := by
  have h : ((blockEnumeration 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) y).val).val
      = prefixCap 2 mixedTwoPileCap (0 : Fin 2) + y.val := rfl
  rw [h, mixedTwoPileCap_prefix0]
  simp

/-- The block enumeration's position value, pile 1: `blockEnumeration 1` sends
`y` to deck position `50 + y.val`. -/
theorem blockEnumeration_val_mixed1 (y : Fin 49) :
    ((blockEnumeration 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) y).val).val
      = 50 + y.val := by
  have h : ((blockEnumeration 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) y).val).val
      = prefixCap 2 mixedTwoPileCap (1 : Fin 2) + y.val := rfl
  rw [h, mixedTwoPileCap_prefix1]

theorem mixedBlockEnumeration0_apply (y : Fin 50) :
    (blockEnumeration 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) y : Fin 99) =
      leftPosition 99 50 (by norm_num) y := by
  apply Fin.eq_of_val_eq
  rw [blockEnumeration_val_mixed0, leftPosition_val]

theorem mixedBlockEnumeration1_apply (y : Fin 49) :
    (blockEnumeration 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) y : Fin 99) =
      rightPosition 99 50 (by norm_num) y := by
  apply Fin.eq_of_val_eq
  rw [blockEnumeration_val_mixed1, rightPosition_val]

/-- `embed_m` with the right-pile permutation fixed is the identity on right
positions. -/
theorem embed_m_right_id (N m : Nat) (hm : m ≤ N) (σ : Equiv.Perm (Fin m)) (j : Fin (N - m)) :
    embed_m N m hm σ (1 : Equiv.Perm (Fin (N - m)))
      (rightPosition N m hm j) = rightPosition N m hm j := by
  rw [embed_m_right N m hm σ (1 : Equiv.Perm (Fin (N - m))) j]
  have hone : (1 : Equiv.Perm (Fin (N - m))) j = j := rfl
  rw [hone]

/-- `embed_m` with the left-pile permutation fixed is the identity on left
positions. -/
theorem embed_m_left_id (N m : Nat) (hm : m ≤ N) (τ : Equiv.Perm (Fin (N - m))) (i : Fin m) :
    embed_m N m hm (1 : Equiv.Perm (Fin m)) τ (leftPosition N m hm i) = leftPosition N m hm i := by
  rw [embed_m_left N m hm (1 : Equiv.Perm (Fin m)) τ i]
  have hone : (1 : Equiv.Perm (Fin m)) i = i := rfl
  rw [hone]

/-- **Embedding compatibility, pile 0**: the single-pile `embedOneDeck` action
on the left pile *is* the two-pile round embedding with the right pile fixed. -/
theorem mixedEmbed0_eq_roundEmbedMap_one (σ : Equiv.Perm (Fin 50)) :
    embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) σ =
      roundEmbedMap 99 50 (by norm_num) (σ, (1 : Equiv.Perm (Fin 49))) := by
  apply Equiv.ext
  intro x
  show embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) σ x =
    embed_m 99 50 (by norm_num) σ (1 : Equiv.Perm (Fin 49)) x
  by_cases hx : x.val < 50
  · obtain ⟨j, hj⟩ : ∃ j : Fin 50, x = leftPosition 99 50 (by norm_num) j :=
      ⟨⟨x.val, hx⟩, by
        apply Fin.eq_of_val_eq
        rw [leftPosition_val]⟩
    have hL : embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) σ x =
        leftPosition 99 50 (by norm_num) (σ j) := by
      rw [hj, ← mixedBlockEnumeration0_apply j,
        embedOneDeck_eval_subtype 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) σ j]
      exact mixedBlockEnumeration0_apply (σ j)
    have hR : embed_m 99 50 (by norm_num) σ (1 : Equiv.Perm (Fin 49)) x =
        leftPosition 99 50 (by norm_num) (σ j) := by
      rw [hj, embed_m_left 99 50 (by norm_num) σ (1 : Equiv.Perm (Fin 49)) j]
    exact hL.trans hR.symm
  · have hlt := x.isLt
    obtain ⟨j, hj⟩ : ∃ j : Fin 49, x = rightPosition 99 50 (by norm_num) j :=
      ⟨⟨x.val - 50, by omega⟩, by
        apply Fin.eq_of_val_eq
        rw [rightPosition_val]
        show x.val = 50 + (x.val - 50)
        omega⟩
    have hL : embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) σ x = x :=
      embedOneDeck_not_block 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) σ x
        (1 : Fin 2) (by decide)
        (by rw [memBlockCap_iff, mixedTwoPileCap_prefix1, mixedTwoPileCap1_val]; omega)
    have hR : embed_m 99 50 (by norm_num) σ (1 : Equiv.Perm (Fin 49)) x = x := by
      rw [hj]
      exact embed_m_right_id 99 50 (by norm_num) σ j
    exact hL.trans hR.symm

/-- **Embedding compatibility, pile 1**: the mirror of
`mixedEmbed0_eq_roundEmbedMap_one`. -/
theorem mixedEmbed1_eq_roundEmbedMap_one (τ : Equiv.Perm (Fin 49)) :
    embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) τ =
      roundEmbedMap 99 50 (by norm_num) ((1 : Equiv.Perm (Fin 50)), τ) := by
  apply Equiv.ext
  intro x
  show embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) τ x =
    embed_m 99 50 (by norm_num) (1 : Equiv.Perm (Fin 50)) τ x
  by_cases hx : x.val < 50
  · have hL : embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) τ x = x :=
      embedOneDeck_not_block 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) τ x
        (0 : Fin 2) (by decide)
        (by rw [memBlockCap_iff, mixedTwoPileCap_prefix0, mixedTwoPileCap0_val]; omega)
    obtain ⟨j, hj⟩ : ∃ j : Fin 50, x = leftPosition 99 50 (by norm_num) j :=
      ⟨⟨x.val, hx⟩, by
        apply Fin.eq_of_val_eq
        rw [leftPosition_val]⟩
    have hR : embed_m 99 50 (by norm_num) (1 : Equiv.Perm (Fin 50)) τ x = x := by
      rw [hj]
      exact embed_m_left_id 99 50 (by norm_num) τ j
    exact hL.trans hR.symm
  · have hlt := x.isLt
    obtain ⟨j, hj⟩ : ∃ j : Fin 49, x = rightPosition 99 50 (by norm_num) j :=
      ⟨⟨x.val - 50, by omega⟩, by
        apply Fin.eq_of_val_eq
        rw [rightPosition_val]
        show x.val = 50 + (x.val - 50)
        omega⟩
    have hL : embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) τ x =
        rightPosition 99 50 (by norm_num) (τ j) := by
      rw [hj, ← mixedBlockEnumeration1_apply j,
        embedOneDeck_eval_subtype 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) τ j]
      exact mixedBlockEnumeration1_apply (τ j)
    have hR : embed_m 99 50 (by norm_num) (1 : Equiv.Perm (Fin 50)) τ x =
        rightPosition 99 50 (by norm_num) (τ j) := by
      rw [hj, embed_m_right 99 50 (by norm_num) (1 : Equiv.Perm (Fin 50)) τ j]
    exact hL.trans hR.symm

/-- Pushing a tensor law whose second factor is a point mass through a joint map
collapses to mapping the first factor with the second coordinate fixed. -/
theorem distProduct_map_right_pointMass {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α] [Nonempty β]
    (μ : Dist α) (b : β) (f : α × β → γ) :
    (distProduct μ (Dist.pointMass b)).map f = μ.map (fun a => f (a, b)) := by
  ext y
  change Dist.mass ((distProduct μ (Dist.pointMass b)).map f) y =
    Dist.mass (μ.map (fun a => f (a, b))) y
  rw [Dist.map_mass_eq_univ_fiber, Dist.map_mass_eq_univ_fiber]
  rw [show (Finset.univ : Finset (α × β)) =
      (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β) from by
    ext q
    simp [Finset.mem_univ]]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  simp only [distProduct_mass]
  calc (∑ w : β, if f (a, w) = y then Dist.mass μ a * Dist.mass (Dist.pointMass b) w else 0)
      = ∑ w : β, (if w = b then (if f (a, b) = y then Dist.mass μ a else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : w = b
        · subst hw
          rw [Dist.mass_pointMass]
          simp
        · have hpm : Dist.mass (Dist.pointMass b) w = 0 := by
            rw [Dist.mass_pointMass, ite_eq_right hw]
          rw [hpm, mul_zero, ite_eq_right hw]
          split
          · rfl
          · rfl
    _ = if f (a, b) = y then Dist.mass μ a else 0 := by
        simp [Finset.sum_ite_eq']

/-- The left-coordinate mirror of `distProduct_map_right_pointMass`. -/
theorem distProduct_map_left_pointMass {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α] [Nonempty β]
    (ν : Dist β) (a : α) (f : α × β → γ) :
    (distProduct (Dist.pointMass a) ν).map f = ν.map (fun b => f (a, b)) := by
  ext y
  change Dist.mass ((distProduct (Dist.pointMass a) ν).map f) y =
    Dist.mass (ν.map (fun b => f (a, b))) y
  rw [Dist.map_mass_eq_univ_fiber, Dist.map_mass_eq_univ_fiber]
  rw [show (Finset.univ : Finset (α × β)) =
      (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β) from by
    ext q
    simp [Finset.mem_univ]]
  rw [Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [distProduct_mass]
  calc (∑ w : α, if f (w, b) = y then Dist.mass (Dist.pointMass a) w * Dist.mass ν b else 0)
      = ∑ w : α, (if w = a then (if f (a, b) = y then Dist.mass ν b else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : w = a
        · subst hw
          rw [Dist.mass_pointMass]
          simp
        · have hpm : Dist.mass (Dist.pointMass a) w = 0 := by
            rw [Dist.mass_pointMass, ite_eq_right hw]
          rw [hpm, zero_mul, ite_eq_right hw]
          split
          · rfl
          · rfl
    _ = if f (a, b) = y then Dist.mass ν b else 0 := by
        simp [Finset.sum_ite_eq']

/-- The pile-0 binary-riffle noise law *is* the schedule's left noise law.

The calc avoids rewriting inside the map's lambda binder type (which depends on
`mixedTwoPileCap i` and breaks `rw`'s motive) and avoids mismatched map
carriers (which break `rw`'s post-rewrite `rfl`): the carrier normalizes
first by definitional reduction (`rfl` — no motive check), so the function
swap below is a rewrite between two maps over the same `Perm (Fin 50)`
carrier. -/
theorem mixedPhysicalPileNoise0_eq_leftNoiseLaw :
    physicalPileNoise 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) 2 (by norm_num) =
      RiffleSchedule.leftNoiseLaw 99 50 (by norm_num) (by norm_num) (by norm_num) := by
  have hpos : (0 : Nat) < 2 := by norm_num
  have h50 : (50 : Nat) ≤ 99 := by norm_num
  have h50' : (0 : Nat) < 50 := by norm_num
  have h49 : (0 : Nat) < 49 := by norm_num
  have hfun : (fun q : Equiv.Perm (Fin 50) =>
      embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) q) =
      (fun σ : Equiv.Perm (Fin 50) =>
        roundEmbedMap 99 50 h50 (σ, (1 : Equiv.Perm (Fin 49)))) := by
    funext σ
    exact mixedEmbed0_eq_roundEmbedMap_one σ
  calc physicalPileNoise 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) 2 hpos
      = (localPull (mixedTwoPileCap (0 : Fin 2)) 2 hpos).map
          (fun q : Equiv.Perm (Fin (mixedTwoPileCap (0 : Fin 2))) =>
            embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) q) := rfl
    _ = (BinaryStableSort.pullLaw 50 2 hpos h50').map
          (fun q : Equiv.Perm (Fin 50) =>
            embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) q) := rfl
    _ = (BinaryStableSort.pullLaw 50 2 hpos h50').map
          (fun σ : Equiv.Perm (Fin 50) =>
            roundEmbedMap 99 50 h50 (σ, (1 : Equiv.Perm (Fin 49)))) := by
        rw [hfun]
    _ = (distProduct (BinaryStableSort.pullLaw 50 2 hpos h50')
          (Dist.pointMass (1 : Equiv.Perm (Fin 49)))).map
          (roundEmbedMap 99 50 h50) := by
        rw [distProduct_map_right_pointMass]
    _ = RiffleSchedule.leftNoiseLaw 99 50 h50 h50' h49 := rfl

/-- The pile-1 binary-riffle noise law *is* the schedule's right noise law
(same motive-safe calc shape as the pile-0 version). -/
theorem mixedPhysicalPileNoise1_eq_rightNoiseLaw :
    physicalPileNoise 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) 2 (by norm_num) =
      RiffleSchedule.rightNoiseLaw 99 50 (by norm_num) (by norm_num) (by norm_num) := by
  have hpos : (0 : Nat) < 2 := by norm_num
  have h50 : (50 : Nat) ≤ 99 := by norm_num
  have h50' : (0 : Nat) < 50 := by norm_num
  have h49 : (0 : Nat) < 49 := by norm_num
  have hfun : (fun q : Equiv.Perm (Fin 49) =>
      embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) q) =
      (fun τ : Equiv.Perm (Fin 49) =>
        roundEmbedMap 99 50 h50 ((1 : Equiv.Perm (Fin 50)), τ)) := by
    funext τ
    exact mixedEmbed1_eq_roundEmbedMap_one τ
  calc physicalPileNoise 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) 2 hpos
      = (localPull (mixedTwoPileCap (1 : Fin 2)) 2 hpos).map
          (fun q : Equiv.Perm (Fin (mixedTwoPileCap (1 : Fin 2))) =>
            embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) q) := rfl
    _ = (BinaryStableSort.pullLaw 49 2 hpos h49).map
          (fun q : Equiv.Perm (Fin 49) =>
            embedOneDeck 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) q) := rfl
    _ = (BinaryStableSort.pullLaw 49 2 hpos h49).map
          (fun τ : Equiv.Perm (Fin 49) =>
            roundEmbedMap 99 50 h50 ((1 : Equiv.Perm (Fin 50)), τ)) := by
        rw [hfun]
    _ = (distProduct (Dist.pointMass (1 : Equiv.Perm (Fin 50)))
          (BinaryStableSort.pullLaw 49 2 hpos h49)).map
          (roundEmbedMap 99 50 h50) := by
        rw [distProduct_map_left_pointMass]
    _ = RiffleSchedule.rightNoiseLaw 99 50 h50 h50' h49 := rfl

/-- One literal left-riffle step *is* one schedule left-riffle step. -/
theorem mixedPhysicalLeftRiffle_step_eq :
    mixedPhysicalLeftRiffle.step =
      RiffleSchedule.leftRiffleKernel 99 50 (by norm_num) (by norm_num) (by norm_num) := by
  show permutationActionKernel
      (physicalPileNoise 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) 2 (by norm_num)) =
    permutationActionKernel
      (RiffleSchedule.leftNoiseLaw 99 50 (by norm_num) (by norm_num) (by norm_num))
  congr 1
  exact mixedPhysicalPileNoise0_eq_leftNoiseLaw

/-- One literal right-riffle step *is* one schedule right-riffle step. -/
theorem mixedPhysicalRightRiffle_step_eq :
    mixedPhysicalRightRiffle.step =
      RiffleSchedule.rightRiffleKernel 99 50 (by norm_num) (by norm_num) (by norm_num) := by
  show permutationActionKernel
      (physicalPileNoise 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) 2 (by norm_num)) =
    permutationActionKernel
      (RiffleSchedule.rightNoiseLaw 99 50 (by norm_num) (by norm_num) (by norm_num))
  congr 1
  exact mixedPhysicalPileNoise1_eq_rightNoiseLaw

/-- `K` first, then `n` copies of `K`, is `compPow K (n + 1)`. -/
theorem mixedComp_compPow {α : Type*} (K : FiniteKernel α α) (n : Nat) :
    FiniteKernel.comp K (FiniteKernel.compPow K n) = FiniteKernel.compPow K (n + 1) := by
  induction n with
  | zero =>
    simp [FiniteKernel.compPow_succ]
  | succ n ih =>
    show FiniteKernel.comp K (FiniteKernel.compPow K (n + 1)) = FiniteKernel.compPow K (n + 2)
    rw [FiniteKernel.compPow_succ]
    rw [← FiniteKernel.comp_assoc]
    rw [ih]
    rfl

/-- A list of `n` copies of a costed kernel executes as the `n`-th power of its
step kernel. -/
theorem kernelOfCosted_replicate {α : Type*} (K : CostedKernel α) (n : Nat) :
    ProtocolCertificate.kernelOfCosted (List.replicate n K) = FiniteKernel.compPow K.step n := by
  induction n with
  | zero =>
    simp [ProtocolCertificate.kernelOfCosted_nil, FiniteKernel.compPow_zero]
  | succ n ih =>
    rw [List.replicate_succ, ProtocolCertificate.kernelOfCosted_cons, ih]
    exact mixedComp_compPow K.step n

/-- **The terminal kernel identity.**  The terminal leg of the mixed physical
protocol — `r` literal left riffles then `s` literal right riffles — is exactly
the corrected finite kernel with left labels `2^r` and right labels `2^s`, the
kernel `rowTV_correctedU_exactProductTV` bounds row-wise against the ideal. -/
theorem mixedTerminalKernel_eq_correctedU (c : MixedCandidate) :
    ProtocolCertificate.kernelOfCosted
        (List.replicate c.r mixedPhysicalLeftRiffle ++
          List.replicate c.s mixedPhysicalRightRiffle) =
      permutationActionKernel
        (rhoRoundFiniteCorrectedU 99 50 (by norm_num) (by norm_num) (by norm_num)
          (2 ^ c.r) (pow_pos (by norm_num) c.r) (2 ^ c.s) (pow_pos (by norm_num) c.s)) := by
  rw [kernelOfCosted_append, kernelOfCosted_replicate, kernelOfCosted_replicate]
  rw [mixedPhysicalLeftRiffle_step_eq, mixedPhysicalRightRiffle_step_eq]
  show RiffleSchedule.leftRightsComposite 99 50 (by norm_num) (by norm_num) (by norm_num)
    c.r c.s = _
  exact RiffleSchedule.leftRightsComposite_eq_correctedU 99 50 (by norm_num) (by norm_num)
    (by norm_num) c.r c.s

/-- **The terminal row bound.**  Every row of the terminal leg of the mixed
physical protocol is within the exact product-TV scalar of the corresponding
row of the ideal reset — the bound `mixedCertifiedBudget` charges, with no
collision-sum slack. -/
theorem mixedTerminal_rowTV_le (c : MixedCandidate) (x : Deck 99) :
    Dist.tv
      (ProtocolCertificate.kernelOfCosted
          (List.replicate c.r mixedPhysicalLeftRiffle ++
            List.replicate c.s mixedPhysicalRightRiffle) x)
      (permutationActionKernel Gate6Crux.rho99Ideal x) ≤
      (productTVNum 50 49 (2 ^ c.r) (2 ^ c.s) : Rat) /
        productTVDen 50 49 (2 ^ c.r) (2 ^ c.s) := by
  rw [mixedTerminalKernel_eq_correctedU c]
  exact TerminalReset.rowTV_correctedU_exactProductTV x (2 ^ c.r) (2 ^ c.s)
    (pow_pos (by norm_num) c.r) (pow_pos (by norm_num) c.s)

end FiniteDeck
end Shufflemath