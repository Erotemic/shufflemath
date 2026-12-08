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

end FiniteDeck
end Shufflemath