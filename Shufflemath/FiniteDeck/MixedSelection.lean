module

public import Shufflemath.FiniteDeck.MixedAllStart
public import Shufflemath.FiniteDeck.MixedPhysical
public import Shufflemath.FiniteDeck.MixedOptimizer
public import Shufflemath.FiniteDeck.MixedPrefixBridge
public import Shufflemath.Cost
public import Shufflemath.GSR
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open MixedOptimizer

/-!
# Production selection and the weighted-cost variant (finish guide §2)

`MixedOptimizer` already proves the generic fold engine (`gFold`/`gFolds`/
`gBest`), its soundness (`gFolds_spec`), the Pareto frontier API, and the
nonemptiness of the production selection (`gBest_production_nonempty`).  This
module **instantiates** those exports on the actual 7,744-candidate production
domain and combines them with the all-start physical certificate of
`MixedAllStart`:

* **Production selection.**  `gFolds_spec` instantiated with `acc = none`,
  `mixedProdBetter`, `mixedCostProd`, `mixedFeasibleProd`, and the production
  domain.  The two cost implications are `Nat.le_of_lt` and
  `Nat.le_of_not_gt`.  Optimality is claimed **only over the certified
  feasible candidates** (domain membership plus certified budget below
  `1/1000`) — not over actual total variation.
* **Selection certificate.**  The selected candidate, executed as the literal
  mixed physical protocol, drives **every** deterministic start deck within
  `1/1000` of uniform at exactly the production unit cost
  (`mixedProd_selected_allStart_certificate`, `gBest_production_selected`).
* **Pareto frontier.**  `gParetoFrontier_iff` instantiated on the production
  domain with the certified budget as the scalar bound; frontier candidates
  inherit the all-start certificate.
* **Weighted-cost variant.**  Declared nonnegative rational weights
  (`WeightedCost`: exchange base, per-card, riffle), the weighted cost
  `Σ_k (base + k·perCard) + (r + s)·riffle`, and the same fold engine with the
  cost codomain generalized to a linear order (`gFolds_spec_ordered`) — no new
  optimizer.  The weighted protocol attaches the weighted costs to the
  **same literal step kernels**: `kernelOfCosted_mixedPhysicalListW` proves
  the execution is identical and `protocolCost_mixedPhysicalListW` proves the
  cost matches the declared weighted sum.
-/

section ProdSelection

/-- Every exchange size of a candidate in the production mixed domain is at
most 49: the declared sizes are 24, 25, 26, and the smaller pile holds 49
cards. -/
theorem mixedProdSeq_le_49 (c : MixedCandidate)
    (hmem : c ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23) :
    ∀ k ∈ c.seq, k ≤ 49 := by
  intro k hkm
  have hsizes : k ∈ ([24, 25, 26] : List Nat) := seq_of_mem_mixedDomain hmem k hkm
  simp at hsizes
  omega

/-- The production preference is cost-monotone (forward implication): a
strictly preferred candidate has no larger production unit cost. -/
theorem mixedProdBetter_le (a b : MixedCandidate) (h : mixedProdBetter a b) :
    mixedCostProd a ≤ mixedCostProd b :=
  Nat.le_of_lt h

/-- The production preference is cost-monotone (converse implication): a
candidate that is not strictly preferred has cost at least the other's. -/
theorem mixedProdBetter_not_le (a b : MixedCandidate) (h : ¬ mixedProdBetter a b) :
    mixedCostProd b ≤ mixedCostProd a :=
  Nat.le_of_not_gt h

/-- The production domain has exactly 7,744 candidates. -/
theorem mixedProd_domain_card :
    (mixedDomain 4 [24, 25, 26] 16 23 16 23).length = 7744 :=
  card_mixedDomain_7744

/-- **Production selection specification.**  The candidate returned by the
generic fold over the 7,744-candidate production domain (instantiated with
`acc = none`, `mixedProdBetter`, `mixedCostProd`, `mixedFeasibleProd`) is
certified feasible, lies in the domain, and has minimal production unit cost
**among the certified feasible candidates**.  The optimality claim is over
the certified-budget feasibility test only — not over actual total variation
of unconstrained candidates. -/
theorem gBest_production_spec :
    ∀ y, gBest mixedProdBetter mixedFeasibleProd
        (mixedDomain 4 [24, 25, 26] 16 23 16 23) = some y →
      y ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23 ∧
      mixedFeasibleProd y ∧
      ∀ b, b ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23 →
        mixedFeasibleProd b → mixedCostProd y ≤ mixedCostProd b := by
  intro y hy
  have hspec := gFolds_spec mixedProdBetter mixedCostProd
    mixedProdBetter_le mixedProdBetter_not_le
    mixedFeasibleProd (mixedDomain 4 [24, 25, 26] 16 23 16 23) none
    (fun _ h => by cases h) y hy
  simp only [Option.toList_none, List.nil_append] at hspec
  exact hspec

/-- **The production selection certificate.**  A certified feasible domain
candidate, executed as the literal mixed physical protocol, drives **every**
deterministic start deck within `1/1000` of uniform, at exactly the production
unit cost. -/
theorem mixedProd_selected_allStart_certificate (c : MixedCandidate)
    (hmem : c ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23)
    (hfeas : mixedFeasibleProd c) (d : Deck 99) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (ProtocolCertificate.kernelOfCosted
          (mixedPhysicalList c (mixedProdSeq_le_49 c hmem))))
        (GSR.uniformDist (Deck 99)) < 1 / 1000
      ∧ CostedKernel.protocolCost
          (mixedPhysicalList c (mixedProdSeq_le_49 c hmem)) = (mixedCostProd c : Rat) :=
  mixedPhysicalList_allStart_certificate c (mixedProdSeq_le_49 c hmem) hfeas d

/-- **The production selection, with its full certificate.**  There is a
candidate selected by the generic production fold; it is certified feasible,
has minimal production unit cost among all certified feasible candidates of
the 7,744-candidate domain, and its literal physical protocol has all-start
total variation below `1/1000` at exactly the production unit cost. -/
theorem gBest_production_selected :
    ∃ (y : MixedCandidate) (hmem : y ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23),
      gBest mixedProdBetter mixedFeasibleProd
          (mixedDomain 4 [24, 25, 26] 16 23 16 23) = some y ∧
      mixedFeasibleProd y ∧
      (∀ b, b ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23 →
        mixedFeasibleProd b → mixedCostProd y ≤ mixedCostProd b) ∧
      (∀ d : Deck 99,
        Dist.tv (FiniteKernel.apply (Dist.pointMass d)
            (ProtocolCertificate.kernelOfCosted
              (mixedPhysicalList y (mixedProdSeq_le_49 y hmem))))
          (GSR.uniformDist (Deck 99)) < 1 / 1000
        ∧ CostedKernel.protocolCost
            (mixedPhysicalList y (mixedProdSeq_le_49 y hmem)) = (mixedCostProd y : Rat)) := by
  obtain ⟨y, hy⟩ := gBest_production_nonempty
  have hspec := gFolds_spec mixedProdBetter mixedCostProd
    mixedProdBetter_le mixedProdBetter_not_le
    mixedFeasibleProd (mixedDomain 4 [24, 25, 26] 16 23 16 23) none
    (fun _ h => by cases h) y hy
  simp only [Option.toList_none, List.nil_append] at hspec
  exact ⟨y, hspec.1, hy, hspec.2.1, hspec.2.2,
    fun d => mixedProd_selected_allStart_certificate y hspec.1 hspec.2.1 d⟩

end ProdSelection

section ParetoFrontier

/-- **The production Pareto frontier characterization.**  A candidate is on
the frontier of the production domain (unit cost `mixedCostProd`, certified
bound `mixedCertifiedBudget`) exactly when it is a feasible domain candidate
that no other feasible domain candidate strictly dominates on the pair
`(cost, bound)`. -/
theorem gParetoFrontier_production_iff (x : MixedCandidate) :
    x ∈ gParetoFrontier mixedCostProd mixedCertifiedBudget mixedFeasibleProd
        (mixedDomain 4 [24, 25, 26] 16 23 16 23) ↔
      x ∈ (mixedDomain 4 [24, 25, 26] 16 23 16 23).filter mixedFeasibleProd ∧
      ¬ ∃ y ∈ (mixedDomain 4 [24, 25, 26] 16 23 16 23).filter mixedFeasibleProd,
        gParetoDominates mixedCostProd mixedCertifiedBudget y x :=
  gParetoFrontier_iff mixedCostProd mixedCertifiedBudget mixedFeasibleProd

/-- Every production frontier candidate is a feasible domain candidate. -/
theorem gParetoFrontier_production_feasible (x : MixedCandidate)
    (hx : x ∈ gParetoFrontier mixedCostProd mixedCertifiedBudget mixedFeasibleProd
      (mixedDomain 4 [24, 25, 26] 16 23 16 23)) :
    x ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23 ∧ mixedFeasibleProd x := by
  have h := (gParetoFrontier_mem mixedCostProd mixedCertifiedBudget mixedFeasibleProd hx).1
  rw [List.mem_filter] at h
  rw [decide_eq_true_iff] at h
  exact h

/-- A production frontier candidate's literal protocol drives every start deck
within `1/1000` of uniform at exactly the production unit cost. -/
theorem gParetoFrontier_production_certificate (x : MixedCandidate)
    (hx : x ∈ gParetoFrontier mixedCostProd mixedCertifiedBudget mixedFeasibleProd
      (mixedDomain 4 [24, 25, 26] 16 23 16 23)) (d : Deck 99) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (ProtocolCertificate.kernelOfCosted
          (mixedPhysicalList x
            (mixedProdSeq_le_49 x (gParetoFrontier_production_feasible x hx).1))))
        (GSR.uniformDist (Deck 99)) < 1 / 1000
      ∧ CostedKernel.protocolCost
          (mixedPhysicalList x
            (mixedProdSeq_le_49 x (gParetoFrontier_production_feasible x hx).1))
        = (mixedCostProd x : Rat) :=
  mixedProd_selected_allStart_certificate x
    (gParetoFrontier_production_feasible x hx).1
    (gParetoFrontier_production_feasible x hx).2 d

end ParetoFrontier

section OrderedSpec

private theorem gFolds_cons_sel {α : Type*} (better : α → α → Prop) [DecidableRel better]
    (feas : α → Prop) [DecidablePred feas] (acc : Option α) (c : α) (rest : List α) :
    gFolds better feas acc (c :: rest) =
      gFolds better feas (gFold better feas acc c) rest := by
  simp [gFolds]

/-- **Generic fold soundness, linearly ordered cost.**  The same fold
specification as `MixedOptimizer.gFolds_spec` with the cost codomain
generalized from `Nat` to any linear order, so exact rational weighted costs
can be used without a new optimizer: if the fold returns `some x`, then `x`
is feasible, in the accumulated list, and no feasible candidate in the
accumulated list has lower cost than `x`. -/
theorem gFolds_spec_ordered {α β : Type*} [LinearOrder β]
    (better : α → α → Prop) [DecidableRel better] (cost : α → β)
    (better_le : ∀ a b, better a b → cost a ≤ cost b)
    (better_not_le : ∀ a b, ¬ better a b → cost b ≤ cost a)
    (feas : α → Prop) [DecidablePred feas] (cs : List α) (acc : Option α)
    (hacc_feas : ∀ a, acc = some a → feas a) :
    ∀ x, gFolds better feas acc cs = some x →
      x ∈ acc.toList ++ cs ∧ feas x ∧
      ∀ b, b ∈ acc.toList ++ cs → feas b → cost x ≤ cost b := by
  induction cs generalizing acc hacc_feas with
  | nil =>
      intro x h
      cases acc with
      | none =>
          simp only [gFolds] at h
          cases h
      | some a =>
          simp only [gFolds] at h
          injection h with h'
          subst h'
          have hf : feas a := hacc_feas a rfl
          refine ⟨by simp, hf, ?_⟩
          intro b hb _
          simp only [Option.toList_some, List.append_nil, List.mem_singleton] at hb
          subst hb
          exact le_refl _
  | cons c rest ih =>
      intro x h
      rw [gFolds_cons_sel] at h
      cases acc with
      | none =>
          by_cases hcert : feas c
          · simp only [gFold, hcert, ite_true] at h
            have hh := ih (some c) (fun a' h' => by cases h'; exact hcert) x h
            refine ⟨by
              have hh1 : x ∈ (some c).toList ++ rest := hh.1
              rw [Option.toList_some] at hh1
              have hh2 : x ∈ c :: rest := by rwa [List.singleton_append] at hh1
              simp only [Option.toList_none, List.nil_append]
              exact hh2, hh.2.1, ?_⟩
            intro b hb hb_cert
            simp only [Option.toList_none, List.nil_append] at hb
            rw [List.mem_cons] at hb
            rcases hb with (hbc | hr)
            · have hb_mem : c ∈ (some c).toList ++ rest := by
                rw [Option.toList_some, List.singleton_append, List.mem_cons]
                exact Or.inl rfl
              have hle : cost x ≤ cost c := hh.2.2 c hb_mem hcert
              rwa [← hbc] at hle
            · exact hh.2.2 b (by
                rw [Option.toList_some, List.singleton_append, List.mem_cons]
                exact Or.inr hr) hb_cert
          · simp only [gFold, hcert, ite_false] at h
            have hh := ih none (by simp) x h
            refine ⟨by
              have hh1 : x ∈ none.toList ++ rest := hh.1
              simp only [Option.toList_none, List.nil_append] at hh1
              simp only [Option.toList_none, List.nil_append]
              exact List.mem_cons_of_mem _ hh1, hh.2.1, ?_⟩
            intro b hb hb_cert
            simp only [Option.toList_none, List.nil_append] at hb
            rw [List.mem_cons] at hb
            rcases hb with (hbc | hr)
            · rw [hbc] at hb_cert
              exact absurd hb_cert hcert
            · exact hh.2.2 b hr hb_cert
      | some a =>
        by_cases hcond : feas c ∧ better c a
        · simp only [gFold, hcond, and_true, ite_true] at h
          have hf : feas c := hcond.1
          have hh := ih (some c) (fun a' h' => by cases h'; exact hf) x h
          refine ⟨by
            have hh1 : x ∈ (some c).toList ++ rest := hh.1
            rw [Option.toList_some] at hh1
            have hh2 : x ∈ c :: rest := by rwa [List.singleton_append] at hh1
            rw [Option.toList_some, List.mem_append]
            exact Or.inr hh2, hh.2.1, ?_⟩
          intro b hb hb_cert
          rw [Option.toList_some, List.mem_append, List.mem_singleton, List.mem_cons] at hb
          rcases hb with (hxa | (hxc | hr))
          · rw [hxa]
            have hle1 : cost x ≤ cost c := hh.2.2 c (by
              rw [Option.toList_some, List.singleton_append, List.mem_cons]
              exact Or.inl rfl) hf
            exact hle1.trans (better_le c a hcond.2)
          · rw [hxc]
            exact hh.2.2 c (by
              rw [Option.toList_some, List.singleton_append, List.mem_cons]
              exact Or.inl rfl) hf
          · exact hh.2.2 b (by
              rw [Option.toList_some, List.singleton_append, List.mem_cons]
              exact Or.inr hr) hb_cert
        · simp only [gFold, hcond, ite_false] at h
          have hh := ih (some a) hacc_feas x h
          refine ⟨by
            have hh1 : x ∈ (some a).toList ++ rest := hh.1
            simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hh1
            rw [Option.toList_some, List.mem_append, List.mem_singleton]
            rw [List.mem_cons]
            rcases hh1 with (hxa | hr)
            · exact Or.inl hxa
            · exact Or.inr (Or.inr hr), hh.2.1, ?_⟩
          intro b hb hb_cert
          rw [Option.toList_some, List.mem_append, List.mem_singleton, List.mem_cons] at hb
          rcases hb with (hxa | (hxc | hr))
          · rw [hxa]
            exact hh.2.2 a (by
              rw [Option.toList_some, List.singleton_append, List.mem_cons]
              exact Or.inl rfl) (hacc_feas a rfl)
          · by_cases hc : feas c
            · have hnot : ¬ better c a := by
                intro h
                exact hcond ⟨hc, h⟩
              have hle : cost a ≤ cost c := better_not_le c a hnot
              have hle_a : cost x ≤ cost a := hh.2.2 a (by
                rw [Option.toList_some, List.singleton_append, List.mem_cons]
                exact Or.inl rfl) (hacc_feas a rfl)
              have hle_c : cost x ≤ cost c := hle_a.trans hle
              rwa [← hxc] at hle_c
            · rw [hxc] at hb_cert
              exact absurd hb_cert hc
          · exact hh.2.2 b (by
              rw [Option.toList_some, List.singleton_append, List.mem_cons]
              exact Or.inr hr) hb_cert

end OrderedSpec

section WeightedCost

/-- **Declared nonnegative rational weights** for the weighted-cost variant of
the mixed protocol: an exchange base cost, a per-exchanged-card cost, and a
per-riffle cost.  All three are required nonnegative, and the arithmetic is
exact (`Rat`), so no floating-point or scaling approximation enters. -/
structure WeightedCost where
  base : Rat
  perCard : Rat
  riffle : Rat
  base_nonneg : 0 ≤ base
  perCard_nonneg : 0 ≤ perCard
  riffle_nonneg : 0 ≤ riffle

/-- The weighted cost of a candidate: `Σ_{k ∈ seq} (base + k·perCard) +
(r + s)·riffle`, in exact rational arithmetic, summed over the attached
exchange list so it matches the protocol's cost list definitionally. -/
def mixedWeightedCost (w : WeightedCost) (c : MixedCandidate) : Rat :=
  (c.seq.attach.map (fun x => w.base + (x.val : Rat) * w.perCard)).sum +
    ((c.r + c.s : Nat) : Rat) * w.riffle

/-- Weighted preference: strictly lower weighted cost. -/
def mixedWeightedBetter (w : WeightedCost) (x y : MixedCandidate) : Prop :=
  mixedWeightedCost w x < mixedWeightedCost w y

instance (w : WeightedCost) : DecidableRel (mixedWeightedBetter w) := by
  intro x y
  show Decidable (mixedWeightedCost w x < mixedWeightedCost w y)
  infer_instance

/-- The weighted preference is cost-monotone (forward implication). -/
theorem mixedWeightedBetter_le (w : WeightedCost) (a b : MixedCandidate)
    (h : mixedWeightedBetter w a b) : mixedWeightedCost w a ≤ mixedWeightedCost w b :=
  le_of_lt h

/-- The weighted preference is cost-monotone (converse implication). -/
theorem mixedWeightedBetter_not_le (w : WeightedCost) (a b : MixedCandidate)
    (h : ¬ mixedWeightedBetter w a b) : mixedWeightedCost w b ≤ mixedWeightedCost w a :=
  le_of_not_gt h

/-- **Weighted production selection specification.**  The same fold engine over
the same 7,744-candidate production domain, now with exact rational weighted
costs via the linear-order generalization `gFolds_spec_ordered` — no new
optimizer.  The selected candidate is certified feasible and has minimal
weighted cost among all certified feasible candidates. -/
theorem gBest_weighted_spec (w : WeightedCost) :
    ∀ y, gBest (mixedWeightedBetter w) mixedFeasibleProd
        (mixedDomain 4 [24, 25, 26] 16 23 16 23) = some y →
      y ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23 ∧
      mixedFeasibleProd y ∧
      ∀ b, b ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23 →
        mixedFeasibleProd b → mixedWeightedCost w y ≤ mixedWeightedCost w b := by
  intro y hy
  have hspec := gFolds_spec_ordered (mixedWeightedBetter w) (mixedWeightedCost w)
    (fun _ _ h => mixedWeightedBetter_le w _ _ h)
    (fun _ _ h => mixedWeightedBetter_not_le w _ _ h)
    mixedFeasibleProd (mixedDomain 4 [24, 25, 26] 16 23 16 23) none
    (fun _ h => by cases h) y hy
  simp only [Option.toList_none, List.nil_append] at hspec
  exact hspec

/-- The weighted selection is nonempty: feasibility does not depend on the
weights, so the same feasible production candidate witnesses it. -/
theorem gBest_weighted_nonempty (w : WeightedCost) :
    ∃ y, gBest (mixedWeightedBetter w) mixedFeasibleProd
        (mixedDomain 4 [24, 25, 26] 16 23 16 23) = some y :=
  exists_some_of_mem_feasible (mixedWeightedBetter w) mixedFeasibleProd
    (mixedDomain 4 [24, 25, 26] 16 23 16 23)
    { seq := [25, 25, 25], r := 16, s := 16 }
    (by apply mem_mixedDomain_of_seq (by decide) (by decide) (by decide) (by decide))
    (by exact mixedProduction_accept_three_exchanges)

/-- One physical exchange of size `k` carrying the **declared weighted cost**
`base + k·perCard` instead of the unit cost.  The step kernel is the *same
literal* physical fixed-pair exchange kernel as `mixedPhysicalExchange`. -/
noncomputable def mixedPhysicalExchangeW (w : WeightedCost) (k : Nat) (hk : k ≤ 49) :
    CostedKernel (Deck 99) where
  step := (mixedPhysicalExchange k hk).step
  cost := w.base + (k : Rat) * w.perCard
  cost_nonneg :=
    add_nonneg w.base_nonneg (mul_nonneg (Nat.cast_nonneg k) w.perCard_nonneg)

/-- One left riffle carrying the declared riffle weight; the *same literal*
step kernel as `mixedPhysicalLeftRiffle`. -/
noncomputable def mixedPhysicalLeftRiffleW (w : WeightedCost) : CostedKernel (Deck 99) where
  step := mixedPhysicalLeftRiffle.step
  cost := w.riffle
  cost_nonneg := w.riffle_nonneg

/-- One right riffle carrying the declared riffle weight; the *same literal*
step kernel as `mixedPhysicalRightRiffle`. -/
noncomputable def mixedPhysicalRightRiffleW (w : WeightedCost) : CostedKernel (Deck 99) where
  step := mixedPhysicalRightRiffle.step
  cost := w.riffle
  cost_nonneg := w.riffle_nonneg

/-- **The weighted mixed physical protocol.**  The same literal execution as
`mixedPhysicalList` — the same exchange step kernels in the same order, then
the same `r` left and `s` right riffle steps — with the declared weighted
costs attached. -/
noncomputable def mixedPhysicalListW (w : WeightedCost) (c : MixedCandidate)
    (hk : ∀ k ∈ c.seq, k ≤ 49) : List (CostedKernel (Deck 99)) :=
  c.seq.attach.map (fun x => mixedPhysicalExchangeW w x.val (hk x.val x.property)) ++
    List.replicate c.r (mixedPhysicalLeftRiffleW w) ++
    List.replicate c.s (mixedPhysicalRightRiffleW w)

/-- A list of constant `1`s sums to its length (exact rational cast). -/
theorem sum_map_const_one {α : Type*} (l : List α) :
    (l.map (fun _ => (1 : Rat))).sum = (l.length : Rat) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      push_cast
      ring

/-- **Same execution.**  The weighted protocol's executed kernel is exactly the
plain protocol's kernel: the weighted costs ride on the *same literal step
kernels*, so the Markov chain is unchanged. -/
theorem kernelOfCosted_mixedPhysicalListW (w : WeightedCost) (c : MixedCandidate)
    (hk : ∀ k ∈ c.seq, k ≤ 49) :
    ProtocolCertificate.kernelOfCosted (mixedPhysicalListW w c hk) =
      ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk) := by
  have hmain : (mixedPhysicalListW w c hk).map CostedKernel.step =
      (mixedPhysicalList c hk).map CostedKernel.step := by
    have hE : (c.seq.attach.map
        (fun x => mixedPhysicalExchangeW w x.val (hk x.val x.property))).map CostedKernel.step =
      (c.seq.attach.map
        (fun x => mixedPhysicalExchange x.val (hk x.val x.property))).map CostedKernel.step := by
      simp only [List.map_map]
      congr 1
    have hL : (List.replicate c.r (mixedPhysicalLeftRiffleW w)).map CostedKernel.step =
      (List.replicate c.r mixedPhysicalLeftRiffle).map CostedKernel.step := by
      have h : (mixedPhysicalLeftRiffleW w).step = mixedPhysicalLeftRiffle.step := rfl
      simp only [List.map_replicate, h]
    have hR : (List.replicate c.s (mixedPhysicalRightRiffleW w)).map CostedKernel.step =
      (List.replicate c.s mixedPhysicalRightRiffle).map CostedKernel.step := by
      have h : (mixedPhysicalRightRiffleW w).step = mixedPhysicalRightRiffle.step := rfl
      simp only [List.map_replicate, h]
    simp only [mixedPhysicalListW, mixedPhysicalList, List.map_append, hE, hL, hR]
  simp only [ProtocolCertificate.kernelOfCosted, hmain]

/-- **Matching cost.**  The weighted protocol's `protocolCost` is exactly the
declared weighted sum `Σ_k (base + k·perCard) + (r + s)·riffle`. -/
theorem protocolCost_mixedPhysicalListW (w : WeightedCost) (c : MixedCandidate)
    (hk : ∀ k ∈ c.seq, k ≤ 49) :
    CostedKernel.protocolCost (mixedPhysicalListW w c hk) = mixedWeightedCost w c := by
  have hE : (c.seq.attach.map
      (fun x => mixedPhysicalExchangeW w x.val (hk x.val x.property))).map CostedKernel.cost =
    c.seq.attach.map (fun x => w.base + (x.val : Rat) * w.perCard) := by
    simp only [List.map_map]
    congr 1
  have hL : (List.replicate c.r (mixedPhysicalLeftRiffleW w)).map CostedKernel.cost =
    List.replicate c.r w.riffle := by
    have h : (mixedPhysicalLeftRiffleW w).cost = w.riffle := rfl
    rw [List.map_replicate, h]
  have hR : (List.replicate c.s (mixedPhysicalRightRiffleW w)).map CostedKernel.cost =
    List.replicate c.s w.riffle := by
    have h : (mixedPhysicalRightRiffleW w).cost = w.riffle := rfl
    rw [List.map_replicate, h]
  simp only [CostedKernel.protocolCost, mixedPhysicalListW, List.map_append,
    List.sum_append, hE, hL, hR, List.sum_replicate, nsmul_eq_mul, mixedWeightedCost]
  rw [Nat.cast_add]
  ring

/-- **Weighted production selection, with its full certificate.**  For every
declared nonnegative weight triple there is a candidate selected by the
weighted fold over the production domain; it is certified feasible, has
minimal weighted cost among all certified feasible candidates, and the
weighted-cost protocol — the *same literal execution* as the plain protocol —
drives every deterministic start deck within `1/1000` of uniform at exactly
the declared weighted cost. -/
theorem gBest_weighted_selected (w : WeightedCost) :
    ∃ (y : MixedCandidate) (hmem : y ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23),
      gBest (mixedWeightedBetter w) mixedFeasibleProd
          (mixedDomain 4 [24, 25, 26] 16 23 16 23) = some y ∧
      mixedFeasibleProd y ∧
      (∀ b, b ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23 →
        mixedFeasibleProd b → mixedWeightedCost w y ≤ mixedWeightedCost w b) ∧
      (∀ d : Deck 99,
        Dist.tv (FiniteKernel.apply (Dist.pointMass d)
            (ProtocolCertificate.kernelOfCosted
              (mixedPhysicalListW w y (mixedProdSeq_le_49 y hmem))))
          (GSR.uniformDist (Deck 99)) < 1 / 1000
        ∧ CostedKernel.protocolCost
            (mixedPhysicalListW w y (mixedProdSeq_le_49 y hmem)) = mixedWeightedCost w y) := by
  obtain ⟨y, hy⟩ := gBest_weighted_nonempty w
  obtain ⟨hdom, hfeas, hopt⟩ := gBest_weighted_spec w y hy
  refine ⟨y, hdom, hy, hfeas, hopt, ?_⟩
  intro d
  have hcert := mixedProd_selected_allStart_certificate y hdom hfeas d
  have hkern := kernelOfCosted_mixedPhysicalListW w y (mixedProdSeq_le_49 y hdom)
  refine ⟨?_, ?_⟩
  · rw [hkern]
    exact hcert.1
  · exact protocolCost_mixedPhysicalListW w y (mixedProdSeq_le_49 y hdom)

/-- The unit weights: exchange base 1, per-card 0, riffle 1 — the production
accounting. -/
def mixedUnitWeights : WeightedCost where
  base := (1 : Rat)
  perCard := 0
  riffle := 1
  base_nonneg := by norm_num
  perCard_nonneg := by norm_num
  riffle_nonneg := by norm_num

/-- **The weighted variant refines, not replaces, the production cost**: at
unit weights the weighted cost is exactly the production unit cost. -/
theorem mixedWeightedCost_unit (c : MixedCandidate) :
    mixedWeightedCost mixedUnitWeights c = (mixedCostProd c : Rat) := by
  have hfun : (fun x : { k // k ∈ c.seq } =>
      mixedUnitWeights.base + (x.val : Rat) * mixedUnitWeights.perCard) =
    (fun _ => (1 : Rat)) := by
    funext x
    simp [mixedUnitWeights]
  simp only [mixedWeightedCost]
  rw [hfun, sum_map_const_one, List.length_attach]
  simp only [mixedUnitWeights, mixedCostProd]
  push_cast
  ring

end WeightedCost

end FiniteDeck
end Shufflemath