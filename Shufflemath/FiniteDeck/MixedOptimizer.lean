module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Bool.AllAny
public import Mathlib.Data.List.Nodup
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic
public import Shufflemath.BernoulliLaplaceGeneral
public import Shufflemath.FiniteDeck.ExactTV
public meta import Shufflemath.BernoulliLaplaceGeneral
public meta import Shufflemath.FiniteDeck.ExactTV

@[expose] public section

namespace Shufflemath
namespace FiniteDeck
namespace MixedOptimizer

/-!
# General mixed-exchange optimizer — selection logic (L4 mixed family)

This module lands the **selection-logic core** of the mixed-family optimizer
(`docs/planning/final-repository-acceptance.md`, OPTIMIZER-MIXED row; task 4.2):

* `MixedCandidate` — the actual candidate type of the mixed-family search: an
  **ordered** list of exchange sizes `seq` (the exchange order is preserved)
  plus terminal left/right binary-riffle counts `r s`.
* `permutationsOfLength` / `exchangeSeqs` / `mixedDomain` — exhaustive
  enumeration of the ordered exchange-size sequences of length `0..maxLen` over
  a declared `sizes` set, cartesian-producted with a declared terminal-count
  rectangle.  `card_permutationsOfLength` and `mem_mixedDomain_of_seq` certify
  the counts.
* `mixCost` — the weighted operational cost of a candidate.
* A **type-generic fold** (`gFold`/`gFolds`/`gBest`) parameterized over a
  user-supplied better-candidate order, with the full soundness spec
  (`gFolds_spec`) and the **empty-selection case** (`gBest_eq_none_iff`).
* A **type-generic Pareto frontier** (`gParetoDominates` /
  `gParetoFrontierCond` / `gParetoFrontier`) with the exact frontier spec.

The **exact TV evaluation** (task 4.1) is landed here as a fully executable
reduced chain: `chainLaw` / `reducedChainTV` / `mixedCertifiedBudget` propagate
the exact finite transition matrix of an ordered exchange sequence and compute
the TV against the hypergeometric target.  This is the canonical certified
criterion used by `mixedFeasibleProd`; the executable enumeration over the
full 7,744-candidate domain is the production Python evaluator
(`experiments/optimizer_mixed_search.py`), whose results the Lean closed
checks are checked against.  The arbitrary-config generalization (4.3) is
deliberately NOT here.
-/

/-- An actual candidate of the mixed-k family. -/
structure MixedCandidate where
  /-- Ordered exchange sizes (length = number of exchanges). -/
  seq : List Nat
  /-- Left binary-riffle count. -/
  r : Nat
  /-- Right binary-riffle count. -/
  s : Nat
  deriving DecidableEq

namespace MixedCandidate

/-- The number of exchanges in a candidate's sequence. -/
def exchangeCount (c : MixedCandidate) : Nat := c.seq.length

/-- The total number of cards exchanged across all exchanges. -/
def totalExchanged (c : MixedCandidate) : Nat := c.seq.sum

/-- The weighted operational cost of a candidate. -/
def mixCost (c : MixedCandidate) (cExch : Nat) (cPerCard : Nat)
    (cLeft : Nat) (cRight : Nat) : Nat :=
  c.exchangeCount * cExch + c.totalExchanged * cPerCard + c.r * cLeft + c.s * cRight

end MixedCandidate

/-! ### Enumeration of the sequence domain -/

/-- The list of all ordered `len`-lists over `sizes` (`len = 0` gives `[[]]`).
Each list is built with the newest element on the left. -/
def permutationsOfLength (sizes : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | len + 1 =>
    (permutationsOfLength sizes len).flatMap fun xs =>
      sizes.map fun s => s :: xs

/-- The ordered sequence set for lengths `0..maxLen`. -/
def exchangeSeqs (maxLen : Nat) (sizes : List Nat) : List (List Nat) :=
  (List.range (maxLen + 1)).flatMap fun len => permutationsOfLength sizes len

/-- The length of the ordered-sequence list at a fixed length is
`(sizes.length) ^ len`. -/
theorem card_permutationsOfLength (sizes : List Nat) (len : Nat) :
    (permutationsOfLength sizes len).length = (sizes.length) ^ len := by
  induction len with
  | zero => simp [permutationsOfLength]
  | succ len ih =>
    unfold permutationsOfLength
    have hlen : ((permutationsOfLength sizes len).flatMap
        (fun xs => sizes.map (fun s => s :: xs))).length =
        (permutationsOfLength sizes len).length * sizes.length := by
      induction (permutationsOfLength sizes len) with
      | nil => simp
      | cons xs rest ih' =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ih']
        simp only [List.length_cons]
        ring
    rw [hlen, ih, Nat.pow_succ]

/-- Coverage of the sequence domain: a sequence whose elements are all in
`sizes` is enumerated. -/
theorem mem_permutationsOfLength_self (sizes : List Nat) (seq : List Nat)
    (hlen : ∀ x ∈ seq, x ∈ sizes) :
    seq ∈ permutationsOfLength sizes seq.length := by
  induction seq with
  | nil => simp [permutationsOfLength]
  | cons hd tl ih =>
    have htl : ∀ x ∈ tl, x ∈ sizes := by
      intro x hx
      exact hlen x (List.mem_cons_of_mem _ hx)
    have htl_mem : tl ∈ permutationsOfLength sizes tl.length := ih htl
    apply List.mem_flatMap.mpr
    refine ⟨tl, htl_mem, ?_⟩
    have hmem : hd :: tl ∈ List.map (fun s => s :: tl) sizes := by
      apply List.mem_map.mpr
      refine ⟨hd, hlen hd List.mem_cons_self, rfl⟩
    exact hmem

/-- Every sequence of length `≤ maxLen` over `sizes` is in the sequence domain. -/
theorem mem_exchangeSeqs {maxLen : Nat} {sizes seq : List Nat}
    (hlen : ∀ x ∈ seq, x ∈ sizes) (hl : seq.length ≤ maxLen) :
    seq ∈ exchangeSeqs maxLen sizes := by
  unfold exchangeSeqs
  apply List.mem_flatMap.mpr
  exact ⟨seq.length, List.mem_range.mpr (by omega),
    mem_permutationsOfLength_self sizes seq hlen⟩

/-! ### The full mixed domain -/

/-- The full mixed-k candidate domain over a declared terminal-count rectangle. -/
def mixedDomain (maxLen : Nat) (sizes : List Nat) (rLo rHi sLo sHi : Nat) :
    List MixedCandidate :=
  (exchangeSeqs maxLen sizes).flatMap fun seq =>
    (List.range (rHi - rLo + 1)).flatMap fun i =>
      (List.range (sHi - sLo + 1)).map fun j =>
        { seq := seq, r := rLo + i, s := sLo + j }

/-- Cardinality of the sequence domain for arbitrary limits and symbol
alphabets: `exchangeSeqs` holds exactly `(sizes.length) ^ 0 + ... + (sizes.length) ^ maxLen`
ordered sequences.  This is the arbitrary-config generalization of the fixed
production counts. -/
theorem card_exchangeSeqs (maxLen : Nat) (sizes : List Nat) :
    (exchangeSeqs maxLen sizes).length =
      (List.map (fun len => (sizes.length) ^ len) (List.range (maxLen + 1))).sum := by
  unfold exchangeSeqs
  rw [List.length_flatMap]
  simp_rw [card_permutationsOfLength]

private theorem sum_map_const {α : Type*} (c : Nat) (l : List α) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

/-- Cardinality of the full mixed-k domain for arbitrary limits, alphabets,
and terminal-count rectangles: every sequence in `exchangeSeqs` carries the
same fixed rectangle of `(rHi - rLo + 1) × (sHi - sLo + 1)` terminal-count
pairs. -/
theorem card_mixedDomain (maxLen : Nat) (sizes : List Nat) (rLo rHi sLo sHi : Nat) :
    (mixedDomain maxLen sizes rLo rHi sLo sHi).length =
      (exchangeSeqs maxLen sizes).length * (rHi - rLo + 1) * (sHi - sLo + 1) := by
  have h_inner : ∀ seq : List Nat,
      ((List.range (rHi - rLo + 1)).flatMap fun i =>
        (List.range (sHi - sLo + 1)).map fun j =>
          ({ seq := seq, r := rLo + i, s := sLo + j } : MixedCandidate)).length =
        (rHi - rLo + 1) * (sHi - sLo + 1) := by
    intro seq
    simp [List.length_flatMap, List.length_range]
  unfold mixedDomain
  rw [List.length_flatMap]
  simp_rw [h_inner]
  rw [sum_map_const]
  ring

/-- Coverage of the domain: any sequence of length `≤ maxLen` with all
elements in `sizes`, paired with terminal counts in the declared rectangle, is
a domain candidate. -/
theorem mem_mixedDomain_of_seq {maxLen : Nat} {sizes : List Nat}
    {seq : List Nat} {rLo rHi sLo sHi : Nat}
    (hlen : ∀ x ∈ seq, x ∈ sizes) (hl : seq.length ≤ maxLen)
    (hr : rLo ≤ r ∧ r ≤ rHi) (hs : sLo ≤ s ∧ s ≤ sHi) :
    { seq := seq, r := r, s := s } ∈ mixedDomain maxLen sizes rLo rHi sLo sHi := by
  unfold mixedDomain
  apply List.mem_flatMap.mpr
  refine ⟨seq, mem_exchangeSeqs hlen hl, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨r - rLo, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  have h1 : rLo + (r - rLo) = r := by omega
  have h2 : sLo + (s - sLo) = s := by omega
  refine ⟨s - sLo, List.mem_range.mpr (by omega), ?_⟩
  simp only [h1, h2]

/-! ### The type-generic fold (the selection engine) -/

variable {α : Type*}

/-- The type-generic fold accumulator: keeps the better feasible candidate. -/
def gFold (better : α → α → Prop) [DecidableRel better] (feas : α → Prop) [DecidablePred feas]
    (acc : Option α) (c : α) : Option α :=
  match acc with
  | none => if feas c then some c else none
  | some b => if feas c ∧ better c b then some c else some b

/-- The type-generic fold, carrying an accumulator. -/
def gFolds (better : α → α → Prop) [DecidableRel better] (feas : α → Prop) [DecidablePred feas]
    (acc : Option α) (cs : List α) : Option α :=
  cs.foldl (fun acc c => gFold better feas acc c) acc

/-- The type-generic fold selection over a candidate list. -/
def gBest (better : α → α → Prop) [DecidableRel better] (feas : α → Prop) [DecidablePred feas]
    (cs : List α) : Option α :=
  gFolds better feas none cs

private theorem gFolds_cons (better : α → α → Prop) [DecidableRel better] (feas : α → Prop) [DecidablePred feas]
    (acc : Option α) (c : α) (rest : List α) :
    gFolds better feas acc (c :: rest) =
      gFolds better feas (gFold better feas acc c) rest := by
  simp [gFolds]

/-- If the accumulator is some, the fold result is some. -/
theorem gFolds_some_acc_some (better : α → α → Prop) [DecidableRel better] (feas : α → Prop) [DecidablePred feas]
    (cs : List α) (a : α) :
    ∃ y, gFolds better feas (some a) cs = some y := by
  induction cs generalizing a with
  | nil => exact ⟨a, rfl⟩
  | cons c rest ih =>
    rw [gFolds_cons]
    unfold gFold
    by_cases hc : feas c ∧ better c a
    · simp only [hc, and_true, ite_true]
      exact ih c
    · simp only [hc, ite_false]
      exact ih a

/-- If some candidate in the list is feasible, the initial fold returns `some`. -/
theorem exists_some_of_mem_feasible (better : α → α → Prop) [DecidableRel better]
    (feas : α → Prop) [DecidablePred feas] (cs : List α) :
    ∀ (x : α), x ∈ cs → feas x → ∃ y, gBest better feas cs = some y := by
  induction cs with
  | nil => intro x hx hfeas; simp at hx
  | cons c rest ih =>
    intro x hx hfeas
    rcases List.mem_cons.mp hx with rfl | hxrest
    · by_cases hc : feas x
      · show ∃ y, gFolds better feas none (x :: rest) = some y
        rw [gFolds_cons]
        have h1 : gFold better feas none x = some x := by
          unfold gFold
          rw [if_pos hc]
        rw [h1]
        exact gFolds_some_acc_some better feas rest x
      · exfalso
        exact hc hfeas
    · by_cases hc : feas c
      · show ∃ y, gFolds better feas none (c :: rest) = some y
        rw [gFolds_cons]
        have h1 : gFold better feas none c = some c := by
          unfold gFold
          rw [if_pos hc]
        rw [h1]
        exact gFolds_some_acc_some better feas rest c
      · show ∃ y, gFolds better feas none (c :: rest) = some y
        rw [gFolds_cons]
        have h1 : gFold better feas none c = none := by
          unfold gFold
          rw [if_neg hc]
        rw [h1]
        exact ih x hxrest hfeas

/-- **Empty-selection case.**  The initial fold returns `none` iff no candidate
in the list is feasible. -/
theorem gBest_eq_none_iff (better : α → α → Prop) [DecidableRel better] (feas : α → Prop)
    [DecidablePred feas] (cs : List α) :
    gBest better feas cs = none ↔ (∀ x ∈ cs, ¬ feas x) := by
  constructor
  · intro h x hx
    by_contra hfeas
    have hh := exists_some_of_mem_feasible better feas cs x hx hfeas
    rcases hh with ⟨y, hy⟩
    rw [hy] at h
    simp at h
  · intro h
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      have hc : ¬ feas c := by
        intro hf
        exact h c (List.mem_cons_self) hf
      show gFolds better feas none (c :: rest) = none
      rw [gFolds_cons]
      have h1 : gFold better feas none c = none := by
        unfold gFold
        simp [hc]
      rw [h1]
      apply ih
      intro x hx
      exact h x (List.mem_cons_of_mem _ hx)

/-- **Generic fold soundness.**  If the fold returns `some x`, then `x` is
feasible and in the accumulated list, and no feasible candidate in the
accumulated list has lower cost than `x`. -/
theorem gFolds_spec (better : α → α → Prop) [DecidableRel better] (cost : α → Nat)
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
    rw [gFolds_cons] at h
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

/-! ### The type-generic Pareto frontier -/

/-- Strict dominance on the scalar keys `(cost, bound)`: `y` dominates `x`
when it costs no more and carries no larger bound, with at least one strict. -/
def gParetoDominates (cost : α → Nat) (bound : α → Rat) (y x : α) : Prop :=
  cost y ≤ cost x ∧ bound y ≤ bound x ∧ (cost y < cost x ∨ bound y < bound x)

instance (cost : α → Nat) (bound : α → Rat) (y x : α) :
    Decidable (gParetoDominates cost bound y x) := by
  unfold gParetoDominates
  infer_instance

/-- The frontier condition for a candidate `x`: no feasible family candidate
strictly dominates it. -/
def gParetoFrontierCond (cost : α → Nat) (bound : α → Rat) (feas : α → Prop)
    [DecidablePred feas] (cs : List α) (x : α) : Bool :=
  decide ((cs.filter feas).any (fun y => decide (gParetoDominates cost bound y x)) = false)

/-- The Pareto frontier of a candidate list: feasible candidates with no other
feasible candidate strictly dominating them. -/
def gParetoFrontier (cost : α → Nat) (bound : α → Rat) (feas : α → Prop)
    [DecidablePred feas] (cs : List α) : List α :=
  (cs.filter feas).filter (gParetoFrontierCond cost bound feas cs)

/-- Frontier membership, forward: a frontier candidate is feasible, in the
list, and not strictly dominated by another feasible candidate in the list. -/
theorem gParetoFrontier_mem (cost : α → Nat) (bound : α → Rat) (feas : α → Prop)
    [DecidablePred feas] {cs : List α} {x : α} (h : x ∈ gParetoFrontier cost bound feas cs) :
    x ∈ cs.filter feas ∧ ¬ ∃ y ∈ cs.filter feas, gParetoDominates cost bound y x := by
  unfold gParetoFrontier at h
  rw [List.mem_filter] at h
  have hcond : gParetoFrontierCond cost bound feas cs x = true := h.2
  unfold gParetoFrontierCond at hcond
  rw [decide_eq_true_iff] at hcond
  refine ⟨h.1, ?_⟩
  intro ⟨y, hy_mem, hy_dom⟩
  have hall : (cs.filter feas).any (fun y => decide (gParetoDominates cost bound y x)) = true :=
    (List.any_iff_exists_prop.mpr ⟨y, hy_mem, hy_dom⟩)
  rw [hcond] at hall
  exact Bool.false_ne_true hall

/-- Frontier membership, converse. -/
theorem mem_gParetoFrontier (cost : α → Nat) (bound : α → Rat) (feas : α → Prop)
    [DecidablePred feas] {cs : List α} {x : α}
    (hx : x ∈ cs.filter feas) (hnd : ¬ ∃ y ∈ cs.filter feas, gParetoDominates cost bound y x) :
    x ∈ gParetoFrontier cost bound feas cs := by
  unfold gParetoFrontier
  rw [List.mem_filter]
  refine ⟨hx, ?_⟩
  unfold gParetoFrontierCond
  rw [decide_eq_true_iff]
  rw [Bool.eq_false_iff]
  intro hall
  rw [List.any_iff_exists_prop] at hall
  obtain ⟨a, hamem, hadom⟩ := hall
  exact hnd ⟨a, hamem, hadom⟩

/-- The frontier is a subset of the feasible-candidate list. -/
theorem gParetoFrontier_sublist (cost : α → Nat) (bound : α → Rat) (feas : α → Prop)
    [DecidablePred feas] (cs : List α) :
    ∀ x ∈ gParetoFrontier cost bound feas cs, x ∈ cs.filter feas := by
  intro x hx
  exact (gParetoFrontier_mem cost bound feas hx).1

/-- Frontier iff. -/
theorem gParetoFrontier_iff (cost : α → Nat) (bound : α → Rat) (feas : α → Prop)
    [DecidablePred feas] {cs : List α} {x : α} :
    x ∈ gParetoFrontier cost bound feas cs ↔
      x ∈ cs.filter feas ∧ ¬ ∃ y ∈ cs.filter feas, gParetoDominates cost bound y x :=
  ⟨gParetoFrontier_mem cost bound feas,
   fun ⟨h1, h2⟩ => mem_gParetoFrontier cost bound feas h1 h2⟩

/-! ## Exact reduced-chain certified budgets (canonical 99-card domain)

This is the **state-carrying reduced chain** of task 4.1, instantiated for the
canonical 99-card two-pile protocol (`N = 99, m = r = 50`, `card = 99`):

* `chainStates` — the admissible macrostates `lo ≤ x ≤ hi` (`1 ≤ x ≤ 50`),
* `chainTransitionWeight` — the exact one-step transition weight of one
  exchange size (`transitionNumerator / transitionDenominator`, reusing
  `BernoulliLaplaceGeneral`),
* `chainStationary` — the hypergeometric stationary law at `x`,
* `chainLaw` — exact propagation of an ordered exchange sequence, starting
  from the deterministic all-special-in-left-pile state `x = m`,
* `reducedChainTV` — the exact TV against the stationary law,
* `mixedCertifiedBudget` — the canonical certified budget: exact reduced-chain
  TV + the exact product-TV of the terminal binary riffles,
* `mixedFeasibleProd` — the true certified feasibility criterion:
  domain membership **and** the certified budget below the threshold,
* `mixedCostProd` — the production unit cost (number of exchanges + terminal
  riffles).

The kernel-level intertwining (connecting the reduced chain to the actual
physical kernel) is the shared `g4MacroIntertwining` obligation already tracked
for the certified families; this module certifies the exact-arithmetic budget
it depends on.
-/

/-- The admissible macrostates of the two-pile reduced chain. -/
def chainStates (N m r : Nat) : List Nat :=
  (List.range (min m r + 1)).filter fun x => max (r - (N - m)) 0 ≤ x

/-- Exact one-step transition weight for one exchange size `k`. -/
def chainTransitionWeight (N m r k x y : Nat) : Rat :=
  (BernoulliLaplaceGeneral.transitionNumerator N m r k x y : Rat) /
    (BernoulliLaplaceGeneral.transitionDenominator N m k : Rat)

/-- The hypergeometric stationary mass at macrostate `x`. -/
def chainStationary (N m r x : Nat) : Rat :=
  ((Nat.choose r x * Nat.choose (N - r) (m - x) : Nat) : Rat) / (Nat.choose N m : Rat)

/-- The mass assigned to macrostate `y` by an explicit law (default `0`). -/
def chainProb (dist : List (Nat × Rat)) (y : Nat) : Rat :=
  match dist.find? (fun (yy, _) => yy = y) with
  | some (_, w) => w
  | none => 0

/-- One exchange step of the exact reduced chain, applied to an explicit law. -/
def chainStep (N m r : Nat) (k : Nat) (dist : List (Nat × Rat)) : List (Nat × Rat) :=
  (chainStates N m r).map fun y =>
    (y, (dist.foldl (fun acc (x, mass) => acc + mass * chainTransitionWeight N m r k x y) 0))

/-- The exact reduced-chain law of the ordered sequence `seq`, starting from
the deterministic all-special-in-left-pile state `x = m`. -/
def chainLaw (N m r : Nat) : List Nat → List (Nat × Rat) → List (Nat × Rat)
  | [], dist => dist
  | k :: rest, dist => chainLaw N m r rest (chainStep N m r k dist)

/-- Exact TV between the reduced-chain law and the hypergeometric stationary law. -/
def reducedChainTV (N m r : Nat) (seq : List Nat) : Rat :=
  let dist : List (Nat × Rat) := chainLaw N m r seq [(m, (1 : Rat))]
  ((chainStates N m r).foldl (fun acc y => acc + |chainProb dist y - chainStationary N m r y|) 0) / 2

/-- The canonical certified budget: the exact reduced-chain TV plus the exact
product-TV of the terminal binary riffles. -/
def mixedCertifiedBudget (c : MixedCandidate) : Rat :=
  reducedChainTV 99 50 50 c.seq +
    (productTVNum 50 49 (2 ^ c.r) (2 ^ c.s) : Rat) /
      productTVDen 50 49 (2 ^ c.r) (2 ^ c.s)

/-- Production unit cost: the number of exchanges plus terminal riffles. -/
def mixedCostProd (c : MixedCandidate) : Nat := c.seq.length + c.r + c.s

/-- The true certified feasibility criterion: domain membership **and** the
exact certified budget below the threshold. -/
def mixedFeasibleProd (c : MixedCandidate) : Prop :=
  c ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23 ∧ mixedCertifiedBudget c < 1 / 1000

instance : DecidablePred mixedFeasibleProd :=
  fun c => inferInstanceAs (Decidable (c ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23 ∧
    mixedCertifiedBudget c < 1 / 1000))

/-- Production preference: strictly smaller unit cost. -/
def mixedProdBetter (x y : MixedCandidate) : Prop := mixedCostProd x < mixedCostProd y

instance : DecidableRel mixedProdBetter := fun _ _ => Nat.decLt _ _

/-- The production mixed domain has exactly 7,744 candidates (closed scalar
arithmetic, previously certified). -/
theorem card_mixedDomain_7744 :
    (mixedDomain 4 [24, 25, 26] 16 23 16 23).length = 7744 := by
  native_decide

/-- The canonical reject: one 24-exchange candidate exceeds the certified budget
(`reducedChainTV(24) + productTV(16,16)` is far above `1/1000`). -/
theorem mixedProduction_reject_one_exchange :
    ¬ mixedFeasibleProd { seq := [24], r := 16, s := 16 } := by
  native_decide

/-- The canonical accept: three 25-exchanges plus 16+16 terminal riffles pass
the certified budget (`reducedChainTV([25,25,25]) + productTV(16,16) < 1/1000` —
the same exact computation as the 43-riffle certificate). -/
theorem mixedProduction_accept_three_exchanges :
    mixedFeasibleProd { seq := [25,25,25], r := 16, s := 16 } := by
  native_decide

/-- The production unit cost of the canonical three-25 candidate is `35`
(3 exchanges + 16 left + 16 right). -/
theorem mixedProduction_cost_35 :
    mixedCostProd { seq := [25,25,25], r := 16, s := 16 } = 35 := by
  decide

/-- The selection kernel over the full production domain returns some `some`
selection (the canonical accept candidate is feasible). -/
theorem gBest_production_nonempty :
    ∃ y, gBest mixedProdBetter mixedFeasibleProd
      (mixedDomain 4 [24, 25, 26] 16 23 16 23) = some y := by
  have h := exists_some_of_mem_feasible mixedProdBetter mixedFeasibleProd
    (mixedDomain 4 [24, 25, 26] 16 23 16 23) { seq := [25,25,25], r := 16, s := 16 }
    (by apply mem_mixedDomain_of_seq (by decide) (by decide) (by decide) (by decide))
    (by exact mixedProduction_accept_three_exchanges)
  rcases h with ⟨y, hy⟩
  exact ⟨y, hy⟩

end MixedOptimizer
end FiniteDeck
end Shufflemath
