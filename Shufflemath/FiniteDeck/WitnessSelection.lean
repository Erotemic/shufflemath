module

public import Shufflemath.FiniteDeck.ArbitraryPileLift
public import Shufflemath.FiniteDeck.MixedOptimizer
public import Shufflemath.FiniteDeck.WitnessSixCard
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open MixedOptimizer

/-!
# §3a candidate selection over a declared finite pair-exchange / riffle domain

Finish guide §3a (`docs/planning/proof-strategies/2026-12-09-finish-after-9181298.md`)
asks, after the executable profile bridge, to

> instantiate generic candidate selection and budget feasibility over an
> explicitly declared finite domain of ordered legal pair exchanges and
> per-pile riffle counts; enforce working-size, RNG and cost policies. Search
> cutoffs are incomplete search, not global infeasibility. Use one actual
> physical list and its cost in the operational theorem.

This module does exactly that for the six-card positive-control setting of
guide §3b (`N = 6`, three piles with caps `(2, 2, 2)`, the working size the
witness certificate `WitnessSixCard.witness3b_deck_certificate` is stated at):

* **Candidate type.**  `WPairCandidate` — an ordered list of pair exchanges
  `(i, j, k)` (source pile, destination pile, exchanged cards) plus per-pile
  riffle counts `r : Fin 3 → Nat`.
* **Declared finite domain.**  `witnessDomain maxLen maxK maxR` enumerates
  every ordered exchange sequence of length `≤ maxLen` over the legal triple
  alphabet `{(i, j, k) : i ≠ j, 0 < k ≤ 2, k ≤ maxK}`, crossed with every
  per-pile riffle vector `r` with `r i ≤ maxR`.  The cap bound is the literal
  `2 = wnB i` (transported by `WitnessSixCard.wnB_two`); using the literal
  keeps the domain definition computable without unfolding `blockCap`.
* **Policies.**  *Working size:* the deck size `N = 6`, pile count `p = 3`,
  and caps `(2, 2, 2)` are the declared working-size configuration (the
  witness's).  *RNG policy:* the admissible draws are exactly the declared
  cutoffs — exchange size `k ∈ {1, …, maxK} ∩ {1, …, cap}` (no-op `k = 0`
  draws excluded) and riffle counts `≤ maxR`; the domain enumerates
  *protocols*, not RNG seeds.  *Cost policy:* the declared unit cost
  `wCost c = c.seq.length + Σ_i c.r i` (one per exchange, one per riffle),
  which at the witness equals `witness3b_cost`'s `54`
  (`witnessCandidate_cost_eq_protocolCost`).
* **Budget feasibility.**  `wFeasible maxLen maxK maxR B c` is domain
  membership plus `wTelescope c + B < 1/1000`, where `wTelescope` is the
  computable copy of `pileTelescopeBound 3 wn (fun i => 2 ^ c.r i)` (the
  terminal-riffle budget) and `B` is a declared histogram-TV budget.  The
  library schedule evaluator is `noncomputable` (it enumerates destination
  finsets via `Finset.toList`), so the exchange-run histogram TV is *not*
  kernel-decidable in Lean; `wHistTVBudget = 8191/11796480` is the
  oracle-confirmed exact histogram TV of the witness 12-exchange schedule
  (`dev/qwen-hints/2026-12-09/check_remaining_identities.py`).  The Lean
  layer certifies the telescope half of the conservative budget; the oracle
  certifies `histTV ≤ B` for the witness schedule.  For any other schedule,
  `B` must be re-confirmed by the oracle before the budget is sound — the
  Lean predicate cannot verify it.
* **Selection.**  The generic fold engine (`MixedOptimizer.gBest` /
  `gFolds_spec`) instantiated on the domain: `witnessSelection_spec` says a
  returned candidate is in the domain, feasible, and of minimal `wCost`
  **among the certified feasible candidates of the declared cutoff domain** —
  not over actual total variation and not globally.  `witnessSelection_selected`
  discharges nonemptiness through the witness and bounds the selected cost by
  the witness's `54`.
* **Incomplete search, not global infeasibility.**  `witnessSelection_none_incomplete`
  (`gBest_eq_none_iff`) says a `none` result certifies only that *no candidate
  inside the declared cutoffs* is feasible; feasible protocols may exist
  outside the cutoffs.  `witness_not_in_small_domain` makes this concrete: the
  feasible witness is absent from `witnessDomain 1 1 1`.

No claim of global minimality is made (54 is not claimed globally minimal,
per guide §3b).  The operational theorem with one actual physical list and its
cost remains `WitnessSixCard.witness3b_cost` / `witness3b_deck_certificate`;
this module's `witnessCandidate_cost_eq_protocolCost` ties the domain's
declared cost to that same protocol cost.
-/

/-- A candidate of the declared pair-exchange / riffle domain: an ordered list
of pair exchanges `(i, j, k)` plus per-pile riffle counts. -/
structure WPairCandidate where
  /-- Ordered exchange list: source pile, destination pile, cards exchanged. -/
  seq : List (Fin 3 × Fin 3 × Nat)
  /-- Per-pile riffle counts. -/
  r : Fin 3 → Nat
  deriving DecidableEq

/-- The legality predicate of an exchange triple: distinct piles, positive size
within both capacities (the literal cap `2 = wnB i`, transported by
`WitnessSixCard.wnB_two` in the certificate bridge). -/
def wTripleLegalProp (t : Fin 3 × Fin 3 × Nat) : Prop :=
  t.1 ≠ t.2.1 ∧ 0 < t.2.2 ∧ t.2.2 ≤ 2

instance (t : Fin 3 × Fin 3 × Nat) : Decidable (wTripleLegalProp t) :=
  show Decidable (t.1 ≠ t.2.1 ∧ 0 < t.2.2 ∧ t.2.2 ≤ 2) from inferInstance

/-- The declared legal triple alphabet at the size cutoff `maxK`: every
`(i, j, k)` with `i, j ∈ finRange 3`, `k ≤ maxK`, passing the legality filter. -/
def wLegalTriples (maxK : Nat) : List (Fin 3 × Fin 3 × Nat) :=
  ((List.finRange 3).flatMap fun i =>
    (List.finRange 3).flatMap fun j =>
      (List.range (maxK + 1)).map fun k => (i, j, k)
  ).filter (fun t => decide (wTripleLegalProp t))

/-- Ordered exchange sequences of exactly a given length over an alphabet
(newest exchange on the left), mirroring `MixedOptimizer.permutationsOfLength`. -/
def wSeqsOfLength (alphabet : List (Fin 3 × Fin 3 × Nat)) :
    Nat → List (List (Fin 3 × Fin 3 × Nat))
  | 0 => [[]]
  | len + 1 =>
    (wSeqsOfLength alphabet len).flatMap fun xs => alphabet.map fun t => t :: xs

/-- Ordered exchange sequences of length `≤ maxLen` over an alphabet. -/
def wSeqs (maxLen : Nat) (alphabet : List (Fin 3 × Fin 3 × Nat)) :
    List (List (Fin 3 × Fin 3 × Nat)) :=
  (List.range (maxLen + 1)).flatMap fun len => wSeqsOfLength alphabet len

/-- Membership implies the exact length: `wSeqsOfLength alphabet len` holds
only lists of length `len`. -/
theorem wSeqsOfLength_length {alphabet : List (Fin 3 × Fin 3 × Nat)} :
    ∀ {len : Nat} {seq : List (Fin 3 × Fin 3 × Nat)},
      seq ∈ wSeqsOfLength alphabet len → seq.length = len := by
  intro len
  induction len with
  | zero =>
      intro seq h
      simp only [wSeqsOfLength] at h
      simp at h
      subst h
      rfl
  | succ len ih =>
      intro seq h
      simp only [wSeqsOfLength] at h
      rcases List.mem_flatMap.mp h with ⟨xs, hxs, hmem⟩
      rcases List.mem_map.mp hmem with ⟨t, _, hseq⟩
      have hlen : xs.length = len := ih hxs
      have : seq = t :: xs := hseq.symm
      subst this
      simp only [List.length_cons]
      omega

/-- Coverage: every sequence whose entries lie in the alphabet and whose
length is `≤ maxLen` is in `wSeqs`. -/
theorem mem_wSeqsOfLength_of_length {alphabet : List (Fin 3 × Fin 3 × Nat)} :
    ∀ {seq : List (Fin 3 × Fin 3 × Nat)}, (∀ t ∈ seq, t ∈ alphabet) →
      seq ∈ wSeqsOfLength alphabet seq.length := by
  intro seq
  induction seq with
  | nil => intro _; simp [wSeqsOfLength]
  | cons hd tl ih =>
      intro hlen
      have htl : ∀ t ∈ tl, t ∈ alphabet := fun t ht => hlen t (List.mem_cons_of_mem _ ht)
      have hrec := ih htl
      apply List.mem_flatMap.mpr
      refine ⟨tl, hrec, ?_⟩
      apply List.mem_map.mpr
      refine ⟨hd, hlen hd List.mem_cons_self, rfl⟩

theorem mem_wSeqs {maxLen : Nat} {alphabet : List (Fin 3 × Fin 3 × Nat)}
    {seq : List (Fin 3 × Fin 3 × Nat)}
    (hmem : ∀ t ∈ seq, t ∈ alphabet) (hlen : seq.length ≤ maxLen) :
    seq ∈ wSeqs maxLen alphabet := by
  unfold wSeqs
  apply List.mem_flatMap.mpr
  exact ⟨seq.length, List.mem_range.mpr (by omega), mem_wSeqsOfLength_of_length hmem⟩

theorem wSeqs_length_le {maxLen : Nat} {alphabet : List (Fin 3 × Fin 3 × Nat)}
    {seq : List (Fin 3 × Fin 3 × Nat)} (h : seq ∈ wSeqs maxLen alphabet) :
    seq.length ≤ maxLen := by
  unfold wSeqs at h
  rcases List.mem_flatMap.mp h with ⟨len, hlen, hseq⟩
  have h1 : len ≤ maxLen := Nat.le_of_lt_succ (List.mem_range.mp hlen)
  have h2 : seq.length = len := wSeqsOfLength_length hseq
  omega

/-- Coverage of the legal triple alphabet at the size cutoff. -/
theorem mem_wLegalTriples {maxK : Nat} {t : Fin 3 × Fin 3 × Nat}
    (hleg : wTripleLegalProp t) (hkK : t.2.2 ≤ maxK) : t ∈ wLegalTriples maxK := by
  have heta : t = (t.1, t.2.1, t.2.2) := rfl
  rw [heta, wLegalTriples, List.mem_filter]
  refine ⟨?_, decide_eq_true_iff.mpr hleg⟩
  apply List.mem_flatMap.mpr
  refine ⟨t.1, List.mem_finRange t.1, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨t.2.1, List.mem_finRange t.2.1, ?_⟩
  apply List.mem_map.mpr
  refine ⟨t.2.2, List.mem_range.mpr (by omega), rfl⟩

/-- The riffle-count vector `![a, b, c]` as a `Fin 3 → Nat` function
(if-and-only-if on the pile index — computable, no `Matrix` notation needed). -/
def wRiffle3 (a b c : Nat) : Fin 3 → Nat :=
  fun i => if i = 0 then a else if i = 1 then b else c

/-- Every per-pile riffle vector with entries `≤ maxR` is enumerated. -/
def wRiffleVecs (maxR : Nat) : List (Fin 3 → Nat) :=
  (List.range (maxR + 1)).flatMap fun a =>
    (List.range (maxR + 1)).flatMap fun b =>
      (List.range (maxR + 1)).map fun c => wRiffle3 a b c

theorem wRiffle3_eq (a b c : Nat) : wRiffle3 a b c =
    fun i => if i = 0 then a else if i = 1 then b else c := rfl

theorem mem_wRiffleVecs {maxR : Nat} {r : Fin 3 → Nat}
    (h0 : r 0 ≤ maxR) (h1 : r 1 ≤ maxR) (h2 : r 2 ≤ maxR) :
    r ∈ wRiffleVecs maxR := by
  have hr : r = wRiffle3 (r 0) (r 1) (r 2) := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      fin_cases i <;> simp
    rcases hi with (rfl | rfl | rfl) <;> simp [wRiffle3]
  rw [hr]
  unfold wRiffleVecs
  apply List.mem_flatMap.mpr
  refine ⟨r 0, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨r 1, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨r 2, List.mem_range.mpr (by omega), rfl⟩

/-- **The declared finite domain**: ordered legal exchange sequences of length
`≤ maxLen` (sizes within the size cutoff `maxK` and the cap `2`) crossed with
per-pile riffle vectors with entries `≤ maxR`. -/
def witnessDomain (maxLen maxK maxR : Nat) : List WPairCandidate :=
  (wSeqs maxLen (wLegalTriples maxK)).flatMap fun seq =>
    (wRiffleVecs maxR).map fun r => { seq := seq, r := r }

/-- Coverage: any exchange sequence with legal triples within the size cutoff,
length `≤ maxLen`, and riffle counts `≤ maxR`, is a domain candidate. -/
theorem mem_witnessDomain_of {maxLen maxK maxR : Nat}
    {seq : List (Fin 3 × Fin 3 × Nat)} {r : Fin 3 → Nat}
    (hleg : ∀ t ∈ seq, wTripleLegalProp t ∧ t.2.2 ≤ maxK)
    (hlen : seq.length ≤ maxLen)
    (hr : ∀ i, r i ≤ maxR) :
    { seq := seq, r := r } ∈ witnessDomain maxLen maxK maxR := by
  unfold witnessDomain
  apply List.mem_flatMap.mpr
  refine ⟨seq, ?_, ?_⟩
  · apply mem_wSeqs
    · intro t ht
      exact mem_wLegalTriples (hleg t ht).1 (hleg t ht).2
    · exact hlen
  · apply List.mem_map.mpr
    refine ⟨r, mem_wRiffleVecs (hr 0) (hr 1) (hr 2), rfl⟩

/-- Every domain candidate's exchange sequence respects the length cutoff. -/
theorem wCandidate_seq_length_le {maxLen maxK maxR : Nat} {c : WPairCandidate}
    (hc : c ∈ witnessDomain maxLen maxK maxR) : c.seq.length ≤ maxLen := by
  unfold witnessDomain at hc
  rcases List.mem_flatMap.mp hc with ⟨seq, hseq, hc'⟩
  have hlen := wSeqs_length_le hseq
  rcases List.mem_map.mp hc' with ⟨_, _, hc''⟩
  have hcseq : c.seq = seq := congrArg WPairCandidate.seq hc''.symm
  have hlen' : c.seq.length = seq.length := congrArg List.length hcseq
  omega

/-- **The declared cost policy**: one unit per exchange plus one unit per
riffle — `wCost c = c.seq.length + Σ_i c.r i`. -/
def wCost (c : WPairCandidate) : Nat :=
  c.seq.length + ((List.finRange 3).map (fun i => c.r i)).sum

/-- Preference: strictly smaller declared cost. -/
def wBetter (x y : WPairCandidate) : Prop := wCost x < wCost y

instance : DecidableRel wBetter := fun _ _ => Nat.decLt _ _

theorem wBetter_le (a b : WPairCandidate) (h : wBetter a b) : wCost a ≤ wCost b :=
  Nat.le_of_lt h

theorem wBetter_not_le (a b : WPairCandidate) (h : ¬ wBetter a b) : wCost b ≤ wCost a :=
  Nat.le_of_not_gt h

/-- The computable telescope copy: `Σ_i C(wn i, 2) / 2^{r i}` — definitionally
`pileTelescopeBound 3 wn (fun i => 2 ^ r i)` (the original is `noncomputable`,
so the feasibility predicate needs this computable form; `rfl` ties them). -/
def wTelescope (c : WPairCandidate) : Rat :=
  ((List.finRange 3).map (fun i => ((wn i).choose 2 : Rat) / (2 ^ c.r i : Nat))).sum

theorem wTelescope_eq (c : WPairCandidate) :
    wTelescope c = pileTelescopeBound 3 wn (fun i => 2 ^ c.r i) := rfl

/-- The declared histogram-TV budget: the oracle-confirmed exact histogram TV
of the witness 12-exchange schedule
(`dev/qwen-hints/2026-12-09/identities-check.log`).  The Lean schedule
evaluator is `noncomputable`, so this value is *not* kernel-decidable in Lean;
it is oracle-confirmed evidence, and for any schedule other than the witness's
the oracle must re-confirm `histTV ≤ B` before the budget is sound. -/
def wHistTVBudget : Rat := 8191 / 11796480

/-- **Budget feasibility**: domain membership plus the conservative budget
`wTelescope c + B < 1/1000` (the guide's `3/16384 + 8191/11796480` shape).
The telescope half is Lean-certified; the `histTV ≤ B` half is the oracle's
(see `wHistTVBudget`). -/
def wFeasible (maxLen maxK maxR : Nat) (B : Rat) (c : WPairCandidate) : Prop :=
  c ∈ witnessDomain maxLen maxK maxR ∧ wTelescope c + B < 1 / 1000

instance (maxLen maxK maxR : Nat) (B : Rat) :
    DecidablePred (wFeasible maxLen maxK maxR B) :=
  fun c => inferInstanceAs (Decidable (c ∈ witnessDomain maxLen maxK maxR ∧
    wTelescope c + B < 1 / 1000))

/-- **Selection specification.**  A candidate returned by the generic fold over
the declared domain is in the domain, budget-feasible, and has minimal declared
cost **among the certified feasible candidates of the declared cutoff domain** —
the optimality claim is over the certified-budget feasibility test only, not
over actual total variation and not globally. -/
theorem witnessSelection_spec (maxLen maxK maxR : Nat) (B : Rat) :
    ∀ y, gBest wBetter (wFeasible maxLen maxK maxR B) (witnessDomain maxLen maxK maxR) = some y →
      y ∈ witnessDomain maxLen maxK maxR ∧
      wFeasible maxLen maxK maxR B y ∧
      ∀ b, b ∈ witnessDomain maxLen maxK maxR → wFeasible maxLen maxK maxR B b →
        wCost y ≤ wCost b := by
  intro y hy
  have hspec := gFolds_spec wBetter wCost wBetter_le wBetter_not_le
    (wFeasible maxLen maxK maxR B) (witnessDomain maxLen maxK maxR) none
    (fun _ h => by cases h) y hy
  simp only [Option.toList_none, List.nil_append] at hspec
  exact hspec

/-- **Incomplete search, not global infeasibility.**  A `none` selection
certifies only that *no candidate inside the declared cutoffs* is feasible;
feasible protocols may exist outside the cutoffs (the §3b witness itself is
feasible at cutoffs `(12, 1, 14)` but absent from any smaller domain —
`witness_not_in_small_domain`).  This is exactly `gBest_eq_none_iff`; the
cutoff domain is a declared search limit, not a completeness claim. -/
theorem witnessSelection_none_incomplete (maxLen maxK maxR : Nat) (B : Rat) :
    gBest wBetter (wFeasible maxLen maxK maxR B) (witnessDomain maxLen maxK maxR) = none →
      ∀ c ∈ witnessDomain maxLen maxK maxR, ¬ wFeasible maxLen maxK maxR B c :=
  (gBest_eq_none_iff wBetter (wFeasible maxLen maxK maxR B) (witnessDomain maxLen maxK maxR)).mp

/-! ### The §3b witness as a domain candidate -/

/-- The witness triple `[(0,1,1), (0,2,1), (1,2,1)]` as exchange triples. -/
def witnessTripleList : List (Fin 3 × Fin 3 × Nat) :=
  [((0 : Fin 3), (1 : Fin 3), 1), ((0 : Fin 3), (2 : Fin 3), 1), ((1 : Fin 3), (2 : Fin 3), 1)]

/-- The witness 12-exchange schedule: the triple repeated four times. -/
def witnessSeq : List (Fin 3 × Fin 3 × Nat) :=
  witnessTripleList ++ witnessTripleList ++ witnessTripleList ++ witnessTripleList

/-- **The §3b witness as a domain candidate**: the 12-exchange schedule with
14 riffles per pile (`wt`). -/
def witnessCandidate : WPairCandidate := { seq := witnessSeq, r := wt }

theorem witnessSeq_length : witnessSeq.length = 12 := by decide

theorem witnessTripleList_legal (t : Fin 3 × Fin 3 × Nat)
    (h : t ∈ witnessTripleList) : wTripleLegalProp t ∧ t.2.2 ≤ 1 := by
  simp [witnessTripleList] at h
  rcases h with (h | h | h) <;> subst h <;> decide

/-- The witness candidate lies in the declared domain at the operational
cutoffs `(maxLen, maxK, maxR) = (12, 1, 14)`. -/
theorem witnessCandidate_mem : witnessCandidate ∈ witnessDomain 12 1 14 := by
  show { seq := witnessSeq, r := wt } ∈ witnessDomain 12 1 14
  apply mem_witnessDomain_of
  · intro t ht
    have hsplit :
        t ∈ witnessTripleList ++ witnessTripleList ++ witnessTripleList ++ witnessTripleList := ht
    -- `++` is left-associative: `((l ++ l) ++ l) ++ l`; `mem_append` splits off the last copy.
    rcases List.mem_append.mp hsplit with (h | h)
    · rcases List.mem_append.mp h with (h | h)
      · rcases List.mem_append.mp h with (h | h)
        · exact witnessTripleList_legal t h
        · exact witnessTripleList_legal t h
      · exact witnessTripleList_legal t h
    · exact witnessTripleList_legal t h
  · exact Nat.le_of_eq witnessSeq_length
  · intro i
    show wt i ≤ 14
    exact Nat.le_refl 14

/-- The witness candidate's declared cost is `54` (12 exchanges + 42 riffles). -/
theorem witnessCandidate_cost : wCost witnessCandidate = 54 := by decide

/-- The witness candidate's telescope budget is `3/16384` (the
`WitnessSixCard.witness3b_telescope` value, through the computable copy). -/
theorem witnessCandidate_telescope : wTelescope witnessCandidate = 3 / 16384 := by
  have h : (fun i => 2 ^ witnessCandidate.r i) = (fun i => 2 ^ wt i) := rfl
  rw [wTelescope_eq, h, witness3b_telescope]

/-- The witness candidate is budget-feasible at the declared cutoffs and the
oracle-confirmed histogram-TV budget: `3/16384 + 8191/11796480 < 1/1000`
(the guide's conservative budget `10351/11796480`). -/
theorem witnessCandidate_feasible : wFeasible 12 1 14 wHistTVBudget witnessCandidate := by
  refine ⟨witnessCandidate_mem, ?_⟩
  rw [witnessCandidate_telescope]
  norm_num [wHistTVBudget]

/-- **The declared domain's declared cost matches the operational theorem's
physical-list cost**: the witness candidate's `wCost` equals the protocol cost
of the actual physical list `WitnessSixCard.wproto` (`witness3b_cost`'s `54`). -/
theorem witnessCandidate_cost_eq_protocolCost :
    (wCost witnessCandidate : Rat) = CostedKernel.protocolCost wproto := by
  rw [witnessCandidate_cost, witness3b_cost]
  norm_num

/-- **Selection nonemptiness through the witness**: the generic fold over the
declared domain at the operational cutoffs returns a selection (the witness is
a feasible domain candidate). -/
theorem witnessSelection_nonempty :
    ∃ y, gBest wBetter (wFeasible 12 1 14 wHistTVBudget) (witnessDomain 12 1 14) = some y :=
  exists_some_of_mem_feasible wBetter (wFeasible 12 1 14 wHistTVBudget)
    (witnessDomain 12 1 14) witnessCandidate witnessCandidate_mem witnessCandidate_feasible

/-- **The selection, with its cost bound**: there is a candidate selected by
the generic fold over the declared domain at the operational cutoffs; it is
feasible and its declared cost is at most the witness's `54` (minimal among
certified feasible candidates, of which the witness is one). -/
theorem witnessSelection_selected :
    ∃ y, gBest wBetter (wFeasible 12 1 14 wHistTVBudget) (witnessDomain 12 1 14) = some y ∧
      wCost y ≤ 54 := by
  obtain ⟨y, hy⟩ := witnessSelection_nonempty
  have hspec := witnessSelection_spec 12 1 14 wHistTVBudget y hy
  refine ⟨y, hy, ?_⟩
  have hle := hspec.2.2 witnessCandidate witnessCandidate_mem witnessCandidate_feasible
  rw [witnessCandidate_cost] at hle
  exact hle

/-- **The incomplete search made concrete**: the feasible witness candidate is
*not* in the small declared domain `witnessDomain 1 1 1` (its 12-exchange
schedule exceeds the length cutoff `1`).  A `none` selection over a small
cutoff domain therefore says nothing about protocols outside the cutoffs —
incomplete search, not global infeasibility. -/
theorem witness_not_in_small_domain : witnessCandidate ∉ witnessDomain 1 1 1 := by
  intro h
  have hle := wCandidate_seq_length_le h
  have h12 : witnessCandidate.seq.length = 12 := by
    show witnessSeq.length = 12
    exact witnessSeq_length
  omega

end FiniteDeck
end Shufflemath