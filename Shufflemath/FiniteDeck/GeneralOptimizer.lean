module

public import Mathlib.Tactic

public import Shufflemath.FiniteDeck.MixedOptimizer
public import Shufflemath.FiniteDeck.ExecutableProfile
public import Shufflemath.FiniteDeck.HistogramProtocol
public import Shufflemath.FiniteDeck.WitnessSixCard
public import Shufflemath.FiniteDeck.ArbitraryPileLift
public import Shufflemath.FiniteDeck.FeasibleTable
public import Shufflemath.FiniteDeck.PileTelescope
public import Shufflemath.FiniteDeck.HistogramCounts
public import Shufflemath.FiniteDeck.HistogramKernel
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.BlockPartition
public import Shufflemath.FiniteDeck.FixedPairQuotient
public import Shufflemath.FiniteDeck.UniformExchange
public import Shufflemath.TotalVariation
public import Shufflemath.GSR
public import Shufflemath.FiniteDeck.MixedSelection

/-!
# The repaired arbitrary-pile witness optimizer

Operator rejection 2026-12-10 (HIGH-severity semantic defect in
`Shufflemath/FiniteDeck/WitnessSelection.lean`): the legacy `wFeasible` used the
same **externally supplied** histogram budget `B` for every exchange schedule,
so feasibility did not depend on the candidate's exchange sequence.  The
zero-exchange candidate `{seq := [], r := (13,13,14)}` was accepted at cost 40
although its actual histogram TV is `89/90`, and the minimum-cost selection
necessarily contained zero exchanges.

This module replaces that API with a **certified executable optimizer**:

* `GenCandidate p` / `GenConfig` — the candidate interface is parameterized by
  the pile count `p` (the six-card witness is the instance `p = 3`);
* `genCertifiedBudget cfg t0 c` — a **per-candidate** budget computed from the
  candidate's **actual ordered exchange sequence** via the LIST-based executable
  histogram evaluator `genExecTableLaw` (exact rational arithmetic mirroring
  `experiments/histogram_protocol.py`), plus the pile telescope.  No budget is
  supplied externally;
* `genFeasible cfg t0 maxLen maxK maxR eps c` — the candidate's cutoff bounds
  and `genCertifiedBudget cfg t0 c < eps` (a `DecidablePred`; it does **not**
  re-scan the domain list, so the operational cutoffs stay non-evaluable only in
  the domain, never in the predicate);
* `gen_zeroExchange_not_feasible` — the operator's counterexample is rejected
  (its certified budget is `11669008/11796480 ≥ 1/1000`);
* `gen_feasible_tv_le_budget` / `gen_feasible_tv_lt` — **operational soundness
  for every accepted candidate**: the actual deck TV of the candidate's literal
  physical kernel (`genPhysicalKernel`, its ordered exchanges followed by its
  terminal riffles) is bounded by its certified budget, via the
  `ArbitraryPileLift` physical certificate `arbitraryPile_deck_certificate`;
* `gen_best_selected_sound` / `genBest_spec` — the selection fold returns the
  same candidate the soundness theorem is stated at;
* `gen_physical_cost` / `gen_physical_cost_weighted` — **cost correspondence**
  (operator review 2026-12-11 §2–§3, Piece D): for every step-legal candidate,
  the declared cost (`genCost`, and the weighted `genWeightedCost`) is exactly
  the `CostedKernel.protocolCost` of its literal physical protocol (the ordered
  pair exchanges followed by its terminal riffles), via
  `arbitraryPile_protocol_cost`;
* `genBest_weighted_spec` / `genBest_weighted_nonempty` / `genPareto_feasible` /
  `genPareto_nondominated` — the weighted-cost selection specification, its
  nonemptiness, and the Pareto-frontier corollaries at the gen-domain keys,
  reusing the `MixedOptimizer`/`MixedSelection` rational-cost framework.

The schedule correspondence reuses the existing `HistogramProtocol` machinery
(`execStepRows`, `execTableLaw`, `tableLaw`, `RepresentsTables`) and the
`WitnessSixCard` witness arithmetic; the new content is the LIST-based evaluator
(computable, no `Finset.toList`), its `RepresentsTables` transfer, and the
budget/certificate identity.
-/

set_option linter.style.haveILetI false

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck
namespace GeneralOptimizer

/-! ## The candidate interface (generalized beyond the six-card instance) -/

/-- A candidate for the arbitrary-pile optimizer: an **ordered** list of
fixed-pair exchange steps `(i, j, k)` (exchange `k` cards between piles `i` and
`j`) followed by terminal riffle counts `r : Fin p → Nat`.  The pile count `p`
is a parameter; the six-card witness is the instance `p = 3`. -/
structure GenCandidate (p : Nat) where
  seq : List (Fin p × Fin p × Nat)
  r : Fin p → Nat
  deriving DecidableEq

/-- The optimizer configuration: deck size `N`, pile count `p`, per-pile
capacities `n`, color count `c`, color map `color : Fin N → Fin c`, and the
size-sum hypothesis `∑ i, n i = N`. -/
structure GenConfig where
  N : Nat
  p : Nat
  n : Fin p → Nat
  c : Nat
  color : Fin N → Fin c
  hsum : (∑ i, n i) = N

export MixedOptimizer (gBest gFolds gFold)

/-! ## Step legality and the typed step list -/

/-- A raw exchange step is legal for capacities `n` when its two piles are
distinct and the exchange size fits in both. -/
def genStepLegal {p : Nat} (n : Fin p → Nat) (t : Fin p × Fin p × Nat) : Bool :=
  decide (t.1 ≠ t.2.1 ∧ t.2.2 ≤ n t.1 ∧ t.2.2 ≤ n t.2.1)

theorem genStepLegal_eq_true {p : Nat} {n : Fin p → Nat} {t : Fin p × Fin p × Nat} :
    genStepLegal n t = true ↔
      (t.1 ≠ t.2.1 ∧ t.2.2 ≤ n t.1 ∧ t.2.2 ≤ n t.2.1) :=
  decide_eq_true_iff

/-- The legal steps of a raw sequence as typed `TableStep`s (illegal steps are
dropped — they are the identity on the histogram and are dropped from the
physical kernel too, so the two sides stay consistent). -/
def genTableSteps {p : Nat} (n : Fin p → Nat) (seq : List (Fin p × Fin p × Nat)) :
    List (TableStep n) :=
  seq.filterMap fun t =>
    if h : genStepLegal n t = true then
      let hp := (genStepLegal_eq_true.mp h)
      some ⟨t.1, t.2.1, t.2.2, hp.1, hp.2.1, hp.2.2⟩
    else none

/-! ## Domain enumeration -/

/-- The legal exchange triples over `p` piles with exchange size `≤ maxK`. -/
def genLegalTriples {p : Nat} (n : Fin p → Nat) (maxK : Nat) :
    List (Fin p × Fin p × Nat) :=
  List.filter (fun t => genStepLegal n t = true)
    ((List.finRange p).flatMap fun i =>
      (List.finRange p).flatMap fun j =>
        (List.range (maxK + 1)).map fun k => (i, j, k))

/-- All exchange sequences of a given length over an alphabet. -/
def genSeqsOfLength {α : Type*} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | len + 1 =>
      (genSeqsOfLength alphabet len).flatMap fun xs =>
        alphabet.map fun t => t :: xs

/-- All exchange sequences of length `≤ maxLen` over an alphabet. -/
def genSeqs {α : Type*} (alphabet : List α) (maxLen : Nat) : List (List α) :=
  (List.range (maxLen + 1)).flatMap fun len => genSeqsOfLength alphabet len

/-- Enumerate all riffle-count vectors `Fin m → Nat` with entries `≤ maxR`. -/
def genRiffleVecsAux (maxR : Nat) : (m : Nat) → List (Fin m → Nat)
  | 0 => [Fin.elim0]
  | m' + 1 =>
      (List.range (maxR + 1)).flatMap fun v =>
        (genRiffleVecsAux maxR m').map fun f =>
          fun i => if h : (i : Nat) = m' then v else f ⟨i.val, by omega⟩

/-- All terminal riffle-count vectors for `p` piles with counts `≤ maxR`. -/
def genRiffleVecs (p maxR : Nat) : List (Fin p → Nat) := genRiffleVecsAux maxR p

/-- The optimizer's candidate domain at a cutoff: every exchange sequence of
length `≤ maxLen` over the legal triples, paired with every riffle-count vector
of entries `≤ maxR`.  The configuration is an **explicit** binder (aligned with
the public C5 consumer's `genDomain cfg ...` application, operator review
2026-12-11 §3). -/
def genDomain (cfg : GenConfig) (maxLen maxK maxR : Nat) : List (GenCandidate cfg.p) :=
  (genSeqs (genLegalTriples cfg.n maxK) maxLen).flatMap fun seq =>
    (genRiffleVecs cfg.p maxR).map fun r => { seq := seq, r := r }

/-! ## Domain coverage: structural membership and specification

The six-card sequence alphabet at the operational cutoff has 12 legal triples,
so `genSeqs` enumerates `12^12 ≈ 8.9e12` sequences: the domain is far too
large for `native_decide` or flat evaluation.  Membership and its component
bounds are therefore proved **structurally**, by induction over the enumeration
recursors (`genSeqsOfLength`, `genRiffleVecsAux`), mirroring the legacy
`WitnessSelection` membership lemmas.  `genDomain_mem_iff` packages the result
as the iff between domain membership and the local bound/legality conditions —
the generic domain-coverage statement of operator review 2026-12-11 §3. -/

section DomainCoverage

variable {α : Type*}

/-- Every sequence produced by `genSeqsOfLength` has exactly the target length. -/
theorem genSeqsOfLength_length (alphabet : List α) :
    ∀ {len : Nat} {l : List α}, l ∈ genSeqsOfLength alphabet len → l.length = len := by
  intro len
  induction len with
  | zero =>
      intro l hl
      simp only [genSeqsOfLength, List.mem_singleton] at hl
      rw [hl]
      rfl
  | succ len ih =>
      intro l hl
      simp only [genSeqsOfLength] at hl
      rcases List.mem_flatMap.mp hl with ⟨xs, hxs, hl'⟩
      rcases List.mem_map.mp hl' with ⟨t, _, htl⟩
      have ht : t :: xs = l := htl
      rw [← ht, List.length_cons, ih hxs]

/-- Every element of a `genSeqsOfLength` sequence comes from the alphabet. -/
theorem genSeqsOfLength_mem (alphabet : List α) :
    ∀ {len : Nat} {l : List α}, l ∈ genSeqsOfLength alphabet len →
      ∀ x ∈ l, x ∈ alphabet := by
  intro len
  induction len with
  | zero =>
      intro l hl x hx
      simp only [genSeqsOfLength, List.mem_singleton] at hl
      rw [hl] at hx
      cases hx
  | succ len ih =>
      intro l hl x hx
      simp only [genSeqsOfLength] at hl
      rcases List.mem_flatMap.mp hl with ⟨xs, hxs, hl'⟩
      rcases List.mem_map.mp hl' with ⟨t, ht, htl⟩
      have htl' : t :: xs = l := htl
      subst htl'
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ht
      · exact ih hxs x hx'

/-- Converse direction: any alphabet sequence of the target length is produced
by `genSeqsOfLength`. -/
theorem genSeqsOfLength_mem_of_length (alphabet : List α) :
    ∀ (len : Nat) (l : List α), l.length = len → (∀ x ∈ l, x ∈ alphabet) →
      l ∈ genSeqsOfLength alphabet len := by
  intro len
  induction len with
  | zero =>
      intro l hl hmem
      cases l with
      | nil => simp [genSeqsOfLength]
      | cons x xs =>
          simp only [List.length_cons] at hl
          omega
  | succ len ih =>
      intro l hl hmem
      cases l with
      | nil =>
          simp only [List.length_nil] at hl
          omega
      | cons x xs =>
          have hlen : xs.length = len := by
            simp only [List.length_cons] at hl
            omega
          have hxs : ∀ y ∈ xs, y ∈ alphabet := fun y hy => hmem y (List.mem_cons_of_mem _ hy)
          have hxi : x ∈ alphabet := hmem x List.mem_cons_self
          have hrec := ih xs hlen hxs
          simp only [genSeqsOfLength]
          exact List.mem_flatMap.mpr ⟨xs, hrec, List.mem_map.mpr ⟨x, hxi, rfl⟩⟩

/-- Any alphabet sequence of length `≤ maxLen` is in `genSeqs`. -/
theorem genSeqs_mem (alphabet : List α) {maxLen : Nat} {l : List α}
    (hlen : l.length ≤ maxLen) (hmem : ∀ x ∈ l, x ∈ alphabet) :
    l ∈ genSeqs alphabet maxLen := by
  simp only [genSeqs]
  exact List.mem_flatMap.mpr ⟨l.length, List.mem_range.mpr (by omega),
    genSeqsOfLength_mem_of_length alphabet l.length l rfl hmem⟩

/-- The specification half: a `genSeqs` member has length `≤ maxLen` and all
its elements come from the alphabet. -/
theorem genSeqs_spec (alphabet : List α) {maxLen : Nat} {l : List α}
    (h : l ∈ genSeqs alphabet maxLen) : l.length ≤ maxLen ∧ ∀ x ∈ l, x ∈ alphabet := by
  simp only [genSeqs] at h
  rcases List.mem_flatMap.mp h with ⟨len, hlen, hl⟩
  have hle : len ≤ maxLen := Nat.le_of_lt_succ (List.mem_range.mp hlen)
  have hl'en : l.length = len := genSeqsOfLength_length alphabet hl
  have hmemb : ∀ x ∈ l, x ∈ alphabet := genSeqsOfLength_mem alphabet hl
  exact ⟨by omega, hmemb⟩

/-- Converse direction for the legal-triple alphabet: a legal step with
exchange size `≤ maxK` is enumerated by `genLegalTriples`. -/
theorem genLegalTriples_mem {p : Nat} (n : Fin p → Nat) (maxK : Nat)
    (t : Fin p × Fin p × Nat) (hleg : genStepLegal n t = true) (hkm : t.2.2 ≤ maxK) :
    t ∈ genLegalTriples n maxK := by
  have heta : t = (t.1, t.2.1, t.2.2) := rfl
  rw [heta, genLegalTriples, List.mem_filter]
  refine ⟨?_, hleg⟩
  apply List.mem_flatMap.mpr
  refine ⟨t.1, List.mem_finRange t.1, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨t.2.1, List.mem_finRange t.2.1, ?_⟩
  apply List.mem_map.mpr
  refine ⟨t.2.2, List.mem_range.mpr (by omega), rfl⟩

/-- The specification half: a `genLegalTriples` member is a legal step with
exchange size `≤ maxK`. -/
theorem genLegalTriples_spec {p : Nat} (n : Fin p → Nat) (maxK : Nat)
    {t : Fin p × Fin p × Nat} (h : t ∈ genLegalTriples n maxK) :
    genStepLegal n t = true ∧ t.2.2 ≤ maxK := by
  rw [genLegalTriples, List.mem_filter] at h
  have hleg : genStepLegal n t = true := h.2
  have hk : t.2.2 ≤ maxK := by
    rcases List.mem_flatMap.mp h.1 with ⟨i, _, hrest⟩
    rcases List.mem_flatMap.mp hrest with ⟨j, _, hmap⟩
    rcases List.mem_map.mp hmap with ⟨k, hkrange, heq⟩
    have h1 : Prod.snd (i, j, k) = Prod.snd t := congrArg Prod.snd heq
    have h2 : Prod.snd (j, k) = Prod.snd t.2 := congrArg Prod.snd h1
    have h3 : k = t.2.2 := h2
    rw [← h3]
    exact Nat.le_of_lt_succ (List.mem_range.mp hkrange)
  exact ⟨hleg, hk⟩

/-- Converse direction for riffle vectors: any entry-bounded vector is
enumerated by `genRiffleVecsAux`.  Induction on the pile count; the successor
step reassembles the vector from its `castSucc` restriction and its last
coordinate, matching the `if (i : Nat) = m'` decomposition of the enumerator. -/
theorem genRiffleVecsAux_mem (maxR : Nat) :
    ∀ (m : Nat) (f : Fin m → Nat), (∀ i, f i ≤ maxR) → f ∈ genRiffleVecsAux maxR m := by
  intro m
  induction m with
  | zero =>
      intro f _
      have hfe : f = Fin.elim0 := by
        funext i
        exact absurd i.isLt (Nat.not_lt_zero i.val)
      rw [hfe]
      simp [genRiffleVecsAux]
  | succ m' ih =>
      intro f hf
      have hfe : (fun i : Fin (m' + 1) =>
          if h : (i : Nat) = m' then f (Fin.last m')
          else (fun j : Fin m' => f j.castSucc) ⟨i.val, by omega⟩) = f := by
        funext i
        by_cases h : (i : Nat) = m'
        · have hi : i = Fin.last m' := Fin.ext h
          have hite : (if h' : (i : Nat) = m' then f (Fin.last m')
              else (fun j : Fin m' => f j.castSucc) ⟨i.val, by omega⟩) = f (Fin.last m') := by
            rw [dite_eq_left h]
          rw [hite, hi]
        · have hite : (if h' : (i : Nat) = m' then f (Fin.last m')
              else (fun j : Fin m' => f j.castSucc) ⟨i.val, by omega⟩)
              = (fun j : Fin m' => f j.castSucc) ⟨i.val, by omega⟩ := by
            rw [dite_eq_right h]
          rw [hite]
          rfl
      have hrec := ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
      simp only [genRiffleVecsAux]
      exact List.mem_flatMap.mpr ⟨f (Fin.last m'),
        List.mem_range.mpr (by have := hf (Fin.last m'); omega),
        List.mem_map.mpr ⟨fun j => f j.castSucc, hrec, hfe⟩⟩

/-- The specification half: every enumerated riffle vector has entries
`≤ maxR`. -/
theorem genRiffleVecsAux_spec (maxR : Nat) :
    ∀ (m : Nat) (f : Fin m → Nat), f ∈ genRiffleVecsAux maxR m → ∀ i, f i ≤ maxR := by
  intro m
  induction m with
  | zero => intro f _ i; exact absurd i.isLt (Nat.not_lt_zero i.val)
  | succ m' ih =>
      intro f hf i
      simp only [genRiffleVecsAux] at hf
      rcases List.mem_flatMap.mp hf with ⟨v, hv, hmap⟩
      rcases List.mem_map.mp hmap with ⟨g, hg, hfg⟩
      have hgv : ∀ j : Fin m', g j ≤ maxR := ih g hg
      have hvv : v ≤ maxR := Nat.le_of_lt_succ (List.mem_range.mp hv)
      have hpt : ∀ (j : Fin (m' + 1)),
          (if h : (j : Nat) = m' then v else g ⟨j.val, by omega⟩) = f j := by
        intro j
        exact congrFun hfg j
      by_cases hi : (i : Nat) = m'
      · have h2 := hpt i
        rw [dite_eq_left hi] at h2
        rw [← h2]
        exact hvv
      · have h2 := hpt i
        rw [dite_eq_right hi] at h2
        rw [← h2]
        exact hgv ⟨i.val, by omega⟩

/-- Riffle-vector membership at the wrapper level. -/
theorem genRiffleVecs_mem (p maxR : Nat) {r : Fin p → Nat}
    (hr : ∀ i, r i ≤ maxR) : r ∈ genRiffleVecs p maxR :=
  genRiffleVecsAux_mem maxR p r hr

/-- Riffle-vector specification at the wrapper level. -/
theorem genRiffleVecs_spec (p maxR : Nat) {r : Fin p → Nat}
    (h : r ∈ genRiffleVecs p maxR) : ∀ i, r i ≤ maxR :=
  genRiffleVecsAux_spec maxR p r h

/-- **Domain membership, constructive direction**: a candidate whose sequence
is length-bounded, built from legal triples, and whose riffle vector is
entry-bounded is in the enumerated domain. -/
theorem genDomain_mem {cfg : GenConfig} {maxLen maxK maxR : Nat} {c : GenCandidate cfg.p}
    (hlen : c.seq.length ≤ maxLen)
    (hleg : ∀ t ∈ c.seq, t ∈ genLegalTriples cfg.n maxK)
    (hrb : ∀ i, c.r i ≤ maxR) :
    c ∈ genDomain cfg maxLen maxK maxR := by
  have hceta : c = { seq := c.seq, r := c.r } := rfl
  rw [hceta, genDomain]
  refine List.mem_flatMap.mpr ⟨c.seq, ?_, ?_⟩
  · exact genSeqs_mem (genLegalTriples cfg.n maxK) hlen (fun t ht => hleg t ht)
  · refine List.mem_map.mpr ⟨c.r, ?_, rfl⟩
    exact genRiffleVecs_mem cfg.p maxR hrb

/-- **Domain specification**: every enumerated domain candidate satisfies the
length bound, per-step legality with the exchange-size cutoff, and the riffle
entry bound. -/
theorem genDomain_spec {cfg : GenConfig} {maxLen maxK maxR : Nat} {c : GenCandidate cfg.p}
    (h : c ∈ genDomain cfg maxLen maxK maxR) :
    c.seq.length ≤ maxLen ∧
      (∀ t ∈ c.seq, genStepLegal cfg.n t = true ∧ t.2.2 ≤ maxK) ∧
      ∀ i, c.r i ≤ maxR := by
  rw [genDomain] at h
  rcases List.mem_flatMap.mp h with ⟨seq, hseq, hc⟩
  rcases List.mem_map.mp hc with ⟨r, hr, hcr⟩
  have hseq_eq : seq = c.seq := congrArg GenCandidate.seq hcr
  have hr_eq : r = c.r := congrArg GenCandidate.r hcr
  subst hseq_eq
  subst hr_eq
  have hsp := genSeqs_spec (genLegalTriples cfg.n maxK) hseq
  refine ⟨?_, ?_, ?_⟩
  · exact hsp.1
  · intro t ht
    exact genLegalTriples_spec cfg.n maxK (hsp.2 t ht)
  · exact genRiffleVecs_spec cfg.p maxR hr

/-- **Generic domain coverage** (operator review 2026-12-11 §3): domain
membership is equivalent to the local bound and legality conditions.  The
selection theorems consume the backward direction to certify the witness as an
accepted domain member without enumerating the domain. -/
theorem genDomain_mem_iff {cfg : GenConfig} {maxLen maxK maxR : Nat}
    {c : GenCandidate cfg.p} :
    c ∈ genDomain cfg maxLen maxK maxR ↔
      c.seq.length ≤ maxLen ∧
        (∀ t ∈ c.seq, genStepLegal cfg.n t = true ∧ t.2.2 ≤ maxK) ∧
        ∀ i, c.r i ≤ maxR := by
  constructor
  · exact genDomain_spec
  · rintro ⟨hlen, hleg, hrb⟩
    exact genDomain_mem hlen
      (fun t ht => genLegalTriples_mem cfg.n maxK t (hleg t ht).1 (hleg t ht).2) hrb

end DomainCoverage

/-! ## Declared cost and the pile telescope -/

/-- The declared cost of a candidate: its exchange length plus its total riffle
count. -/
def genCost {p : Nat} (c : GenCandidate p) : Nat :=
  c.seq.length + ((List.finRange p).map (fun i => c.r i)).sum

/-- `x` is better than `y` when its declared cost is strictly smaller. -/
def genBetter {p : Nat} (x y : GenCandidate p) : Prop := genCost x < genCost y

instance {p : Nat} : DecidableRel (genBetter (p := p)) := fun _ _ => inferInstanceAs
  (Decidable (genCost _ < genCost _))

theorem genBetter_le {p : Nat} {x y : GenCandidate p} (h : genBetter x y) :
    genCost x ≤ genCost y := Nat.le_of_lt h

theorem genBetter_not_le {p : Nat} {x y : GenCandidate p} (h : ¬ genBetter x y) :
    genCost y ≤ genCost x := Nat.le_of_not_gt h

/-- The pile telescope bound of a candidate's riffle counts:
`∑ i, C(n i, 2) / 2^(r i)` (computable; tied to the noncomputable
`pileTelescopeBound`). -/
def genTelescope {p : Nat} (n r : Fin p → Nat) : Rat :=
  ((List.finRange p).map (fun i => ((n i).choose 2 : Rat) / (2 ^ r i : Nat))).sum

theorem genTelescope_eq {p : Nat} (n r : Fin p → Nat) :
    genTelescope n r = pileTelescopeBound p n (fun i => 2 ^ r i) := by
  simp [genTelescope, pileTelescopeBound]

/-! ## The profile enumeration (computable; mirrors `execProfiles`) -/

/-- Extend `f : Fin m' → Fin (k+1)` at the new last index with the value `v`:
the pointwise extension used by the profile enumeration. -/
def genExtendProfile {m' k : Nat} (f : Fin m' → Fin (k + 1)) (v : Fin (k + 1)) :
    Fin (m' + 1) → Fin (k + 1) :=
  fun i => if h : (i : Nat) = m' then v else f ⟨i.val, by omega⟩

theorem genExtendProfile_apply {m' k : Nat} (f : Fin m' → Fin (k + 1)) (v : Fin (k + 1))
    (i : Fin (m' + 1)) :
    genExtendProfile f v i = if h : (i : Nat) = m' then v else f ⟨i.val, by omega⟩ := rfl

theorem genExtendProfile_last {m' k : Nat} (f : Fin m' → Fin (k + 1)) (v : Fin (k + 1)) :
    genExtendProfile f v (Fin.last m') = v := by
  rw [genExtendProfile_apply, dite_eq_left (Fin.val_last m')]

theorem genExtendProfile_castSucc {m' k : Nat} (f : Fin m' → Fin (k + 1))
    (v : Fin (k + 1)) (y : Fin m') :
    genExtendProfile f v (Fin.castSucc y) = f y := by
  have hne : ¬((Fin.castSucc y : Nat) = m') := by
    have hcast : (Fin.castSucc y : Nat) = (y : Nat) := rfl
    omega
  rw [genExtendProfile_apply, dite_eq_right hne]
  congr 1

theorem gen_extendProfile_injective {m' k : Nat} (f : Fin m' → Fin (k + 1)) :
    Function.Injective (genExtendProfile f) := by
  intro v w h
  have h' := congrFun h (Fin.last m')
  rw [genExtendProfile_last, genExtendProfile_last] at h'
  exact h'

/-- All functions `Fin m → Fin (k+1)`, as a list: the computable enumeration
mirroring `Finset.univ` of bounded profiles. -/
def genEnumProfilesAux (k : Nat) : (m : Nat) → List (Fin m → Fin (k + 1))
  | 0 => [Fin.elim0]
  | m' + 1 =>
      (genEnumProfilesAux k m').flatMap fun f =>
        (List.finRange (k + 1)).map fun v => genExtendProfile f v

def genEnumProfiles (m k : Nat) : List (Fin m → Fin (k + 1)) := genEnumProfilesAux k m

theorem genEnumProfilesAux_complete (k : Nat) :
    ∀ (m : Nat) (a : Fin m → Fin (k + 1)), a ∈ genEnumProfilesAux k m := by
  intro m
  induction m with
  | zero =>
      intro a
      have ha : a = Fin.elim0 := funext fun i => absurd i.isLt (Nat.not_lt_zero _)
      rw [ha]
      simp [genEnumProfilesAux]
  | succ m' ih =>
      intro a
      simp only [genEnumProfilesAux]
      refine List.mem_flatMap.mpr ⟨fun y => a (Fin.castSucc y), ih _, ?_⟩
      refine List.mem_map.mpr ⟨a (Fin.last m'), List.mem_finRange _, ?_⟩
      funext i
      by_cases hi : (i : Nat) = m'
      · have hi' : i = Fin.last m' := by
          apply Fin.val_injective
          rw [Fin.val_last]
          exact hi
        rw [hi', genExtendProfile_last]
      · rw [genExtendProfile_apply, dite_eq_right hi]
        congr 1

theorem genEnumProfilesAux_nodup (k m : Nat) : (genEnumProfilesAux k m).Nodup := by
  induction m with
  | zero => simp [genEnumProfilesAux]
  | succ m' ih =>
      simp only [genEnumProfilesAux]
      refine List.nodup_flatMap.mpr ⟨fun f _ =>
        List.Nodup.map (gen_extendProfile_injective f) (List.nodup_finRange (k + 1)), ?_⟩
      refine List.Pairwise.imp ?_
        (List.Nodup.pairwise_of_forall_ne ih (fun _ _ _ _ h => h))
      intro a b hne
      simp only [Function.onFun, List.disjoint_left]
      intro x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨v1, _, hx1'⟩
      rcases List.mem_map.mp hx2 with ⟨v2, _, hx2'⟩
      have hab : a = b := by
        funext y
        have e1 : x (Fin.castSucc y) = a y := by rw [← hx1', genExtendProfile_castSucc]
        have e2 : x (Fin.castSucc y) = b y := by rw [← hx2', genExtendProfile_castSucc]
        rw [← e1, e2]
      exact hne hab

theorem genEnumProfiles_complete (m k : Nat) (a : Fin m → Fin (k + 1)) :
    a ∈ genEnumProfiles m k :=
  genEnumProfilesAux_complete k m a

theorem genEnumProfiles_nodup (m k : Nat) : (genEnumProfiles m k).Nodup :=
  genEnumProfilesAux_nodup k m

/-- The two-pile binomial denominator of `execQuotientMass`, spelled out so the
LIST evaluator's masses delta-match the Finset masses. -/
def genExecDenom {p c : Nat} (H : Fin p → Fin c → Nat) (i j : Fin p) (k : Nat) : Nat :=
  Nat.choose (∑ h, H i h) k * Nat.choose (∑ h, H j h) k

/-- The LIST version of `execProfiles`: the bounded profiles summing to `k`
with components bounded by `src`, as a computable list. -/
def genExecProfilesList {c : Nat} (src : Fin c → Nat) (k : Nat) :
    List (BoundedProfile c k) :=
  (genEnumProfiles c k).filter
    (fun a => decide ((∑ h, (a h).val) = k ∧ ∀ h, (a h).val ≤ src h))

theorem gen_mem_execProfilesList {c : Nat} (src : Fin c → Nat) (k : Nat)
    (a : BoundedProfile c k) :
    a ∈ genExecProfilesList src k ↔ a ∈ execProfiles src k := by
  rw [genExecProfilesList, List.mem_filter]
  simp only [decide_eq_true_iff]
  rw [and_iff_right (genEnumProfiles_complete c k a)]
  exact mem_execProfiles.symm

theorem gen_nodup_execProfilesList {c : Nat} (src : Fin c → Nat) (k : Nat) :
    (genExecProfilesList src k).Nodup :=
  List.Nodup.filter _ (genEnumProfiles_nodup c k)

theorem gen_toFinset_cons [DecidableEq α] (a : α) (l : List α) :
    (a :: l).toFinset = insert a l.toFinset := by
  apply Finset.ext
  intro x
  simp [List.mem_toFinset]

theorem gen_listSum_toFinset {α M : Type*} [DecidableEq α] [AddCommMonoid M] :
    ∀ (l : List α) (_hl : l.Nodup) (f : α → M), (l.map f).sum = l.toFinset.sum f := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a l ih =>
      intro hl f
      have hnot : a ∉ l := (List.nodup_cons.mp hl).1
      have hnod : l.Nodup := (List.nodup_cons.mp hl).2
      simp only [List.map_cons, List.sum_cons]
      rw [gen_toFinset_cons, Finset.sum_insert (by rwa [List.mem_toFinset]), ih hnod f]

theorem gen_toFinset_product [DecidableEq α] [DecidableEq β] (l₁ : List α) (l₂ : List β) :
    (l₁.product l₂).toFinset = l₁.toFinset.product l₂.toFinset := by
  apply Finset.ext
  intro x
  rcases x with ⟨a, b⟩
  simp [List.mem_toFinset, Finset.mem_product]

theorem gen_toFinset_execProfiles {c : Nat} (src : Fin c → Nat) (k : Nat) :
    (genExecProfilesList src k).toFinset = execProfiles src k := by
  apply Finset.ext
  intro a
  rw [List.mem_toFinset, gen_mem_execProfilesList src k a]

/-! ## The LIST-based executable histogram evaluator

Computable mirrors of `HistogramProtocol`'s noncomputable `execStepRows` /
`execTableLaw`: one row per **ordered profile pair** (no `Finset.toList`, no
image deduplication — duplicate destinations are merged by `execMergeAll`
exactly as in the protocol), with exact rational masses `w * numerator /
denominator`.  The bridge theorems below show these lists have the same
`tableProb` / `psMassSum` behaviour as the Finset protocol, hence represent the
same kernels. -/

/-! #### Local copies of the two `ExecutableProfile` arithmetic primitives

`execNumerator` and `execUpdate` each carry an implicit `{k}` that does not
occur in their bodies, so the LCNF `ReduceArity` pass spawns `…_redArg`
variants for them.  Those variants live only on the C-codegen path: the
interpreter IR of `ExecutableProfile` contains the plain declarations but
**not** their `_redArg` siblings, and the library builds no shared object.  A
`native_decide` that *executes* a path through the imported `execNumerator`
therefore fails at runtime with “Could not find native implementation of
external declaration `…execNumerator._redArg`”.  Mirroring the two primitives
**locally** — with byte-identical bodies, hence `rfl`-equal to the originals —
keeps the executed histogram-evolution chain entirely inside this module, where
the on-the-fly compilation resolves the `_redArg` variants from the same
compilation unit.  The bridge theorems below connect the local copies back to
the protocol's `execQuotientMass` through the `rfl` equations
`genExecNumerator_eq` / `genExecUpdate_eq`. -/

/-- Local, byte-identical copy of `ExecutableProfile.execNumerator`. -/
def genExecNumerator {c k : Nat} (src dst : Fin c → Nat) (a b : BoundedProfile c k) : Nat :=
  (∏ h, Nat.choose (src h) (a h).val) * (∏ h, Nat.choose (dst h) (b h).val)

/-- Local, byte-identical copy of `ExecutableProfile.execUpdate`. -/
def genExecUpdate {p c k : Nat} (H : Fin p → Fin c → Nat) (i j : Fin p)
    (a b : BoundedProfile c k) : Fin p → Fin c → Nat :=
  fun l h => if l = i then H i h - (a h).val + (b h).val
    else if l = j then H j h - (b h).val + (a h).val
    else H l h

theorem genExecNumerator_eq {c k : Nat} (src dst : Fin c → Nat)
    (a b : BoundedProfile c k) :
    genExecNumerator src dst a b = execNumerator src dst a b := rfl

theorem genExecUpdate_eq {p c k : Nat} (H : Fin p → Fin c → Nat) (i j : Fin p)
    (a b : BoundedProfile c k) :
    genExecUpdate H i j a b = execUpdate H i j a b := rfl

/-! #### Local copies of the two `HistogramProtocol` merge primitives

Two compilation artifacts block *executing* the imported merge functions under
`native_decide`: (i) `execMergeAll`'s `List.foldl` lambda is mono-specialized
to `List.foldl._at_…execMergeAll.spec_0`, and (ii) the imported `execMergeRow`
itself has no native symbol in the library build.  Both artifacts — like the
`_redArg` variants above — are absent from `HistogramProtocol`'s interpreter
IR, so a `native_decide` that executes the exchange chain fails at runtime when
it reaches the merge step.  Mirroring **both** merge functions locally keeps
the executed chain entirely inside this module, where the on-the-fly
compilation resolves the mono artifacts from the same compilation unit.

The copies are *not* `rfl`-equal to the originals (their recursive calls
mention the local names, so the stuck-term comparison does not converge), hence
`genExecMergeRow_eq` / `genExecMergeAll_eq` are proved by induction.  The
bridge join points rewrite with these equations to match the protocol's
`execMergeAll`-based statements syntactically. -/

/-- Local, structural copy of `HistogramProtocol.execMergeRow`. -/
def genExecMergeRow {p c : Nat} (row : (Fin p → Fin c → Nat) × Rat)
    (d : List ((Fin p → Fin c → Nat) × Rat)) : List ((Fin p → Fin c → Nat) × Rat) :=
  match d with
  | [] => [row]
  | r :: rs => if r.1 = row.1 then (r.1, r.2 + row.2) :: rs else r :: genExecMergeRow row rs

/-- Local, structural copy of `HistogramProtocol.execMergeAll`. -/
def genExecMergeAll {p c : Nat} (ps d : List ((Fin p → Fin c → Nat) × Rat)) :
    List ((Fin p → Fin c → Nat) × Rat) :=
  ps.foldl (fun acc row => genExecMergeRow row acc) d

theorem genExecMergeRow_eq {p c : Nat} (row : (Fin p → Fin c → Nat) × Rat)
    (d : List ((Fin p → Fin c → Nat) × Rat)) :
    genExecMergeRow row d = execMergeRow row d := by
  induction d with
  | nil => rfl
  | cons r rs ih => simp only [genExecMergeRow, execMergeRow, ih]

theorem genExecMergeAll_eq {p c : Nat} (ps d : List ((Fin p → Fin c → Nat) × Rat)) :
    genExecMergeAll ps d = execMergeAll ps d := by
  induction ps with
  | nil => rfl
  | cons q qs _ih =>
      simp only [genExecMergeAll, execMergeAll, List.foldl_cons, genExecMergeRow_eq]

def genExecStepRowPairs {p c : Nat} (H : Fin p → Fin c → Nat) (w : Rat)
    (i j : Fin p) (k : Nat) : List ((Fin p → Fin c → Nat) × Rat) :=
  (List.product (genExecProfilesList (H i) k) (genExecProfilesList (H j) k)).map
    (fun ab => (genExecUpdate H i j ab.1 ab.2,
      w * genExecNumerator (H i) (H j) ab.1 ab.2 / (genExecDenom H i j k : Rat)))

def genExecStepRows {p c : Nat} (d : List ((Fin p → Fin c → Nat) × Rat))
    (i j : Fin p) (k : Nat) : List ((Fin p → Fin c → Nat) × Rat) :=
  List.foldl (fun acc row => genExecMergeAll (genExecStepRowPairs row.1 row.2 i j k) acc) [] d

/-- The LIST evaluator on a raw exchange sequence: legal steps are applied in
order (each through `genExecStepRows`), illegal steps are the identity — the
same convention as `genTableSteps`, so the two sides stay consistent. -/
def genExecTableLaw {p c : Nat} (n : Fin p → Nat)
    (seq : List (Fin p × Fin p × Nat)) (d : List ((Fin p → Fin c → Nat) × Rat)) :
    List ((Fin p → Fin c → Nat) × Rat) :=
  seq.foldl (fun d t =>
    if _h : genStepLegal n t = true then genExecStepRows d t.1 t.2.1 t.2.2 else d) d

/-! ## The bridge to `HistogramProtocol` -/

section GenBridge

variable {N p c : Nat} {n : Fin p → Nat} {color : Fin N → Fin c}

local notation "GenHistObs" =>
  @GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color)

theorem gen_execStepRowPairs_feasible (H : Fin p → Fin c → Nat) (w : Rat) (i j : Fin p)
    (k : Nat) (hij : i ≠ j) (hH : tableFeasible color n H) :
    ∀ row ∈ genExecStepRowPairs H w i j k, tableFeasible color n row.1 := by
  intro row hrow
  simp only [genExecStepRowPairs, List.mem_map] at hrow
  rcases hrow with ⟨⟨ab₁, ab₂⟩, hab, rfl⟩
  rcases List.mem_product.mp hab with ⟨h₁, h₂⟩
  have h₁' : ab₁ ∈ execProfiles (H i) k := (gen_mem_execProfilesList (H i) k ab₁).mp h₁
  have h₂' : ab₂ ∈ execProfiles (H j) k := (gen_mem_execProfilesList (H j) k ab₂).mp h₂
  exact execUpdate_tableFeasible H i j hij hH h₁' h₂'

/-- The LIST evaluator's per-step mass identity: the merged mass at `tableOf x`
equals the protocol's `w * execQuotientMass`, computed pair-by-pair instead of
via the landing-set image. -/
theorem gen_psMassSum_pairs (H : Fin p → Fin c → Nat) (w : Rat) (i j : Fin p) (k : Nat)
    (x : GenHistObs) :
    psMassSum (genExecStepRowPairs H w i j k) x
      = w * execQuotientMass H i j k (tableOf x) := by
  simp only [genExecStepRowPairs, psMassSum]
  -- `genExecStepRowPairs` now unfolds to the local copies `genExecUpdate` /
  -- `genExecNumerator`; convert them back to the `ExecutableProfile` originals
  -- (they are `rfl`-equal) so the rest of the bridge — stated in terms of
  -- `execUpdate` / `execNumerator` / `execLandingSet` — matches syntactically.
  simp only [genExecUpdate_eq, genExecNumerator_eq]
  rw [List.map_map]
  have hcomp : (fun row => if row.1 = tableOf x then row.2 else 0) ∘
      (fun (ab : BoundedProfile c k × BoundedProfile c k) =>
        (execUpdate H i j ab.1 ab.2,
          w * execNumerator (H i) (H j) ab.1 ab.2 / (genExecDenom H i j k : Rat)))
      = fun (ab : BoundedProfile c k × BoundedProfile c k) =>
        if execUpdate H i j ab.1 ab.2 = tableOf x
          then w * execNumerator (H i) (H j) ab.1 ab.2 / (genExecDenom H i j k : Rat)
          else 0 := by
    funext ab
    simp
  rw [hcomp]
  have hL : ((genExecProfilesList (H i) k).product (genExecProfilesList (H j) k)).Nodup :=
    List.Nodup.product (gen_nodup_execProfilesList (H i) k)
      (gen_nodup_execProfilesList (H j) k)
  rw [gen_listSum_toFinset _ hL]
  rw [gen_toFinset_product]
  rw [gen_toFinset_execProfiles (H i) k, gen_toFinset_execProfiles (H j) k]
  rw [← Finset.sum_filter]
  have hLand : Finset.filter (fun ab => execUpdate H i j ab.1 ab.2 = tableOf x)
      ((execProfiles (H i) k).product (execProfiles (H j) k))
      = execLandingSet H i j k (tableOf x) := by
    apply Finset.ext
    intro ab
    simp [execLandingSet, Finset.mem_filter, Finset.mem_product]
  rw [hLand]
  have hterm : ∀ ab ∈ execLandingSet H i j k (tableOf x),
      w * execNumerator (H i) (H j) ab.1 ab.2 / (genExecDenom H i j k : Rat)
        = w * (execNumerator (H i) (H j) ab.1 ab.2 / (genExecDenom H i j k : Rat)) := by
    intro ab _
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_assoc _ _ _
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.mul_sum]
  rw [← Finset.sum_div]
  simp [execQuotientMass, genExecDenom]

/-- Fold form of the LIST evaluator's one-step pointwise mass, mirroring
`HistogramProtocol.tableProb_execStepRows_foldl` with `genExecStepRowPairs` in
place of `execStepRowOf`. -/
theorem gen_tableProb_execStepRows_foldl
    (d₀ d : List ((Fin p → Fin c → Nat) × Rat)) (i j : Fin p) (k : Nat) (x : GenHistObs) :
    tableProb
      (List.foldl (fun acc row => execMergeAll (genExecStepRowPairs row.1 row.2 i j k) acc) d₀ d) x
      = tableProb d₀ x
        + (d.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
  induction d generalizing d₀ with
  | nil => simp
  | cons row rec ih =>
    have hrec := ih (execMergeAll (genExecStepRowPairs row.1 row.2 i j k) d₀)
    calc
      tableProb
        (List.foldl (fun acc row => execMergeAll (genExecStepRowPairs row.1 row.2 i j k) acc)
          d₀ (row :: rec)) x
        = tableProb
          (List.foldl (fun acc row => execMergeAll (genExecStepRowPairs row.1 row.2 i j k) acc)
            (execMergeAll (genExecStepRowPairs row.1 row.2 i j k) d₀) rec) x := by rfl
      _ = tableProb (execMergeAll (genExecStepRowPairs row.1 row.2 i j k) d₀) x
          + (rec.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := hrec
      _ = tableProb d₀ x + psMassSum (genExecStepRowPairs row.1 row.2 i j k) x
          + (rec.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
            rw [execMergeAll_tableProb]
      _ = tableProb d₀ x + row.2 * execQuotientMass row.1 i j k (tableOf x)
          + (rec.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
            rw [gen_psMassSum_pairs]
      _ = tableProb d₀ x
          + ((row :: rec).map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
            simp only [List.map_cons, List.sum_cons]
            ring

/-- The pointwise mass of a one-step LIST-evaluator image. -/
theorem gen_tableProb_execStepRows (d : List ((Fin p → Fin c → Nat) × Rat))
    (i j : Fin p) (k : Nat) (x : GenHistObs) :
    tableProb (genExecStepRows d i j k) x
      = (d.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
  have h := gen_tableProb_execStepRows_foldl [] d i j k x
  -- `genExecStepRows` unfolds to the local `genExecMergeAll`; rewrite it back to
  -- the protocol's `execMergeAll` so the goal matches the fold theorem exactly.
  simpa [genExecStepRows, tableProb, genExecMergeAll_eq] using h

/-! #### One-step LIST evaluator preserves the `RepresentsTables` invariants -/

/-- The LIST-evaluator one-step image has nodup table keys. -/
theorem gen_execStepRows_nodup (d : List ((Fin p → Fin c → Nat) × Rat)) (i j : Fin p) (k : Nat) :
    ((genExecStepRows d i j k).map Prod.fst).Nodup := by
  have aux : ∀ (ls : List ((Fin p → Fin c → Nat) × Rat))
      (acc : List ((Fin p → Fin c → Nat) × Rat)),
      (acc.map Prod.fst).Nodup →
      ((List.foldl (fun (a : List ((Fin p → Fin c → Nat) × Rat))
          (row : (Fin p → Fin c → Nat) × Rat) =>
          execMergeAll (genExecStepRowPairs row.1 row.2 i j k) a) acc ls).map Prod.fst).Nodup := by
    intro ls
    induction ls with
    | nil => intro acc hacc; simpa using hacc
    | cons q qs ihq =>
        intro acc hacc
        have hq : ((execMergeAll (genExecStepRowPairs q.1 q.2 i j k) acc).map Prod.fst).Nodup :=
          execMergeAll_nodup (genExecStepRowPairs q.1 q.2 i j k) acc hacc
        simp only [List.foldl_cons]
        exact ihq _ hq
  induction d with
  | nil => simp [genExecStepRows]
  | cons S rs ih =>
      have hS : ((execMergeAll (genExecStepRowPairs S.1 S.2 i j k) []).map Prod.fst).Nodup :=
        execMergeAll_nodup (genExecStepRowPairs S.1 S.2 i j k) [] (by simp)
      -- rewrite the local `genExecMergeAll` back to the protocol's `execMergeAll`
      simp only [genExecStepRows, List.foldl_cons, genExecMergeAll_eq]
      exact aux rs _ hS

/-- The LIST-evaluator one-step image stays table-feasible. -/
theorem gen_execStepRows_feasible (d : List ((Fin p → Fin c → Nat) × Rat)) (i j : Fin p) (k : Nat)
    (hij : i ≠ j)
    (hd : ∀ row ∈ d, tableFeasible color n row.1) :
    ∀ row ∈ genExecStepRows d i j k, tableFeasible color n row.1 := by
  have aux : ∀ (ls : List ((Fin p → Fin c → Nat) × Rat))
      (acc : List ((Fin p → Fin c → Nat) × Rat)),
      (∀ row ∈ acc, tableFeasible color n row.1) →
      (∀ row ∈ ls, tableFeasible color n row.1) →
      (∀ row ∈ List.foldl (fun (a : List ((Fin p → Fin c → Nat) × Rat))
          (row : (Fin p → Fin c → Nat) × Rat) =>
          execMergeAll (genExecStepRowPairs row.1 row.2 i j k) a) acc ls,
        tableFeasible color n row.1) := by
    intro ls
    induction ls with
    | nil => intro acc hacc _; simp only [List.foldl_nil]; exact hacc
    | cons q qs ihq =>
        intro acc hacc hls
        have hq : ∀ row ∈ execMergeAll (genExecStepRowPairs q.1 q.2 i j k) acc,
            tableFeasible color n row.1 :=
          execMergeAll_feasible (genExecStepRowPairs q.1 q.2 i j k) acc
            (gen_execStepRowPairs_feasible q.1 q.2 i j k hij
              (hls q (List.mem_cons.mpr (Or.inl rfl))))
            hacc
        simp only [List.foldl_cons]
        exact ihq _ hq (fun s hs => hls s (List.mem_cons.mpr (Or.inr hs)))
  -- `genExecStepRows` unfolds to the local `genExecMergeAll`; rewrite it back to
  -- the protocol's `execMergeAll` so `aux`'s conclusion matches syntactically.
  simp only [genExecStepRows, genExecMergeAll_eq]
  exact aux d [] (by simp) hd

/-- One-step `represents` preservation for the LIST evaluator. -/
theorem gen_execStepRows_represents_step (d : List ((Fin p → Fin c → Nat) × Rat))
    (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j)
    [FI : Fintype GenHistObs] [DEQ : DecidableEq GenHistObs]
    (mu : Dist GenHistObs) (hrep : ∀ x, tableProb d x = Dist.mass mu x)
    (hd : (d.map Prod.fst).Nodup) (hkey : ∀ row ∈ d, tableFeasible color n row.1)
    (x : GenHistObs) :
    tableProb (genExecStepRows d i j k) x =
      Dist.mass (FiniteKernel.apply mu (fixedPairQuotient color i j k hij hki hkj)) x := by
  classical
  rw [gen_tableProb_execStepRows, map_sum_eq_univ_sum d i j k hij hki hkj hd hkey]
  have hsumeq : ∑ y ∈ (Finset.univ : Finset GenHistObs),
      tableProb d y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x
      = ∑ y ∈ (Finset.univ : Finset GenHistObs),
        Dist.mass mu y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x := by
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [hrep y]
  rw [hsumeq, ← FiniteKernel.apply_mass]

/-! #### Cons reduction and the sequence-level correspondence -/

/-- A legal head step advances the LIST exchange table law by one
`genExecStepRows` application. -/
theorem gen_execTableLaw_cons_of_legal {t : Fin p × Fin p × Nat}
    {ss : List (Fin p × Fin p × Nat)}
    {d : List ((Fin p → Fin c → Nat) × Rat)} (hleg : genStepLegal n t = true) :
    genExecTableLaw n (t :: ss) d = genExecTableLaw n ss (genExecStepRows d t.1 t.2.1 t.2.2) := by
  simp only [genExecTableLaw, List.foldl_cons, dite_eq_left hleg]

/-- An illegal head step is the identity on the LIST exchange table law (it is
dropped, matching the physical side where it contributes nothing). -/
theorem gen_execTableLaw_cons_of_illegal {t : Fin p × Fin p × Nat}
    {ss : List (Fin p × Fin p × Nat)}
    {d : List ((Fin p → Fin c → Nat) × Rat)} (hleg : ¬ (genStepLegal n t = true)) :
    genExecTableLaw n (t :: ss) d = genExecTableLaw n ss d := by
  simp only [genExecTableLaw, List.foldl_cons, dite_eq_right hleg]

/-- A legal head step is retained as a typed `TableStep`. -/
theorem gen_tableSteps_cons_of_legal {t : Fin p × Fin p × Nat}
    {ss : List (Fin p × Fin p × Nat)} (hleg : genStepLegal n t = true) :
    genTableSteps n (t :: ss) =
      (⟨t.1, t.2.1, t.2.2, (genStepLegal_eq_true.mp hleg).1,
        (genStepLegal_eq_true.mp hleg).2.1, (genStepLegal_eq_true.mp hleg).2.2⟩
        : TableStep n)
        :: genTableSteps n ss := by
  have hft : (if h : genStepLegal n t = true then
      let hp := (genStepLegal_eq_true.mp h)
      some (⟨t.1, t.2.1, t.2.2, hp.1, hp.2.1, hp.2.2⟩ : TableStep n)
    else none)
      = some (⟨t.1, t.2.1, t.2.2, (genStepLegal_eq_true.mp hleg).1,
        (genStepLegal_eq_true.mp hleg).2.1, (genStepLegal_eq_true.mp hleg).2.2⟩
        : TableStep n) :=
    dite_eq_left hleg
  simp only [genTableSteps, List.filterMap_cons, hft]

/-- An illegal head step is dropped from the typed steps. -/
theorem gen_tableSteps_cons_of_illegal {t : Fin p × Fin p × Nat}
    {ss : List (Fin p × Fin p × Nat)} (hleg : ¬ (genStepLegal n t = true)) :
    genTableSteps n (t :: ss) = genTableSteps n ss := by
  have hft : (if h : genStepLegal n t = true then
      let hp := (genStepLegal_eq_true.mp h)
      some (⟨t.1, t.2.1, t.2.2, hp.1, hp.2.1, hp.2.2⟩ : TableStep n)
    else none) = none :=
    dite_eq_right hleg
  simp only [genTableSteps, List.filterMap_cons, hft]

/-- The sequence-level correspondence: the LIST executable histogram law after
a raw candidate exchange sequence represents the semantic table law after the
typed legal steps of the same sequence. Illegal steps are dropped on both
sides (identity on the histogram; no kernel factor), so the correspondence is
by induction on the raw sequence with a legality split at each head. -/
theorem gen_execTableLaw_represents {seq : List (Fin p × Fin p × Nat)}
    [FI : Fintype GenHistObs] [DEQ : DecidableEq GenHistObs] :
    ∀ (d : List ((Fin p → Fin c → Nat) × Rat)) (mu : Dist GenHistObs),
      RepresentsTables d mu →
      RepresentsTables (genExecTableLaw n seq d) (tableLaw (genTableSteps n seq) mu) := by
  induction seq with
  | nil =>
      intro d mu hrep
      simpa [genExecTableLaw, genTableSteps, tableLaw] using hrep
  | cons t ss ih =>
      intro d mu hrep
      by_cases hleg : genStepLegal n t = true
      · have hp := (genStepLegal_eq_true.mp hleg)
        have hstep : RepresentsTables (genExecStepRows d t.1 t.2.1 t.2.2)
            (FiniteKernel.apply mu
              (fixedPairQuotient color t.1 t.2.1 t.2.2 hp.1 hp.2.1 hp.2.2)) :=
          ⟨gen_execStepRows_nodup d t.1 t.2.1 t.2.2,
            gen_execStepRows_feasible d t.1 t.2.1 t.2.2 hp.1 hrep.2.1,
            fun x => gen_execStepRows_represents_step d t.1 t.2.1 t.2.2
              hp.1 hp.2.1 hp.2.2 mu hrep.2.2 hrep.1 hrep.2.1 x⟩
        have hfoldE : genExecTableLaw n (t :: ss) d
            = genExecTableLaw n ss (genExecStepRows d t.1 t.2.1 t.2.2) :=
          gen_execTableLaw_cons_of_legal hleg
        have hfoldL : tableLaw (genTableSteps n (t :: ss)) mu
            = tableLaw (genTableSteps n ss)
              (FiniteKernel.apply mu
                (fixedPairQuotient color t.1 t.2.1 t.2.2 hp.1 hp.2.1 hp.2.2)) := by
          rw [gen_tableSteps_cons_of_legal hleg]
          simp [tableLaw, List.foldl_cons]
        rw [hfoldE, hfoldL]
        exact ih _ _ hstep
      · have hfoldE : genExecTableLaw n (t :: ss) d = genExecTableLaw n ss d :=
          gen_execTableLaw_cons_of_illegal hleg
        have hfoldL : tableLaw (genTableSteps n (t :: ss)) mu
            = tableLaw (genTableSteps n ss) mu := by
          rw [gen_tableSteps_cons_of_illegal hleg]
        rw [hfoldE, hfoldL]
        exact ih d mu hrep

end GenBridge

/-! ## The per-candidate certified budget (computable)

The repair's core: the certified budget of a candidate is computed **from the
candidate's actual ordered exchange sequence** by the LIST evaluator, never
supplied externally. -/

section Budget

variable {cfg : GenConfig}

/-- The number of cards of color `j` in the configuration. -/
def genColorCount (cfg : GenConfig) (j : Fin cfg.c) : Nat :=
  (Finset.univ.filter (fun x => cfg.color x = j)).card

theorem genColorCount_eq_colorPartition (cfg : GenConfig) (j : Fin cfg.c) :
    genColorCount cfg j = (colorPartition cfg.color j).card := by
  simp [genColorCount, colorPartition]

/-- Transport a pile index into the color index type along a frame equality
`cfg.c = cfg.p`.  After the equality is substituted this is definitionally the
identity on `Fin cfg.p` (structure eta + proof irrelevance). -/
def genFrameIdx {cfg : GenConfig} (hpc : cfg.c = cfg.p) (j : Fin cfg.p) : Fin cfg.c :=
  ⟨j.val, by rw [hpc]; exact j.isLt⟩

/-- **The soundness frame.**  The conditions under which the configuration's
computable histogram budget is the budget of the *original-owner* physical
certificate:

* `pc` — the color index type is the pile index type (`cfg.c = cfg.p`), so the
  certificate's `Fin p × Fin p` table products and the configuration's
  `Fin cfg.p × Fin cfg.c` products coincide;
* `sizes` — the configuration's color counts are the pile sizes, matching the
  original-owner coloring's class sizes `(colorPartition SC j).card = nCap j`;
* `diag` — the declared start table `t0` is the diagonal table, the observation
  of the original-owner allocation for every start deck.

`genFeasible` **enforces the frame as a conjunct** (operator review
2026-12-11 §1): arbitrary colorings and start tables do not bound the
full-deck TV of a deterministic start, so the public predicate only accepts
frame-consistent configurations.  The frame is *extracted* from feasibility by
`genFrame_of_genFrameBool` — never an external hypothesis. -/
structure GenFrame (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat) : Prop where
  pc : cfg.c = cfg.p
  sizes : ∀ j : Fin cfg.p, genColorCount cfg (genFrameIdx pc j) = cfg.n j
  diag : ∀ i j : Fin cfg.p,
    t0 i (genFrameIdx pc j) = if i = j then cfg.n i else 0

/-- The color-count half of the frame as a decidable Bool check: one finite
universally quantified equation over `Fin cfg.p`; no domain scan. -/
def genFrameSizes (cfg : GenConfig) (h : cfg.c = cfg.p) : Bool :=
  decide (∀ j : Fin cfg.p, genColorCount cfg (genFrameIdx h j) = cfg.n j)

/-- The diagonal half of the frame as a decidable Bool check. -/
def genFrameDiag (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (h : cfg.c = cfg.p) : Bool :=
  decide (∀ i j : Fin cfg.p, t0 i (genFrameIdx h j) = if i = j then cfg.n i else 0)

/-- **The decidable frame check** used as the first conjunct of `genFeasible`
(operator review 2026-12-11 §1): `true` exactly when `cfg.c = cfg.p` and both
frame equations hold.  Two finite universally quantified equations over
`Fin cfg.p` — no domain enumeration. -/
def genFrameBool (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat) : Bool :=
  if h : cfg.c = cfg.p then genFrameSizes cfg h && genFrameDiag cfg t0 h else false

theorem genFrameSizes_eq_true (cfg : GenConfig) (h : cfg.c = cfg.p) :
    (genFrameSizes cfg h = true) ↔
      (∀ j : Fin cfg.p, genColorCount cfg (genFrameIdx h j) = cfg.n j) :=
  decide_eq_true_iff

theorem genFrameDiag_eq_true (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (h : cfg.c = cfg.p) :
    (genFrameDiag cfg t0 h = true) ↔
      (∀ i j : Fin cfg.p, t0 i (genFrameIdx h j) = if i = j then cfg.n i else 0) :=
  decide_eq_true_iff

/-- **Feasibility implies the frame**: the first conjunct of `genFeasible` is
the decidable frame check, so the operational soundness theorems extract
`GenFrame cfg t0` from any feasible candidate — no external frame hypothesis. -/
theorem genFrame_of_genFrameBool (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (h : genFrameBool cfg t0 = true) : GenFrame cfg t0 := by
  by_cases hpc : cfg.c = cfg.p
  · have hfb : genFrameBool cfg t0 = (genFrameSizes cfg hpc && genFrameDiag cfg t0 hpc) := by
      simp only [genFrameBool, dite_eq_left hpc]
    rw [hfb] at h
    rw [Bool.and_eq_true] at h
    exact ⟨hpc, (genFrameSizes_eq_true cfg hpc).mp h.1,
      (genFrameDiag_eq_true cfg t0 hpc).mp h.2⟩
  · have hfb : genFrameBool cfg t0 = false := by
      simp only [genFrameBool, dite_eq_right hpc]
    rw [hfb] at h
    exact absurd h (by decide)

/-- The converse: a frame-consistent configuration passes the decidable check. -/
theorem genFrameBool_of_genFrame (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (hf : GenFrame cfg t0) : genFrameBool cfg t0 = true := by
  have hfb : genFrameBool cfg t0 = (genFrameSizes cfg hf.pc && genFrameDiag cfg t0 hf.pc) := by
    simp only [genFrameBool, dite_eq_left hf.pc]
  rw [hfb, Bool.and_eq_true]
  exact ⟨(genFrameSizes_eq_true cfg hf.pc).mpr hf.sizes,
    (genFrameDiag_eq_true cfg t0 hf.pc).mpr hf.diag⟩

/-- The stationary histogram mass of a table under the uniform named-card
allocation, in the computable factorial form of
`feasibleTable_stationary_mass`: `[∏ i, (n i)! · ∏ j, (count j)!] /
[N! · ∏ z, (T z)!]`. -/
def genStatMass (cfg : GenConfig) (T : Fin cfg.p → Fin cfg.c → Nat) : Rat :=
  (∏ i, Nat.factorial (cfg.n i) : Rat) *
      (∏ j, Nat.factorial (genColorCount cfg j) : Rat) /
    ((Nat.factorial cfg.N : Rat) *
      ∏ z : Fin cfg.p × Fin cfg.c, Nat.factorial (T z.1 z.2) : Rat)

/-- `genStatMass` is exactly the stationary-margin formula of
`feasibleTable_stationary_mass` (with the color counts written through
`genColorCount`). -/
theorem genStatMass_eq_stationaryForm (cfg : GenConfig) (T : Fin cfg.p → Fin cfg.c → Nat) :
    genStatMass cfg T =
      (∏ i, Nat.factorial (cfg.n i) : Rat) *
          (∏ j, Nat.factorial ((colorPartition cfg.color j).card) : Rat) /
        ((Nat.factorial cfg.N : Rat) *
          ∏ z : Fin cfg.p × Fin cfg.c, Nat.factorial (T z.1 z.2) : Rat) := by
  simp [genStatMass, genColorCount_eq_colorPartition]

/-- The exact-rational histogram total variation of the executable law after a
sequence, run from the start table `t0` as a point mass: half the L1 distance
between the law's row masses and the stationary masses over the tables the law
lists.  Tables the law does not list contribute their full stationary mass
(the point mass never moves there), which is exactly the missing part
`1 - ∑ listed stationary masses`. -/
def genHistTVExec (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (seq : List (Fin cfg.p × Fin cfg.p × Nat)) : Rat :=
  let d := genExecTableLaw cfg.n seq [(t0, 1)]
  (1 / 2 : Rat) * ((d.map (fun row => |row.2 - genStatMass cfg row.1|)).sum
    + 1 - (d.map (fun row => genStatMass cfg row.1)).sum)

/-- **The certified budget of a candidate**: its pile telescope at its riffle
counts plus the exact histogram TV of its actual ordered exchange sequence run
from the start table.  Candidate-specific by construction — no externally
supplied budget enters anywhere. -/
def genCertifiedBudget (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (c : GenCandidate cfg.p) : Rat :=
  genTelescope cfg.n c.r + genHistTVExec cfg t0 c.seq

/-- The repaired feasibility predicate — five conjuncts, all locally checkable:

1. `genFrameBool cfg t0 = true` — the **soundness frame** (operator review
   2026-12-11 §1): arbitrary colorings and start tables do **not** bound the
   full-deck TV of a deterministic start (the coarse one-color counterexample
   has budget `0` against deck TV `1/2`; the mixed non-diagonal table has
   budget `11/24` against deck TV `≥ 5/6`).  The predicate therefore enforces
   that the configuration's color counts and start table agree with the
   original-owner certificate — the decidable check `genFrameBool` over
   `Fin cfg.p`, no domain scan.
2. `c.seq.length ≤ maxLen` — the exchange-length cutoff.
3. `∀ t ∈ c.seq, genStepLegal cfg.n t = true ∧ t.2.2 ≤ maxK` — **per-step
   legality and exchange-size cutoff** (operator review §2): O(length), not a
   domain scan.  Illegal or over-cutoff steps would otherwise be silently
   dropped by `genTableSteps`/`genExecTableLaw` while the declared cost still
   counted them, and the Python oracle `histogram_protocol.propagate` raises
   on them.
4. `∀ i, c.r i ≤ maxR` — the riffle-count cutoff.
5. `genCertifiedBudget cfg t0 c < eps` — the candidate's own certified budget
   below the threshold.

**No domain-membership scan** (the evaluability constraint of the acceptance
contract): domain membership is supplied by the fold over `genDomain`, not
re-checked here — the operational cutoff domain has ≈4.4e13 candidates, so any
membership re-scan would be non-evaluable.  Feasibility implies `GenFrame cfg
t0` via `genFrame_of_genFrameBool`: the soundness theorems obtain the frame
from the predicate itself, **without an additional externally supplied
assumption**. -/
def genFeasible (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (maxLen maxK maxR : Nat) (eps : Rat) (c : GenCandidate cfg.p) : Prop :=
  genFrameBool cfg t0 = true ∧ c.seq.length ≤ maxLen ∧
    (∀ t ∈ c.seq, genStepLegal cfg.n t = true ∧ t.2.2 ≤ maxK) ∧
    (∀ i, c.r i ≤ maxR) ∧ genCertifiedBudget cfg t0 c < eps

instance genFeasible_decidable (cfg : GenConfig)
    (t0 : Fin cfg.p → Fin cfg.c → Nat) (maxLen maxK maxR : Nat) (eps : Rat)
    (c : GenCandidate cfg.p) :
    Decidable (genFeasible cfg t0 maxLen maxK maxR eps c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

instance genFeasible_decidablePred (cfg : GenConfig)
    (t0 : Fin cfg.p → Fin cfg.c → Nat) (maxLen maxK maxR : Nat) (eps : Rat) :
    DecidablePred (genFeasible cfg t0 maxLen maxK maxR eps) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The components of a feasible candidate, packaged. -/
theorem genFeasible_bounds {t0 : Fin cfg.p → Fin cfg.c → Nat}
    {maxLen maxK maxR : Nat} {eps : Rat} {c : GenCandidate cfg.p}
    (hc : genFeasible cfg t0 maxLen maxK maxR eps c) :
    genFrameBool cfg t0 = true ∧ c.seq.length ≤ maxLen ∧
      (∀ t ∈ c.seq, genStepLegal cfg.n t = true ∧ t.2.2 ≤ maxK) ∧
      (∀ i, c.r i ≤ maxR) ∧ genCertifiedBudget cfg t0 c < eps := hc

/-- **Feasibility implies the frame**: `genFrameBool` is the first conjunct of
`genFeasible`, so the operational soundness theorems extract `GenFrame cfg t0`
from the predicate itself — no external hypothesis (operator review
2026-12-11 §1). -/
theorem genFeasible_frame {t0 : Fin cfg.p → Fin cfg.c → Nat}
    {maxLen maxK maxR : Nat} {eps : Rat} {c : GenCandidate cfg.p}
    (hc : genFeasible cfg t0 maxLen maxK maxR eps c) : GenFrame cfg t0 :=
  genFrame_of_genFrameBool cfg t0 hc.1

end Budget

/-! ## The six-card instance and the regression pins

The operator's counterexample and the witness are instances of the generalized
interface at `p = 3`, `N = 6`, `n = (2,2,2)`.  The color map is the
original-owner coloring; for **executable evaluation** we use the computable
representative `wcolorComp x = x / 2` (the block layout `{0,1},{2,3},{4,5}` of
`wn = (2,2,2)`), which equals the witness's original-owner color `wcolor`
(proved in the soundness section).  The certified budget depends on the color
map only through the color counts (the exchange dynamics are color-blind and the
stationary margin is the factorial formula), so `wcolorComp` — with counts
`(2,2,2)` — yields exactly the oracle's budgets. -/

section SixCard

/-! The six-card data is re-stated **locally** (definitionally equal to the
`WitnessSixCard` originals) so that the regression pins below are closed
`native_decide` checks: a `native_decide` declaration is compiled for the
comptime phase, and a constant imported from a module compiled runtime-only
(`WitnessSixCard`) is not comptime-accessible (Lean `Compiler.LCNF.Visibility`
`checkMeta`).  The local copies are `rfl`-equal to the originals, so the pins
and the physical soundness certificate refer to the same tables and pile sizes. -/

/-- Local copy of the six-card pile sizes `wn = (2,2,2)`. -/
def genWN : Fin 3 → Nat := fun _ => 2

/-- Local copy of the witness start histogram table `wT0` (the diagonal table:
each pile holds its own two cards). -/
def genWT0 : Fin 3 → Fin 3 → Nat := fun i j => if i = j then 2 else 0

theorem genWN_eq_wn : genWN = wn := rfl

theorem genWT0_eq_wT0 : genWT0 = wT0 := rfl

/-- The local size-sum proof `(∑ i, genWN i) = 6`. -/
theorem genWhsum : (∑ i : Fin 3, genWN i) = 6 := by decide

/-- The computable original-owner coloring of the six-card block layout: card
`x` belongs to block `x / 2` (blocks `{0,1}, {2,3}, {4,5}` of `wn = (2,2,2)`). -/
def wcolorComp : Fin 6 → Fin 3 := fun x => ⟨x.val / 2, by
  have hx : x.val < 6 := x.isLt
  omega⟩

/-- The six-card optimizer configuration: `N = 6`, three piles of two, three
original-owner colors.

Marked `@[reducible]` so that the projections `sixCardGenConfig.p` and
`sixCardGenConfig.c` reduce to `3` at **instance transparency**.  This is
required for the `Decidable (genFeasible sixCardGenConfig ...)` instances to
resolve: instance resolution marks instance-argument metavariables so that any
assignment made while unifying with the goal must preserve its type at instance
transparency (Lean `Meta.SynthInstance.tryResolve`, cf. Lean issue #9077), and
instance transparency does *not* delta-unfold a regular def.  Without this, the
dependent binder types `Fin cfg.p → Fin cfg.c → Nat` and `GenCandidate cfg.p`
cannot be unified against the concrete `genWT0 : Fin 3 → Fin 3 → Nat` and the
six-card candidates.  The attribute is semantically inert here: the config is a
closed structure literal whose value is exactly what unification needs to see. -/
@[reducible]
def sixCardGenConfig : GenConfig :=
  { N := 6, p := 3, n := genWN, c := 3, color := wcolorComp, hsum := genWhsum }

/-- The witness exchange schedule as raw triples: `[(0,1,1),(0,2,1),(1,2,1)]`
repeated four times (the Python oracle's `WITNESS_SEQ`). -/
def witnessTriple : List (Fin 3 × Fin 3 × Nat) := [(0, 1, 1), (0, 2, 1), (1, 2, 1)]

def witnessSeq : List (Fin 3 × Fin 3 × Nat) :=
  witnessTriple ++ witnessTriple ++ witnessTriple ++ witnessTriple

/-- The witness terminal riffle counts: fourteen per pile. -/
def witnessR : Fin 3 → Nat := fun _ => 14

/-- The witness candidate: the 12-exchange schedule with fourteen riffles per
pile (declared cost `12 + 42 = 54`). -/
def witnessGenCandidate : GenCandidate 3 := { seq := witnessSeq, r := witnessR }

/-- The operator's counterexample riffle counts `(13, 13, 14)`. -/
def zeRiffles : Fin 3 → Nat := fun i => if i = 0 then 13 else if i = 1 then 13 else 14

/-- The zero-exchange candidate: empty exchange sequence, riffles `(13,13,14)`
(the operator's rejected counterexample, declared cost `40`). -/
def zeroExchangeCandidate : GenCandidate 3 := { seq := [], r := zeRiffles }

/-- The one-exchange candidate: a single `(0,1,1)` exchange, riffles `(13,13,14)`
(the P5 contrast: same riffles as the zero-exchange candidate, different
sequence, hence a different certified budget). -/
def oneExchangeCandidate : GenCandidate 3 := { seq := [(0, 1, 1)], r := zeRiffles }

/-- **Frame positive control.**  The six-card configuration with the diagonal
start table satisfies the soundness frame: the decidable frame check accepts
it (color counts `(2,2,2)` are the pile sizes; the start table is the
diagonal).  Together with the zero-exchange rejection below, this pins the
frame mechanism in both directions on the instance the operational
soundness theorems are consumed at. -/
theorem gen_sixCard_frame : genFrameBool sixCardGenConfig wT0 = true := by
  rw [← genWT0_eq_wT0]
  native_decide

/-- **P1 / C3 — the zero-exchange regression.**  The operator's counterexample
is rejected: the empty exchange sequence with riffles `(13,13,14)` has certified
budget `telescope(13,13,14) + actualHistTV(empty) = 5/16384 + 89/90 =
11669008/11796480 ≥ 1/1000`, so it is **not** feasible. -/
theorem gen_zeroExchange_not_feasible :
    ¬ genFeasible sixCardGenConfig wT0 0 1 14 (1 / 1000) zeroExchangeCandidate := by
  rw [← genWT0_eq_wT0]
  native_decide

/-- **P4 — the witness remains feasible** at the operational cutoff: bounds
`(12, 14)` hold and the certified budget `10351/11796480 < 1/1000`. -/
theorem gen_witness_feasible :
    genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000) witnessGenCandidate := by
  rw [← genWT0_eq_wT0]
  native_decide

/-- **P4 / C6 — the witness certified budget pin**: exactly
`telescope(14,14,14) + actualHistTV(witnessSeq) = 3/16384 + 8191/11796480 =
10351/11796480`, the oracle-confirmed value. -/
theorem gen_witness_budget_pin :
    genCertifiedBudget sixCardGenConfig wT0 witnessGenCandidate = 10351 / 11796480 := by
  rw [← genWT0_eq_wT0]
  native_decide

end SixCard

/-! ## Physical soundness of the certified budget (Piece 4)

The certified budget `genCertifiedBudget cfg t0 c = genTelescope cfg.n c.r +
genHistTVExec cfg t0 c.seq` is **candidate-specific**: the histogram term is
the exact total variation of the LIST evaluator run from the start table `t0`
along the candidate's *actual ordered exchange sequence* `c.seq`.  This
section proves that the budget is an upper bound of the **actual deck-level
total variation** of the candidate's literal physical kernel
(`genPhysicalKernel cfg c`: the candidate's exchange list followed by its
terminal riffles), via the arbitrary-pile deck certificate
`arbitraryPile_deck_certificate`.

The bridge has three moving parts, all reuse of established mathematics:

1. **Start point.**  The certificate's histogram run starts at the observation
   of the original-owner allocation `A0 = obsAlloc (blockCap …) d0`, colored by
   its own owner `SC = A0.val`.  Because `ownerCell SC A0 x = (A0.val x,
   A0.val x)` is the diagonal, `histObserve SC A0` is the table observation of
   the diagonal table — for **every** start deck `d0` (the value is
   `d0`-independent).  The frame's `diag` conjunct — supplied by `genFeasible`
   itself, not an external hypothesis — identifies the candidate's declared
   start table `t0` with this diagonal.

2. **Run correspondence.**  The candidate's exchange list, built at the block
   capacities `nCap = genBlockCap cfg.N cfg.p cfg.n`, maps to the typed table
   steps `genTableSteps nCap c.seq`; the composed quotient kernels are exactly
   the schedule's `tableLaw` (`w_compList_tableLaw`), and the LIST evaluator
   `genExecTableLaw nCap c.seq` represents that `tableLaw` from the point mass
   (`gen_execTableLaw_represents` + `representsTables_pointMass`).

3. **Stationary match + conversion.**  The certificate's stationary margin is
   the factorial formula `feasibleTable_stationary_mass`; the frame conjuncts
   `pc` (color index type = pile index type) and `sizes` (color counts = pile
   sizes) identify it with `genStatMass cfg`.  The carrier-form total variation
   then equals the LIST form `genHistTVExec` by an induction on the sparse law
   (`gen_listSum_carrier_eq`).

**Why the frame is necessary (not a weakening).**  The certificate's histogram
TV is computed in the *original-owner* coloring, whose color-class sizes are
automatically the pile sizes `nCap`, and starts at the diagonal.  A generic
`GenConfig` with an arbitrary coloring and an arbitrary start table need not
match — the operator's two counterexamples (review 2026-12-11 §1) are exactly
such pairs: a coarse one-color configuration has budget `0` against deck TV
`1/2`, and a mixed non-diagonal start table has budget `11/24` against deck TV
`≥ 5/6`.  The frame `{pc, sizes, diag}` is exactly the condition that the
configuration's color counts and start table agree with the original-owner
certificate, so **`genFeasible` enforces it as its first conjunct** (the
decidable check `genFrameBool`, no domain scan) and the soundness theorems
extract it from feasibility via `genFrame_of_genFrameBool` — never an external
assumption.  It holds computationally for the six-card instance. -/

section ListSumConversion

variable {N p c : Nat} {n : Fin p → Nat} {color : Fin N → Fin c}

local notation "ConvObs" => @GenericQuotient.ReachObs (Allocation N p n)
  (Fin p × Fin c → Int) (signedHist color)

/-- **Carrier↔LIST conversion (the sparse-law induction).**  For a sparse law
`d` whose rows are distinct feasible tables, the carrier-form L1 sum of the
`tableProb` readout minus a nonnegative normalized table formula `statF` equals
the LIST form `∑|row mass − statF row| + 1 − ∑ statF row`.  The `+1 − ∑ statF`
is exactly the stationary mass of the tables the law does **not** list (the
point mass never moves there, so their readout is `0` and they contribute their
full formula value).  Induction on the sparse law: the head row contributes
`|S.2 − statF S|` and removes its own preimage's formula value `statF S` from
the tail sum (the tail's readout mass at that preimage is `0` by distinctness). -/
theorem gen_listSum_carrier_eq (statF : (Fin p → Fin c → Nat) → Rat)
    (d : List ((Fin p → Fin c → Nat) × Rat))
    [FI : Fintype ConvObs] [DEQ : DecidableEq ConvObs]
    (hnodup : (d.map Prod.fst).Nodup)
    (hfeas : ∀ row ∈ d, tableFeasible color n row.1)
    (hnn : ∀ T, 0 ≤ statF T)
    (hnorm : ∑ x : ConvObs, statF (tableOf x) = 1) :
    ∑ x : ConvObs, |tableProb d x - statF (tableOf x)| =
      (d.map (fun row => |row.2 - statF row.1|)).sum
        + 1 - (d.map (fun row => statF row.1)).sum := by
  revert hnodup hfeas
  induction d with
  | nil =>
      intro _ _
      have hsum : ∑ x : ConvObs, |tableProb [] x - statF (tableOf x)|
          = ∑ x : ConvObs, statF (tableOf x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [tableProb_nil, zero_sub, abs_neg, abs_of_nonneg (hnn _)]
      rw [hsum, hnorm]
      simp
  | cons S rec ih =>
      intro hnodup hfeas
      have hSfeas : tableFeasible color n S.1 := hfeas S List.mem_cons_self
      have hrecnodup : (rec.map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
      have hSnotin : S.1 ∉ rec.map Prod.fst := (List.nodup_cons.mp hnodup).1
      have hrecfeas : ∀ row ∈ rec, tableFeasible color n row.1 :=
        fun row hrow => hfeas row (List.mem_cons_of_mem S hrow)
      -- the unique preimage of the head table
      set xstar := tableObs hSfeas with hxstar_def
      have htxstar : tableOf xstar = S.1 := tableOf_tableObs hSfeas
      have htpHead : tableProb (S :: rec) xstar = S.2 := by
        rw [tableProb_cons, ite_eq_left htxstar.symm]
      have htpRec : tableProb rec xstar = 0 := by
        apply tableProb_eq_zero rec xstar
        intro row hrow hcon
        exact hSnotin (List.mem_map.mpr ⟨row, hrow, hcon.trans htxstar⟩)
      -- split the carrier sum at the preimage
      have hsplit : ∑ x : ConvObs, |tableProb (S :: rec) x - statF (tableOf x)|
          = |tableProb (S :: rec) xstar - statF (tableOf xstar)|
            + ∑ x ∈ (Finset.univ : Finset ConvObs).erase xstar,
              |tableProb (S :: rec) x - statF (tableOf x)| := by
        have hmem : xstar ∉ (Finset.univ : Finset ConvObs).erase xstar :=
          fun h => (Finset.mem_erase.mp h).1 rfl
        have h1 := Finset.sum_insert
          (f := fun x => |tableProb (S :: rec) x - statF (tableOf x)|)
          (s := (Finset.univ : Finset ConvObs).erase xstar) (a := xstar) hmem
        rw [Finset.insert_erase (Finset.mem_univ xstar)] at h1
        exact h1
      rw [hsplit, htpHead, htxstar]
      -- off the preimage the head row does not match, so the readout is the tail's
      have htail : ∑ x ∈ (Finset.univ : Finset ConvObs).erase xstar,
          |tableProb (S :: rec) x - statF (tableOf x)|
          = ∑ x ∈ (Finset.univ : Finset ConvObs).erase xstar,
            |tableProb rec x - statF (tableOf x)| := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxne : x ≠ xstar := (Finset.mem_erase.mp hx).1
        have htxne : tableOf x ≠ S.1 := by
          intro hcon
          apply hxne
          apply tableOf_injective
          rw [htxstar]
          exact hcon
        rw [tableProb_cons, ite_eq_right (Ne.symm htxne)]
      rw [htail]
      -- the tail erase-sum is the full tail sum minus the preimage term
      have hfull : ∑ x : ConvObs, |tableProb rec x - statF (tableOf x)|
          = |tableProb rec xstar - statF (tableOf xstar)|
            + ∑ x ∈ (Finset.univ : Finset ConvObs).erase xstar,
              |tableProb rec x - statF (tableOf x)| := by
        have hmem : xstar ∉ (Finset.univ : Finset ConvObs).erase xstar :=
          fun h => (Finset.mem_erase.mp h).1 rfl
        have h1 := Finset.sum_insert
          (f := fun x => |tableProb rec x - statF (tableOf x)|)
          (s := (Finset.univ : Finset ConvObs).erase xstar) (a := xstar) hmem
        rw [Finset.insert_erase (Finset.mem_univ xstar)] at h1
        exact h1
      have hgxstar : |tableProb rec xstar - statF (tableOf xstar)| = statF S.1 := by
        rw [htpRec, htxstar, zero_sub, abs_neg, abs_of_nonneg (hnn _)]
      have hE : ∑ x ∈ (Finset.univ : Finset ConvObs).erase xstar,
          |tableProb rec x - statF (tableOf x)|
          = (∑ x : ConvObs, |tableProb rec x - statF (tableOf x)|) - statF S.1 := by
        rw [hgxstar] at hfull
        linarith
      rw [hE, ih hrecnodup hrecfeas]
      simp only [List.map_cons, List.sum_cons]
      ring

end ListSumConversion

section PhysicalSoundness

variable {cfg : GenConfig}

/-- The block capacities as a capacity function: `genBlockCap N p n i` is
definitionally `(blockCap N p n i).card`, so it is *definitionally* the
capacity parameter of the certificate's `PairExchange`/`deckStep` types, and
pointwise equal to `n` by `blockCap_card`. -/
def genBlockCap (N p : Nat) (n : Fin p → Nat) : Fin p → Nat :=
  fun i => (blockCap N p n i).card

theorem genBlockCap_card (N p : Nat) (n : Fin p → Nat) (hsum : (∑ i, n i) = N)
    (i : Fin p) :
    genBlockCap N p n i = n i :=
  blockCap_card N p n hsum i

/-- The candidate's exchange list as typed `PairExchange`s at the block
capacities `genBlockCap N p n` — the exact capacity parameter of the
certificate's `deckStep`/`exchangeCosted`, so **no proof transport is needed**.
Illegal raw steps are dropped, matching `genExecTableLaw` and `genTableSteps`. -/
def genPairExchanges (N p : Nat) (n : Fin p → Nat)
    (seq : List (Fin p × Fin p × Nat)) : List (PairExchange p (genBlockCap N p n)) :=
  (genTableSteps (genBlockCap N p n) seq).map
    (fun s => ⟨s.i, s.j, s.k, s.hij, s.hki, s.hkj⟩)

/-- **The candidate's literal physical kernel**: the candidate's ordered
exchange list (unit cost) followed by its terminal riffles (unit weight).  This
is *definitionally* the kernel of `arbitraryPile_deck_certificate` instantiated
at the candidate, so the soundness theorems are about exactly the executable
the optimizer selects. -/
noncomputable def genPhysicalKernel (cfg : GenConfig) (c : GenCandidate cfg.p) :
    FiniteKernel (Deck cfg.N) (Deck cfg.N) :=
  ProtocolCertificate.kernelOfCosted
    ((genPairExchanges cfg.N cfg.p cfg.n c.seq).map
      (fun s => PairExchange.exchangeCosted cfg.hsum s 1 zero_le_one) ++
     physicalRiffleList cfg.N cfg.p cfg.n cfg.hsum c.r (fun _ => 1)
       (fun _ => zero_le_one))

/-- The stationary mass formula is nonnegative (a ratio of products of
factorials). -/
theorem genStatMass_nonneg (cfg : GenConfig) (T : Fin cfg.p → Fin cfg.c → Nat) :
    0 ≤ genStatMass cfg T := by
  unfold genStatMass
  positivity

/-- Legality of a raw step is capacity-independent along pointwise-equal
capacities. -/
theorem genStepLegal_congr {p : Nat} {n n' : Fin p → Nat} (hn : ∀ i, n' i = n i)
    (t : Fin p × Fin p × Nat) :
    genStepLegal n' t = genStepLegal n t := by
  have h1 : n' t.1 = n t.1 := hn _
  have h2 : n' t.2.1 = n t.2.1 := hn _
  simp only [genStepLegal, h1, h2]

/-- The LIST evaluator is capacity-independent along pointwise-equal
capacities (the exchange-row update `genExecStepRows` does not read the
capacities; only the legality filter does, and that is capacity-invariant). -/
theorem gen_execTableLaw_congr_cap {p c : Nat} {n n' : Fin p → Nat}
    (hn : ∀ i, n' i = n i) (seq : List (Fin p × Fin p × Nat))
    (d : List ((Fin p → Fin c → Nat) × Rat)) :
    genExecTableLaw n' seq d = genExecTableLaw n seq d := by
  induction seq generalizing d with
  | nil => rfl
  | cons t ss ih =>
    have hleg : genStepLegal n' t = genStepLegal n t := genStepLegal_congr hn t
    simp only [genExecTableLaw, List.foldl_cons, hleg]
    exact ih _

/-- The diagonal start table at the block capacities: pile `i` holds exactly its
own `genBlockCap N p n i` cards and nothing else. -/
def genDiagTable (N p : Nat) (n : Fin p → Nat) : Fin p → Fin p → Nat :=
  fun i j => if i = j then genBlockCap N p n i else 0

/-- The diagonal table is feasible at the original-owner coloring of any start
deck: the rows are the block capacities, and the color-class sizes of the
original-owner coloring are the block capacities too (the pile `j` of
`obsAlloc d0` is the image `(blockCap N p n j).image d0` of a bijection). -/
theorem genDiagTable_feas (N p : Nat) (n : Fin p → Nat) (hsum : (∑ i, n i) = N)
    (d0 : Deck N) :
    tableFeasible (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val
      (genBlockCap N p n) (genDiagTable N p n) := by
  refine ⟨?_, ?_⟩
  · intro i
    show ∑ j : Fin p, (if i = j then genBlockCap N p n i else 0) = genBlockCap N p n i
    exact (Finset.sum_eq_single i (fun b _ hb => ite_eq_right (Ne.symm hb))
      (fun h => absurd (Finset.mem_univ i) h)).trans (ite_eq_left rfl)
  · intro j
    show ∑ i : Fin p, (if i = j then genBlockCap N p n i else 0)
        = (colorPartition (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val j).card
    have hL : ∑ i : Fin p, (if i = j then genBlockCap N p n i else 0)
        = genBlockCap N p n j :=
      (Finset.sum_eq_single j (fun b _ hb => ite_eq_right hb)
        (fun h => absurd (Finset.mem_univ j) h)).trans (ite_eq_left rfl)
    rw [hL]
    show genBlockCap N p n j
        = (pileCard (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0) j).card
    rw [obsAlloc_pileCard, Finset.card_image_of_injective _ (Equiv.injective d0)]
    rfl

/-- **Generalized start point** (`wh0` of the six-card witness, at arbitrary
block capacities and an arbitrary start deck): the original-owner observation of
`obsAlloc d0` is the diagonal table.  Every card sits in its owner's pile under
the original-owner coloring, so the cell `(a, a)` carries exactly the
`genBlockCap N p n a` cards of pile `a` and the off-diagonal cells are empty. -/
theorem gen_histObserve_obsAlloc (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ i, n i) = N) (d0 : Deck N) :
    histObserve N p p (genBlockCap N p n)
      (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val
      (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0)
    = tableObs (genDiagTable_feas N p n hsum d0) := by
  set A0 := obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0 with hA0def
  set SC := A0.val with hSCdef
  refine Subtype.ext ?_
  rw [tableObs_val]
  funext z
  show signedHist SC A0 z = ((genDiagTable N p n z.1 z.2 : Nat) : Int)
  rcases z with ⟨a, b⟩
  show signedHist SC A0 (a, b) = ((genDiagTable N p n a b : Nat) : Int)
  by_cases hab : a = b
  · -- diagonal cell `(a, a)`: exactly the cards of pile `a`
    rw [← hab]
    have hcell : ∀ x : Fin N, ownerCell SC A0 x = (a, a) ↔ A0.val x = a := by
      intro x
      have hco : ownerCell SC A0 x = (A0.val x, A0.val x) := rfl
      rw [hco, Prod.mk.injEq]
      exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
    have hfilter : (Finset.univ.filter (fun x : Fin N => ownerCell SC A0 x = (a, a)))
        = Finset.univ.filter (fun x : Fin N => A0.val x = a) :=
      Finset.filter_congr (fun x _ => hcell x)
    have hcard : (Finset.univ.filter (fun x : Fin N =>
        ownerCell SC A0 x = (a, a))).card = genBlockCap N p n a := by
      rw [hfilter]
      show (pileCard A0 a).card = genBlockCap N p n a
      exact pileCard_card A0 a
    have h1 : signedHist SC A0 (a, a) = (genBlockCap N p n a : Int) := by
      show ((Finset.univ.filter (fun x : Fin N =>
          ownerCell SC A0 x = (a, a))).card : Int) = (genBlockCap N p n a : Int)
      rw [hcard]
    rw [h1]
    show (genBlockCap N p n a : Int) = ((genDiagTable N p n a a : Nat) : Int)
    have hT : genDiagTable N p n a a = genBlockCap N p n a := by simp [genDiagTable]
    rw [hT]
  · -- off-diagonal cell `(a, b)`, `a ≠ b`: no card maps there
    have hempty : (Finset.univ.filter
        (fun x : Fin N => ownerCell SC A0 x = (a, b))) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      intro x _ h
      have h1 : A0.val x = a := congrArg Prod.fst h
      have h2 : A0.val x = b := congrArg Prod.snd h
      exact hab (h1.symm.trans h2)
    have hcard0 : signedHist SC A0 (a, b) = (0 : Int) := by
      show ((Finset.univ.filter
          (fun x : Fin N => ownerCell SC A0 x = (a, b))).card : Int) = 0
      rw [hempty]
      simp
    rw [hcard0]
    show (0 : Int) = ((genDiagTable N p n a b : Nat) : Int)
    have hT : genDiagTable N p n a b = 0 := by simp [genDiagTable, hab]
    rw [hT]
    simp

/-- The color-class sizes of the original-owner coloring of `obsAlloc d0` are
the block capacities: pile `j` of `obsAlloc d0` is the image `(blockCap N p n j).image d0`
of a bijection, so its color class has exactly `genBlockCap N p n j` cards. -/
theorem gen_colorPartition_obsAlloc_card (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ i, n i) = N) (d0 : Deck N) (j : Fin p) :
    (colorPartition (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val j).card
      = genBlockCap N p n j := by
  have hcol := (genDiagTable_feas N p n hsum d0).2 j
  have hdiag : (∑ i : Fin p, genDiagTable N p n i j) = genBlockCap N p n j := by
    show ∑ i : Fin p, (if i = j then genBlockCap N p n i else 0) = genBlockCap N p n j
    exact (Finset.sum_eq_single j (fun b _ hb => ite_eq_right hb)
      (fun h => absurd (Finset.mem_univ j) h)).trans (ite_eq_left rfl)
  exact hcol.symm.trans hdiag

/-- **The certificate↔budget bridge** (operator review 2026-12-11 §1).  At the
block capacities of a size-sum configuration, the original-owner histogram TV of
the physical certificate run from `obsAlloc d0` along a schedule equals the
configuration's executable budget histogram term `genHistTVExec`, whenever the
configuration's color counts are the pile sizes (the frame's `sizes` half,
through `hsz`) and its start table is the diagonal (the frame's `diag` half,
through `hdiag`).  The statement is written with the certificate's inline terms
so that the rewrite chain in the soundness theorems matches syntactically. -/
theorem gen_histTV_cert_eq (N p : Nat) (n : Fin p → Nat) (hsum : (∑ i, n i) = N)
    (color : Fin N → Fin p) (t0 : Fin p → Fin p → Nat)
    (d0 : Deck N)
    (seq : List (Fin p × Fin p × Nat))
    [FI : Fintype (@GenericQuotient.ReachObs
      (Allocation N p (fun i => (blockCap N p n i).card))
      (Fin p × Fin p → Int)
      (signedHist (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val))]
    [DEQ : DecidableEq (@GenericQuotient.ReachObs
      (Allocation N p (fun i => (blockCap N p n i).card))
      (Fin p × Fin p → Int)
      (signedHist (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val))]
    (hsz : ∀ j : Fin p,
      genColorCount { N := N, p := p, n := n, c := p, color := color, hsum := hsum } j = n j)
    (hdiag : ∀ i j : Fin p, t0 i j = if i = j then n i else 0) :
    Dist.tv
      (FiniteKernel.apply
        (Dist.pointMass (histObserve N p p (fun i => (blockCap N p n i).card)
          (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val
          (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0)))
        (compList ((genPairExchanges N p n seq).map
          fun s => PairExchange.quotient
            (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val s)))
      (histStationary N p p (fun i => (blockCap N p n i).card)
        (blockCapSum N p n hsum)
        (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val)
    = genHistTVExec { N := N, p := p, n := n, c := p, color := color, hsum := hsum } t0 seq := by
  classical
  -- Fold the certificate's inline terms into named fvars using `let` (NOT
  -- `set`): `set` reverts and re-introduces any hypothesis whose type mentions
  -- the folded term, which renames the `Dist.tv` instance argument in the goal
  -- to an inaccessible fvar that no later pattern can match.  `let` creates a
  -- zeta-reducible fvar without touching hypotheses.  `rw` re-checks its
  -- pattern at `implicit` transparency, where `Allocation` does not unfold to
  -- its subtype, so any pattern containing a `Subtype.val` projection through
  -- `Allocation` fails to type-check; the goal is therefore restated with
  -- `show` (term-level defeq, which is reliable) in fvar form, and every
  -- subsequent pattern is a plain fvar/constant application.
  let A0 : Allocation N p (genBlockCap N p n) :=
    obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0
  let SC : Fin N → Fin p := A0.val
  let cfgN : GenConfig :=
    { N := N, p := p, n := n, c := p, color := color, hsum := hsum }
  -- Instances at the `genBlockCap` capacity form used by the table-law helpers;
  -- transported from the statement's `FI`/`DEQ` by term-level defeq.  `hFI_G`
  -- is a `letI` (zeta-defeq to `FI`) so the `show` below can restate the goal at
  -- the `genBlockCap` capacity without changing the `Dist.tv` instance argument;
  -- `hDEQ_G`/`hNE_G` must be found by TC.
  set_option linter.style.haveILetI false in
  letI hFI_G : Fintype (@GenericQuotient.ReachObs
      (Allocation N p (genBlockCap N p n))
      (Fin p × Fin p → Int) (signedHist SC)) := FI
  set_option linter.style.haveILetI false in
  haveI hDEQ_G : DecidableEq (@GenericQuotient.ReachObs
      (Allocation N p (genBlockCap N p n))
      (Fin p × Fin p → Int) (signedHist SC)) := DEQ
  set_option linter.style.haveILetI false in
  haveI hNE_G : Nonempty (Allocation N p (genBlockCap N p n)) :=
    nonemptyOfSumCapacities N p (genBlockCap N p n) (blockCapSum N p n hsum)
  -- Restate the goal at the `genBlockCap` capacity so that `genPairExchanges`
  -- (whose `PairExchange` type carries `genBlockCap`) and `histObserve`/
  -- `histStationary` share one capacity; otherwise every `rw` re-check fails,
  -- since `genBlockCap` is semireducible and the mixed F/G goal is not
  -- type-correct at `implicit` transparency.  Defeq by zeta (`SC`, `A0`, `cfgN`)
  -- and delta (`genBlockCap = fun i => (blockCap N p n i).card`).
  show Dist.tv
      (FiniteKernel.apply
        (Dist.pointMass (histObserve N p p (genBlockCap N p n) SC A0))
        (compList ((genPairExchanges N p n seq).map
          fun s => PairExchange.quotient SC s)))
      (histStationary N p p (genBlockCap N p n)
        (blockCapSum N p n hsum) SC)
    = genHistTVExec cfgN t0 seq
  -- Step 1: the quotient run is the table schedule's run, i.e. the table law.
  have h1 : FiniteKernel.apply
      (Dist.pointMass (histObserve N p p (genBlockCap N p n) SC A0))
      (compList ((genPairExchanges N p n seq).map
        fun s => PairExchange.quotient SC s))
    = tableLaw (genTableSteps (genBlockCap N p n) seq)
      (Dist.pointMass (histObserve N p p (genBlockCap N p n) SC A0)) := by
    have hq : (genPairExchanges N p n seq).map (fun s => PairExchange.quotient SC s)
      = (genTableSteps (genBlockCap N p n) seq).map
        (fun s => fixedPairQuotient SC s.i s.j s.k s.hij s.hki s.hkj) := by
      simp only [genPairExchanges, List.map_map]
      congr 1
    rw [hq]
    exact w_compList_tableLaw (genTableSteps (genBlockCap N p n) seq)
      (Dist.pointMass (histObserve N p p (genBlockCap N p n) SC A0))
  rw [h1]
  -- Step 2: the run starts at the diagonal table observation.
  have hstart : histObserve N p p (genBlockCap N p n) SC A0
      = tableObs (genDiagTable_feas N p n hsum d0) :=
    gen_histObserve_obsAlloc N p n hsum d0
  rw [hstart]
  -- Step 3: the LIST law represents the table law from the point mass.
  have hrep : RepresentsTables
      (genExecTableLaw (genBlockCap N p n) seq [(genDiagTable N p n, 1)])
      (@tableLaw N p p (genBlockCap N p n) SC
        (genTableSteps (genBlockCap N p n) seq)
        (Dist.pointMass (tableObs (genDiagTable_feas N p n hsum d0)))) :=
    gen_execTableLaw_represents (FI := hFI_G) (DEQ := hDEQ_G)
      [(genDiagTable N p n, 1)]
      (Dist.pointMass (tableObs (genDiagTable_feas N p n hsum d0)))
      (representsTables_pointMass (DEQ := hDEQ_G) (genDiagTable_feas N p n hsum d0))
  -- Step 4: the stationary margin is `genStatMass` at the observation table.
  have hsz' : ∀ j : Fin p, genColorCount cfgN j = n j := hsz
  have hstatmass : ∀ x : @GenericQuotient.ReachObs
      (Allocation N p (genBlockCap N p n))
      (Fin p × Fin p → Int) (signedHist SC),
      Dist.mass (histStationary N p p (genBlockCap N p n)
        (blockCapSum N p n hsum) SC) x
        = genStatMass cfgN (tableOf x) := by
    intro x
    have hchain : Dist.mass (histStationary N p p (genBlockCap N p n)
        (blockCapSum N p n hsum) SC) x
        = (∏ i : Fin p, Nat.factorial (genBlockCap N p n i) : Rat) *
            (∏ j : Fin p, Nat.factorial ((colorPartition SC j).card) : Rat) /
            ((Nat.factorial N : Rat) *
              ∏ z : Fin p × Fin p, Nat.factorial (tableOf x z.1 z.2) : Rat) := by
      have hstat : histStationary N p p (genBlockCap N p n)
          (blockCapSum N p n hsum) SC
          = (GSR.uniformDist (Allocation N p (genBlockCap N p n))).map
            (histObserve N p p (genBlockCap N p n) SC) := rfl
      rw [hstat, GenericPairObservation.uniformMap_mass_card
        (histObserve N p p (genBlockCap N p n) SC) x]
      have hpred : ∀ A : Allocation N p (genBlockCap N p n),
          histObserve N p p (genBlockCap N p n) SC A = x
            ↔ signedHist SC A = x.val := by
        intro A
        constructor
        · intro h
          exact congrArg Subtype.val h
        · intro h
          exact Subtype.ext h
      rw [Finset.filter_congr (fun A _ => hpred A), ← Fintype.card_subtype]
      have hcast : x.val = signedHist SC
          (feasibleAlloc (genBlockCap N p n) SC (tableOf x)
            (tableFeasible_tableOf x).2 (tableFeasible_tableOf x).1) :=
        (cast_tableOf_eq_val x).symm.trans
          (feasibleAlloc_signedHist (genBlockCap N p n) SC (tableOf x)
            (tableFeasible_tableOf x).2 (tableFeasible_tableOf x).1).symm
      rw [hcast]
      exact feasibleTable_stationary_mass (genBlockCap N p n) SC (tableOf x)
        (tableFeasible_tableOf x).2 (tableFeasible_tableOf x).1
        (blockCapSum N p n hsum)
    rw [hchain, genStatMass_eq_stationaryForm cfgN (tableOf x)]
    have e1 : (∏ i : Fin p, (Nat.factorial (genBlockCap N p n i) : Rat))
        = ∏ i : Fin p, (Nat.factorial (cfgN.n i) : Rat) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [genBlockCap_card N p n hsum i]
    have e2 : (∏ j : Fin p, (Nat.factorial ((colorPartition SC j).card) : Rat))
        = ∏ j : Fin p, (Nat.factorial ((colorPartition cfgN.color j).card) : Rat) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have e2a : (colorPartition SC j).card = genBlockCap N p n j :=
        gen_colorPartition_obsAlloc_card N p n hsum d0 j
      rw [e2a, genBlockCap_card N p n hsum j]
      have e : (colorPartition cfgN.color j).card = n j :=
        (genColorCount_eq_colorPartition cfgN j).symm.trans (hsz' j)
      rw [e]
    rw [e1, e2]
  -- Step 5: pointwise, the readout minus the stationary margin.
  have hpoint : ∀ x : @GenericQuotient.ReachObs
      (Allocation N p (genBlockCap N p n))
      (Fin p × Fin p → Int) (signedHist SC),
      |Dist.mass
          (@tableLaw N p p (genBlockCap N p n) SC
            (genTableSteps (genBlockCap N p n) seq)
            (Dist.pointMass (tableObs (genDiagTable_feas N p n hsum d0)))) x -
        Dist.mass (histStationary N p p (genBlockCap N p n)
          (blockCapSum N p n hsum) SC) x| =
        |tableProb (genExecTableLaw (genBlockCap N p n) seq [(genDiagTable N p n, 1)]) x -
          genStatMass cfgN (tableOf x)| := by
    intro x
    rw [← hrep.2.2 x, hstatmass x]
  -- Step 6: the carrier TV equals the half-sum form.  The LHS carries the
  -- goal's stored `Dist.tv` carrier (the `genBlockCap` capacity) and the goal's
  -- stored instance (`hFI_G`) and `tableLaw` color (`SC`), all explicit, so the
  -- rewrite matches the restated goal.
  have htv : @Dist.tv
      (@GenericQuotient.ReachObs
        (Allocation N p (genBlockCap N p n))
        (Fin p × Fin p → Int) (signedHist SC))
      hFI_G
      (@tableLaw N p p (genBlockCap N p n) SC
        (genTableSteps (genBlockCap N p n) seq)
        (Dist.pointMass (tableObs (genDiagTable_feas N p n hsum d0))))
      (histStationary N p p (genBlockCap N p n)
        (blockCapSum N p n hsum) SC)
      = (1 / 2 : Rat) * ∑ x : @GenericQuotient.ReachObs
          (Allocation N p (genBlockCap N p n))
          (Fin p × Fin p → Int) (signedHist SC),
        |tableProb (genExecTableLaw (genBlockCap N p n) seq [(genDiagTable N p n, 1)]) x -
          genStatMass cfgN (tableOf x)| := by
    simp only [Dist.tv, vectorTV]
    congr 1
    exact Finset.sum_congr rfl (fun x _ => hpoint x)
  -- Step 7: the stationary masses sum to 1.
  have hnorm : ∑ x : @GenericQuotient.ReachObs
      (Allocation N p (genBlockCap N p n))
      (Fin p × Fin p → Int) (signedHist SC),
      genStatMass cfgN (tableOf x) = 1 := by
    have h1 : ∑ x : @GenericQuotient.ReachObs
        (Allocation N p (genBlockCap N p n))
        (Fin p × Fin p → Int) (signedHist SC),
        genStatMass cfgN (tableOf x)
        = ∑ x : @GenericQuotient.ReachObs
          (Allocation N p (genBlockCap N p n))
          (Fin p × Fin p → Int) (signedHist SC),
          Dist.mass (histStationary N p p (genBlockCap N p n)
            (blockCapSum N p n hsum) SC) x :=
      Finset.sum_congr rfl (fun x _ => (hstatmass x).symm)
    rw [h1]
    exact Dist.sum_mass _
  -- Step 8: carrier→LIST conversion.
  have hcarrier : ∑ x : @GenericQuotient.ReachObs
      (Allocation N p (genBlockCap N p n))
      (Fin p × Fin p → Int) (signedHist SC),
      |tableProb (genExecTableLaw (genBlockCap N p n) seq [(genDiagTable N p n, 1)]) x -
        genStatMass cfgN (tableOf x)|
      = ((genExecTableLaw (genBlockCap N p n) seq [(genDiagTable N p n, 1)]).map
          (fun row => |row.2 - genStatMass cfgN row.1|)).sum
        + 1 - ((genExecTableLaw (genBlockCap N p n) seq [(genDiagTable N p n, 1)]).map
          (fun row => genStatMass cfgN row.1)).sum :=
    gen_listSum_carrier_eq (FI := hFI_G) (DEQ := hDEQ_G)
      (genStatMass cfgN)
      (genExecTableLaw (genBlockCap N p n) seq [(genDiagTable N p n, 1)])
      hrep.1 hrep.2.1 (fun T => genStatMass_nonneg cfgN T) hnorm
  -- Step 9: identify the start table with the diagonal, then assemble.
  have ht0 : t0 = genDiagTable N p n := by
    funext i j
    rw [hdiag i j]
    simp only [genDiagTable]
    rw [← genBlockCap_card N p n hsum i]
  rw [htv, hcarrier]
  simp only [genHistTVExec, ht0]
  rw [show cfgN.n = n from rfl]
  rw [← gen_execTableLaw_congr_cap (genBlockCap_card N p n hsum)
    seq [(genDiagTable N p n, 1)]]

/-- **Operational soundness** (repair directive 1, operator review 2026-12-11
§1): for **every** candidate that passes the repaired feasibility predicate,
the deck-level total variation of the candidate's *literal* physical kernel
`genPhysicalKernel` — its ordered exchange list followed by its terminal
riffles, from the declared start deck — is at most the candidate's own
certified budget.  The soundness frame is extracted from `genFeasible` itself
(`genFeasible_frame`), the certificate's ReachObs instances are constructed
locally, the deck certificate is instantiated at the candidate's actual
exchanges, and the bridge `gen_histTV_cert_eq` rewrites its histogram term to
the executable budget term `genHistTVExec`.  No externally supplied budget,
frame hypothesis, or axiom enters: the bound is the candidate-specific
`genCertifiedBudget`. -/
theorem gen_feasible_tv_le_budget (cfg : GenConfig)
    (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (d0 : Deck cfg.N) (c : GenCandidate cfg.p) {maxLen maxK maxR : Nat} {eps : Rat}
    (hc : genFeasible cfg t0 maxLen maxK maxR eps c) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d0) (genPhysicalKernel cfg c))
      (GSR.uniformDist (Deck cfg.N)) ≤ genCertifiedBudget cfg t0 c := by
  obtain ⟨N, p, n, cCol, color, hsum⟩ := cfg
  -- The frame's `pc` half identifies the color index type with the pile index
  -- type; substitute (with `cCol` on the right, the side `subst` eliminates) so
  -- the certificate's `Fin p × Fin p` table products and the configuration's
  -- coincide syntactically.
  have hpc : p = cCol := ((genFeasible_frame hc).pc).symm
  subst hpc
  -- The frame's other two halves, transported off `genFrameIdx` by structure
  -- eta (`genFrameIdx _ j` is definitionally `j` once `pc` is substituted).
  have hsz : ∀ j : Fin p,
      genColorCount { N := N, p := p, n := n, c := p, color := color, hsum := hsum } j = n j :=
    fun j => (genFeasible_frame hc).sizes j
  have hdiag : ∀ i j : Fin p, t0 i j = if i = j then n i else 0 :=
    fun i j => (genFeasible_frame hc).diag i j
  classical
  -- The certificate's ReachObs instances at the block capacities, constructed
  -- locally — no external assumptions.
  set_option linter.style.haveILetI false in
  letI hNE : Nonempty (Allocation N p (fun i => (blockCap N p n i).card)) :=
    nonemptyOfSumCapacities N p (fun i => (blockCap N p n i).card) (blockCapSum N p n hsum)
  set_option linter.style.haveILetI false in
  letI hFI : Fintype (@GenericQuotient.ReachObs
      (Allocation N p (fun i => (blockCap N p n i).card))
      (Fin p × Fin p → Int)
      (signedHist (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val)) :=
    Fintype.ofSurjective
      (histObserve N p p (fun i => (blockCap N p n i).card)
        (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val)
      (GenericQuotient.observe_surjective
        (signedHist (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val))
  set_option linter.style.haveILetI false in
  letI hDEQ : DecidableEq (@GenericQuotient.ReachObs
      (Allocation N p (fun i => (blockCap N p n i).card))
      (Fin p × Fin p → Int)
      (signedHist (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val)) :=
    fun a b => Classical.propDecidable (a = b)
  -- The deck certificate instantiated at the candidate's literal exchanges.
  have hcert := arbitraryPile_deck_certificate N p n hsum c.r (fun _ => 1)
    (fun _ => zero_le_one) 1 zero_le_one d0 (genPairExchanges N p n c.seq)
  -- The bridge: the certificate's histogram term is the executable budget term.
  have hbridge := gen_histTV_cert_eq N p n hsum color t0 d0 c.seq hsz hdiag
  -- Term-level composition (no `rw` against the mixed certificate term, whose
  -- goal would not be type-correct at implicit transparency).
  have hfinal : Dist.tv
      (FiniteKernel.apply (Dist.pointMass d0)
        (genPhysicalKernel { N := N, p := p, n := n, c := p, color := color, hsum := hsum } c))
      (GSR.uniformDist (Deck N))
      ≤ pileTelescopeBound p n (fun i => 2 ^ c.r i) +
        genHistTVExec { N := N, p := p, n := n, c := p, color := color, hsum := hsum } t0 c.seq :=
    hcert.trans (add_le_add le_rfl hbridge.le)
  rw [show genCertifiedBudget { N := N, p := p, n := n, c := p, color := color, hsum := hsum } t0 c
      = genTelescope n c.r
        + genHistTVExec { N := N, p := p, n := n, c := p, color := color, hsum := hsum } t0 c.seq
      from rfl]
  rw [genTelescope_eq]
  exact hfinal

/-- **Operational soundness, strict form** (C4): every feasible candidate's
literal physical kernel drives the deck from any start to total variation
strictly below the threshold `eps`. -/
theorem gen_feasible_tv_lt (cfg : GenConfig)
    (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (d0 : Deck cfg.N) (c : GenCandidate cfg.p) {maxLen maxK maxR : Nat} {eps : Rat}
    (hc : genFeasible cfg t0 maxLen maxK maxR eps c) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d0) (genPhysicalKernel cfg c))
      (GSR.uniformDist (Deck cfg.N)) < eps :=
  (gen_feasible_tv_le_budget cfg t0 d0 c hc).trans_lt hc.2.2.2.2

end PhysicalSoundness

/-! ## Selection over the operational cutoff domain (Piece C)

The generic production fold (`MixedOptimizer.gBest`) instantiated at the
six-card operational cutoff `(maxLen, maxK, maxR) = (12, 1, 14)` and threshold
`1/1000`: a selection specification (domain membership, certified feasibility,
declared-cost minimality among feasible domain candidates) and the operational
soundness of the **selected** candidate — the same candidate and the same
operational semantics as the certified budget (operator review 2026-12-11 §3).

The fold's specification (`gFolds_spec`) is stated at `acc = none`, so its
membership half carries the syntactic form `none.toList ++ genDomain ...`.  The
proofs below rewrite that form component-wise into the bare domain **before**
closing goals, never leaving an append-shaped type against the bare-domain
goal: the kernel's defeq check between `[] ++ genDomain sixCardGenConfig 12 1
14` and the bare domain blows up (the domain has ~1.1e14 candidates at these
cutoffs), while the component-wise rewrite keeps every kernel check syntactic.
-/

section Selection

/-- **Selection specification** (the C5 consumer statement): the generic
production fold over the six-card operational cutoff domain returns a candidate
that is in the domain, certified feasible, and has minimal declared cost among
all certified feasible domain candidates. -/
theorem genBest_spec :
    ∀ y, gBest genBetter (genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000))
        (genDomain sixCardGenConfig 12 1 14) = some y →
      y ∈ genDomain sixCardGenConfig 12 1 14 ∧
      genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000) y ∧
      ∀ b, b ∈ genDomain sixCardGenConfig 12 1 14 →
        genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000) b →
        genCost y ≤ genCost b := by
  intro y hy
  have hspec := MixedOptimizer.gFolds_spec genBetter genCost
    (fun _ _ h => genBetter_le h) (fun _ _ h => genBetter_not_le h)
    (genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000)) (genDomain sixCardGenConfig 12 1 14)
    none (fun _ h => by cases h) y hy
  have h1 : y ∈ genDomain sixCardGenConfig 12 1 14 := by
    have h2 := hspec.1
    rw [Option.toList_none, List.nil_append] at h2
    exact h2
  have h3 : ∀ b, b ∈ genDomain sixCardGenConfig 12 1 14 →
      genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000) b →
      genCost y ≤ genCost b := by
    intro b hb hfb
    have h4 := hspec.2.2 b
    have h5 : b ∈ none.toList ++ genDomain sixCardGenConfig 12 1 14 := by
      rw [Option.toList_none, List.nil_append]
      exact hb
    exact h4 h5 hfb
  exact ⟨h1, hspec.2.1, h3⟩

/-- **Selected-candidate operational soundness** (the C5 consumer statement):
the candidate selected by the generic production fold over the six-card
operational cutoff domain has actual deck-level total variation of its literal
physical kernel below `1/1000` from the witness start deck `wA0`.  The witness
candidate certifies domain membership structurally (`genDomain_mem_iff`), the
fold's nonemptiness gives the selected candidate, the fold specification gives
its certified feasibility, and `gen_feasible_tv_lt` converts that into the
operational bound — same candidate, same operational semantics throughout. -/
theorem gen_best_selected_sound :
    ∃ c, gBest genBetter (genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000))
        (genDomain sixCardGenConfig 12 1 14) = some c ∧
      Dist.tv (FiniteKernel.apply (Dist.pointMass wA0)
        (genPhysicalKernel sixCardGenConfig c))
        (GSR.uniformDist (Deck 6)) < 1 / 1000 := by
  have hwb : witnessGenCandidate ∈ genDomain sixCardGenConfig 12 1 14 :=
    genDomain_mem_iff.mpr
      ⟨gen_witness_feasible.2.1, gen_witness_feasible.2.2.1, gen_witness_feasible.2.2.2.1⟩
  obtain ⟨c, hc⟩ :=
    MixedOptimizer.exists_some_of_mem_feasible genBetter
      (genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000))
      (genDomain sixCardGenConfig 12 1 14) witnessGenCandidate hwb gen_witness_feasible
  have hspec := MixedOptimizer.gFolds_spec genBetter genCost
    (fun _ _ h => genBetter_le h) (fun _ _ h => genBetter_not_le h)
    (genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000)) (genDomain sixCardGenConfig 12 1 14)
    none (fun _ h => by cases h) c hc
  exact ⟨c, hc, gen_feasible_tv_lt sixCardGenConfig wT0 wA0 c hspec.2.1⟩

end Selection

/-! ## Cost correspondence and the weighted-cost framework (Piece D)

Operator review 2026-12-11 §2–§3: the binding contract requires that the
declared optimizer cost **is** the physical protocol cost — for the unit weights
(`genCost`) and for arbitrary nonnegative weights (`genWeightedCost`) — at the
literal physical kernel of every step-legal candidate, and that the selection
guarantees (specification, nonemptiness, Pareto) transfer through the weighted
framework of `MixedOptimizer`/`MixedSelection`.

The correspondence is carried by the existing physical certificate
`arbitraryPile_protocol_cost` (`ArbitraryPileLift`): the protocol cost of the
exchange list plus the terminal riffle list is the exchange count times the
per-exchange cost plus the weighted riffle sum.  The exchange list
`genPairExchanges N p n seq` has exactly `seq.length` entries when every step
is legal (`genPairExchanges_length`), so the declared cost matches the
protocol cost term for term.

The `rw` steps below that bridge the two capacities (`genBlockCap N p n` versus
the pointwise `(blockCap N p n i).card` form appearing in the instantiated
certificate) are done at **term level** (`exact hgoal.trans hpc.symm`), not by
rewriting the goal: `rw` re-checks its pattern at `implicit` transparency and
cannot bridge the semireducible `genBlockCap` unfolding, the same elaboration
boundary documented at `gen_histTV_cert_eq`. -/

section CostCorrespondence

/-- Casting a `Nat` list sum to `Rat` commutes with mapping the cast pointwise.
Used to reconcile the `Nat`-valued declared cost with the `Rat`-valued protocol
cost. -/
theorem gen_ratCast_listSum (l : List Nat) :
    ((l.sum : Nat) : Rat) = (List.map (fun n : Nat => (n : Rat)) l).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have h1 : List.map (fun n : Nat => (n : Rat)) (a :: l)
          = (a : Rat) :: List.map (fun n : Nat => (n : Rat)) l := rfl
      rw [h1, List.sum_cons, List.sum_cons, Nat.cast_add, ih]

/-- The typed step list `genTableSteps` preserves length on legal sequences. -/
theorem genTableSteps_length_of_legal {p : Nat} (n : Fin p → Nat)
    (seq : List (Fin p × Fin p × Nat)) (hleg : ∀ t ∈ seq, genStepLegal n t = true) :
    (genTableSteps n seq).length = seq.length := by
  induction seq with
  | nil => rfl
  | cons t s ih =>
      have ht : genStepLegal n t = true := hleg t (List.mem_cons.mpr (Or.inl rfl))
      have hs : ∀ x ∈ s, genStepLegal n x = true :=
        fun x hx => hleg x (List.mem_cons.mpr (Or.inr hx))
      rw [gen_tableSteps_cons_of_legal ht]
      simp only [List.length_cons]
      rw [ih hs]

/-- **Exchange-list length**: the physical exchange list of a step-legal
sequence has exactly one entry per declared step (the legality transport across
capacities uses `genStepLegal_congr` with `genBlockCap_card`). -/
theorem genPairExchanges_length (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ i, n i) = N)
    (seq : List (Fin p × Fin p × Nat)) (hleg : ∀ t ∈ seq, genStepLegal n t = true) :
    (genPairExchanges N p n seq).length = seq.length := by
  have hleg' : ∀ t ∈ seq, genStepLegal (genBlockCap N p n) t = true := by
    intro t ht
    rw [genStepLegal_congr (genBlockCap_card N p n hsum) t]
    exact hleg t ht
  simp only [genPairExchanges, List.length_map,
    genTableSteps_length_of_legal (genBlockCap N p n) seq hleg']

/-- **Unit-cost correspondence**: for every step-legal candidate, the declared
cost `genCost c` (exchange count plus total riffle count) is exactly the
`CostedKernel.protocolCost` of the candidate's literal physical protocol — its
ordered pair exchanges at unit cost followed by its terminal riffles at unit
weights. -/
theorem gen_physical_cost (N p : Nat) (n : Fin p → Nat) (hsum : (∑ i, n i) = N)
    (c : GenCandidate p) (hleg : ∀ t ∈ c.seq, genStepLegal n t = true) :
    (genCost c : Rat) =
      CostedKernel.protocolCost
        ((genPairExchanges N p n c.seq).map
          (fun s => PairExchange.exchangeCosted hsum s 1 zero_le_one) ++
         physicalRiffleList N p n hsum c.r (fun _ => 1)
           (fun _ => zero_le_one)) := by
  have hpc := arbitraryPile_protocol_cost N p n hsum c.r (fun _ => 1)
    (fun _ => zero_le_one) 1 zero_le_one (genPairExchanges N p n c.seq)
  have hlen := genPairExchanges_length N p n hsum c.seq hleg
  have hmid : (genCost c : Rat)
      = (c.seq.length : Rat) + ((List.finRange p).map (fun i => (c.r i : Rat))).sum := by
    simp only [genCost, Nat.cast_add, gen_ratCast_listSum]
    congr 1
    rw [List.map_map]
    congr 1
  have hgoal : (genCost c : Rat)
      = ((genPairExchanges N p n c.seq).length : Rat) * 1 +
        ((List.finRange p).map (fun i => (c.r i : Rat) * 1)).sum := by
    rw [hmid, ← hlen]
    simp only [mul_one]
  exact hgoal.trans hpc.symm

/-- A weighted-cost datum for the gen-domain: a nonnegative per-exchange cost
and per-pile riffle weights. -/
structure GenWeightedCost (p : Nat) where
  exCost : Rat
  rifW : Fin p → Rat
  hex : 0 ≤ exCost
  hrif : ∀ i, 0 ≤ rifW i

/-- The declared weighted cost of a candidate: exchange count times the
per-exchange cost, plus the riffle-weighted total riffle sum. -/
def genWeightedCost {p : Nat} (w : GenWeightedCost p) (c : GenCandidate p) : Rat :=
  (c.seq.length : Rat) * w.exCost +
    ((List.finRange p).map (fun i => (c.r i : Rat) * w.rifW i)).sum

/-- Strict weighted improvement, as the fold's `better` relation. -/
def genWeightedBetter {p : Nat} (w : GenWeightedCost p) :
    GenCandidate p → GenCandidate p → Prop :=
  fun a b => genWeightedCost w a < genWeightedCost w b

instance {p : Nat} (w : GenWeightedCost p) :
    DecidableRel (genWeightedBetter w) := fun _ _ =>
  inferInstanceAs (Decidable (genWeightedCost w _ < genWeightedCost w _))

theorem genWeightedBetter_le {p : Nat} (w : GenWeightedCost p) {a b : GenCandidate p}
    (h : genWeightedBetter w a b) : genWeightedCost w a ≤ genWeightedCost w b :=
  le_of_lt h

theorem genWeightedBetter_not_le {p : Nat} (w : GenWeightedCost p) {a b : GenCandidate p}
    (h : ¬ genWeightedBetter w a b) : genWeightedCost w b ≤ genWeightedCost w a :=
  le_of_not_gt h

/-- The weighted-cost physical kernel: the candidate's literal protocol with the
weighted exchange and riffle costs. -/
noncomputable def genPhysicalKernelW (cfg : GenConfig) (w : GenWeightedCost cfg.p)
    (c : GenCandidate cfg.p) : FiniteKernel (Shufflemath.FiniteDeck.Deck cfg.N)
      (Shufflemath.FiniteDeck.Deck cfg.N) :=
  ProtocolCertificate.kernelOfCosted
    ((genPairExchanges cfg.N cfg.p cfg.n c.seq).map
      (fun s => PairExchange.exchangeCosted cfg.hsum s w.exCost w.hex) ++
     physicalRiffleList cfg.N cfg.p cfg.n cfg.hsum c.r w.rifW w.hrif)

/-- **Weighted-cost correspondence**: for every step-legal candidate and every
nonnegative weighted-cost datum, the declared weighted cost is exactly the
`CostedKernel.protocolCost` of the candidate's literal weighted physical
protocol (the same exchange list and riffle list that `gen_feasible_tv_le_budget`
certifies at the physical level). -/
theorem gen_physical_cost_weighted (N p : Nat) (n : Fin p → Nat) (hsum : (∑ i, n i) = N)
    (w : GenWeightedCost p) (c : GenCandidate p)
    (hleg : ∀ t ∈ c.seq, genStepLegal n t = true) :
    genWeightedCost w c =
      CostedKernel.protocolCost
        ((genPairExchanges N p n c.seq).map
          (fun s => PairExchange.exchangeCosted hsum s w.exCost w.hex) ++
         physicalRiffleList N p n hsum c.r w.rifW w.hrif) := by
  have hpc := arbitraryPile_protocol_cost N p n hsum c.r w.rifW w.hrif w.exCost w.hex
    (genPairExchanges N p n c.seq)
  have hlen := genPairExchanges_length N p n hsum c.seq hleg
  have hgoal : genWeightedCost w c
      = ((genPairExchanges N p n c.seq).length : Rat) * w.exCost +
        ((List.finRange p).map (fun i => (c.r i : Rat) * w.rifW i)).sum := by
    simp only [genWeightedCost]
    rw [hlen]
  exact hgoal.trans hpc.symm

/-- **Weighted selection specification**: the generic production fold with the
weighted improvement relation and weighted declared cost returns, for any
candidate list, a weighted-cost-minimal certified feasible candidate (membership,
feasibility, and minimality among feasible domain candidates) — the weighted
analogue of `genBest_spec`, via the ordered-cost fold specification
`gFolds_spec_ordered`. -/
theorem genBest_weighted_spec (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (maxLen maxK maxR : Nat) (eps : Rat) (w : GenWeightedCost cfg.p)
    (cs : List (GenCandidate cfg.p)) :
    ∀ x, gBest (genWeightedBetter w) (genFeasible cfg t0 maxLen maxK maxR eps) cs = some x →
      x ∈ cs ∧ genFeasible cfg t0 maxLen maxK maxR eps x ∧
      ∀ b ∈ cs, genFeasible cfg t0 maxLen maxK maxR eps b →
        genWeightedCost w x ≤ genWeightedCost w b := by
  intro x hx
  have hspec := gFolds_spec_ordered (genWeightedBetter w) (genWeightedCost w)
    (fun a b h => genWeightedBetter_le w h) (fun a b h => genWeightedBetter_not_le w h)
    (genFeasible cfg t0 maxLen maxK maxR eps) cs none
    (fun _ ha => by cases ha) x hx
  simp only [Option.toList_none, List.nil_append] at hspec
  exact hspec

/-- **Weighted selection nonemptiness**: any certified feasible candidate in the
list witnesses that the weighted fold returns `some`. -/
theorem genBest_weighted_nonempty (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (maxLen maxK maxR : Nat) (eps : Rat) (w : GenWeightedCost cfg.p)
    (cs : List (GenCandidate cfg.p)) :
    (∃ x ∈ cs, genFeasible cfg t0 maxLen maxK maxR eps x) →
    ∃ y, gBest (genWeightedBetter w) (genFeasible cfg t0 maxLen maxK maxR eps) cs = some y := by
  rintro ⟨x, hxcs, hxfeas⟩
  exact MixedOptimizer.exists_some_of_mem_feasible (genWeightedBetter w)
    (genFeasible cfg t0 maxLen maxK maxR eps) cs x hxcs hxfeas

/-- The unit weighted-cost datum: both weights are `1`, so the weighted declared
cost recovers `genCost`. -/
def genWeightedCostUnit (p : Nat) : GenWeightedCost p :=
  { exCost := 1, rifW := fun _ => 1, hex := zero_le_one, hrif := fun _ => zero_le_one }

/-- The unit weighted cost is the declared cost. -/
theorem genWeightedCost_unit (p : Nat) (c : GenCandidate p) :
    genWeightedCost (genWeightedCostUnit p) c = (genCost c : Rat) := by
  simp only [genWeightedCost, genWeightedCostUnit, mul_one, genCost, Nat.cast_add,
    gen_ratCast_listSum]
  congr 1
  rw [List.map_map]
  congr 1

/-- **Pareto feasibility inheritance**: every candidate on the gen-domain
Pareto frontier (cost `genCost`, certified-budget bound) is certified feasible. -/
theorem genPareto_feasible {cfg : GenConfig} {t0 : Fin cfg.p → Fin cfg.c → Nat}
    {maxLen maxK maxR : Nat} {eps : Rat} {cs : List (GenCandidate cfg.p)}
    {x : GenCandidate cfg.p}
    (h : x ∈ MixedOptimizer.gParetoFrontier (fun c => genCost c) (genCertifiedBudget cfg t0)
      (genFeasible cfg t0 maxLen maxK maxR eps) cs) :
    genFeasible cfg t0 maxLen maxK maxR eps x :=
  decide_eq_true_iff.mp
    (List.mem_filter.mp (MixedOptimizer.gParetoFrontier_mem
      (fun c => genCost c) (genCertifiedBudget cfg t0)
      (genFeasible cfg t0 maxLen maxK maxR eps) h).1).2

/-- **Pareto non-domination**: no feasible candidate on the list strictly
dominates a frontier candidate in (declared cost, certified budget). -/
theorem genPareto_nondominated {cfg : GenConfig} {t0 : Fin cfg.p → Fin cfg.c → Nat}
    {maxLen maxK maxR : Nat} {eps : Rat} {cs : List (GenCandidate cfg.p)}
    {x : GenCandidate cfg.p}
    (h : x ∈ MixedOptimizer.gParetoFrontier (fun c => genCost c) (genCertifiedBudget cfg t0)
      (genFeasible cfg t0 maxLen maxK maxR eps) cs) :
    ¬ ∃ y ∈ cs.filter (genFeasible cfg t0 maxLen maxK maxR eps),
      MixedOptimizer.gParetoDominates (fun c => genCost c) (genCertifiedBudget cfg t0) y x :=
  (MixedOptimizer.gParetoFrontier_mem (fun c => genCost c) (genCertifiedBudget cfg t0)
    (genFeasible cfg t0 maxLen maxK maxR eps) h).2

end CostCorrespondence

end GeneralOptimizer
end FiniteDeck
end Shufflemath