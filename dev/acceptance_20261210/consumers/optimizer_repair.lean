import Shufflemath.FiniteDeck.GeneralOptimizer
import Shufflemath.FiniteDeck.WitnessSixCard

open Shufflemath
open Shufflemath.FiniteDeck
open Shufflemath.FiniteDeck.GeneralOptimizer

/-!
# Typed acceptance consumer — arbitrary-pile optimizer repair

Operator rejection 2026-12-10 (HIGH-severity semantic defect in
`Shufflemath/FiniteDeck/WitnessSelection.lean`): `wFeasible` used the same
externally supplied histogram budget `B` for every exchange schedule, so the
zero-exchange candidate `{seq := [], r := (13,13,14)}` was accepted at cost 40
although its actual histogram TV is `89/90`, and the minimum-cost selection
necessarily contained zero exchanges.

This consumer states the repaired contract.  It was written **fail-first**
(2026-12-10): before the repair it did not compile, because the production
module `Shufflemath.FiniteDeck.GeneralOptimizer` did not exist.  Since the
repair (Pieces B/C, commits efdba45 and 6db952d) it compiles against the
production module.  The only edits made after that transition were **name
corrections** required by the actual module namespaces — no theorem statement,
positive control, or negative control was weakened or altered:

* `open WitnessSixCard (wT0 wA0)` removed: there is no `WitnessSixCard`
  namespace; `wT0`/`wA0` live in `Shufflemath.FiniteDeck` (opened above), so
  all `WitnessSixCard.wT0`/`WitnessSixCard.wA0` references became bare
  `wT0`/`wA0` (same terms).
* `Dist.apply` replaced by `FiniteKernel.apply` (the module's actual
  application spelling; `Dist.apply` never existed).
* bare `Deck` qualified as `Shufflemath.FiniteDeck.Deck`, because this
  consumer opens both `Shufflemath` and `Shufflemath.FiniteDeck` and the name
  `Deck` is ambiguous between them.

It compiles only when the repair provides, at the same time and over the same
operational semantics:

* **C1** a candidate interface generalized beyond the six-card instance
  (parameterized by the pile count);
* **C2** a per-candidate certified budget computed from the candidate's
  **actual ordered exchange sequence** — no externally supplied budget;
* **C3** the zero-exchange regression: the operator's counterexample is
  rejected;
* **C4** operational soundness for **every** accepted candidate: the actual
  deck TV of the candidate's literal physical kernel is ≤ its certified
  budget, hence `< eps`;
* **C5** the selection returns **the same candidate** the soundness theorem is
  stated at (same candidate, same operational semantics);
* **C6** the witness remains accepted with its certified budget pinned to
  `10351/11796480`.

**Evaluability constraint on `genFeasible` (binding for the repair):**
`genFeasible cfg t0 maxLen maxK maxR eps c` must check the candidate's cutoff
bounds (`c.seq.length ≤ maxLen`, `c.r i ≤ maxR`) and the per-candidate
certified budget — it must NOT re-scan the domain list for membership.  The
operational cutoff domain `(12,1,14)` has ~4.4e13 candidates, so any
feasibility test that enumerates it is non-evaluable, and the witness
feasibility `decide` in the driver below would hang.  Domain membership is
supplied separately by the fold over `genDomain`; the driver evaluates only
the enumerable cutoff `(0,1,14)` plus the witness's bounds/budget.

The executable schema (`GENOPT` lines at the bottom) is parsed by
`dev/acceptance_20261210/check_witness_optimizer.py`, which cross-checks the
emitted budgets against ACTUAL histogram TVs computed with the production
evaluator `experiments/histogram_protocol.py`.
-/

/-- The operator's counterexample riffle counts `(13,13,14)` as a `Fin 3 → Nat`
vector (self-contained: no dependency on the legacy domain API). -/
def zeR : Fin 3 → Nat := fun i => if i = 0 then 13 else if i = 1 then 13 else 14

/-- **C3 candidate**: the empty exchange sequence with riffle counts
`(13,13,14)`, declared cost `40`. -/
def zeCand : GenCandidate 3 := { seq := [], r := zeR }

/-- **P5 candidates**: same riffle counts `(13,13,14)`, different exchange
sequences (empty vs one `(0,1,1)` exchange). -/
def sameR_c1 : GenCandidate 3 := { seq := [], r := zeR }
def sameR_c2 : GenCandidate 3 := { seq := [(0, 1, 1)], r := zeR }

section Contract

/-- **C1 — generalized candidate interface.**  Candidates are parameterized by
the pile count alone; the six-card witness is the instance `p = 3`, not the
definition. -/
example (p : Nat) : Type := GenCandidate p

/-- **C1 — generalized configuration.**  The configuration carries the deck
size, pile count, per-pile sizes, color count, and color map, with the size
sum hypothesis. -/
example (N p c : Nat) (n : Fin p → Nat) (color : Fin N → Fin c)
    (hsum : (∑ i, n i) = N) : GenConfig :=
  { N := N, p := p, n := n, c := c, color := color, hsum := hsum }

/-- **C2 — per-candidate certified budget from the actual sequence.**  The
budget is a function of the configuration, the start histogram table, and the
candidate alone (no externally supplied budget argument). -/
example (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat) (c : GenCandidate cfg.p) :
    Rat := genCertifiedBudget cfg t0 c

/-- **C3 — zero-exchange regression.**  The operator's counterexample is
rejected: the empty exchange sequence with riffle counts `(13,13,14)` is not
feasible, because its certified budget (`telescope(13,13,14) + actual
histogram TV 89/90 of the empty run`) exceeds `1/1000`. -/
theorem c_zero_exchange_rejected :
    ¬ genFeasible sixCardGenConfig wT0 0 1 14 (1 / 1000) zeCand :=
  gen_zeroExchange_not_feasible

/-- **C4 — operational soundness for every accepted candidate.**  For any
feasible candidate, the actual deck TV of the candidate's literal physical
kernel (its ordered exchange list followed by its terminal riffles, from the
declared start deck) is strictly below `eps`. -/
theorem c_soundness_every_feasible (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (maxLen maxK maxR : Nat) (eps : Rat) (d0 : Shufflemath.FiniteDeck.Deck cfg.N)
    (c : GenCandidate cfg.p)
    (hc : genFeasible cfg t0 maxLen maxK maxR eps c) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d0) (genPhysicalKernel cfg c))
      (GSR.uniformDist (Shufflemath.FiniteDeck.Deck cfg.N)) < eps :=
  gen_feasible_tv_lt cfg t0 d0 c hc

/-- **C4 — the budget itself bounds the actual TV** (the certified budget is
not an optimistic scalar: it is an upper bound of the actual TV). -/
theorem c_soundness_bound (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (maxLen maxK maxR : Nat) (eps : Rat) (d0 : Shufflemath.FiniteDeck.Deck cfg.N)
    (c : GenCandidate cfg.p)
    (hc : genFeasible cfg t0 maxLen maxK maxR eps c) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d0) (genPhysicalKernel cfg c))
      (GSR.uniformDist (Shufflemath.FiniteDeck.Deck cfg.N)) ≤
      genCertifiedBudget cfg t0 c :=
  gen_feasible_tv_le_budget cfg t0 d0 c hc

/-- **C5 — same candidate, same semantics.**  The selection fold over the
operational cutoff domain returns a candidate that is feasible, and the actual
deck TV of *that same candidate's* literal physical kernel is `< 1/1000`. -/
theorem c_selected_sound :
    ∃ c, gBest genBetter (genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000))
        (genDomain sixCardGenConfig 12 1 14) = some c ∧
      Dist.tv (FiniteKernel.apply (Dist.pointMass wA0)
        (genPhysicalKernel sixCardGenConfig c))
        (GSR.uniformDist (Shufflemath.FiniteDeck.Deck 6)) < 1 / 1000 :=
  gen_best_selected_sound

/-- **C5 — selection specification** (membership, feasibility, and declared
cost minimality among feasible candidates). -/
theorem c_selection_spec :
    ∀ y, gBest genBetter (genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000))
        (genDomain sixCardGenConfig 12 1 14) = some y →
      y ∈ genDomain sixCardGenConfig 12 1 14 ∧
      genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000) y ∧
      ∀ b, b ∈ genDomain sixCardGenConfig 12 1 14 →
        genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000) b →
        genCost y ≤ genCost b :=
  genBest_spec

/-- **C6 — the witness remains accepted**, with its certified budget pinned to
the oracle-confirmed conservative value `3/16384 + 8191/11796480 =
10351/11796480 < 1/1000`. -/
theorem c_witness_accepted :
    genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000)
      witnessGenCandidate :=
  gen_witness_feasible

theorem c_witness_budget_pin :
    genCertifiedBudget sixCardGenConfig wT0 witnessGenCandidate =
      10351 / 11796480 :=
  gen_witness_budget_pin

end Contract

/-! ### Executable schema (parsed by `check_witness_optimizer.py`)

Everything below must be **kernel/compiled-evaluable**: the repaired budget is
computed by the LIST-based executable histogram evaluator, so feasibility is a
`DecidablePred` and the zero-exchange rejection is a `decide`-able fact. -/

section Driver

#eval "GENOPT zeroExchange feasible=" ++
  (if decide (genFeasible sixCardGenConfig wT0 0 1 14 (1 / 1000) zeCand)
   then "true" else "false")
#eval "GENOPT zeroExchange budget=" ++
  toString (genCertifiedBudget sixCardGenConfig wT0 zeCand).num ++ "/" ++
  toString (genCertifiedBudget sixCardGenConfig wT0 zeCand).den

#eval "GENOPT cutoff=0,1,14 domainLength=" ++
  toString (genDomain sixCardGenConfig 0 1 14).length
#eval "GENOPT cutoff=0,1,14 acceptedCount=" ++
  toString ((genDomain sixCardGenConfig 0 1 14).filter
    (fun c => decide (genFeasible sixCardGenConfig wT0 0 1 14 (1 / 1000) c))).length
#eval "GENOPT cutoff=0,1,14 acceptedR=" ++
  toString (((genDomain sixCardGenConfig 0 1 14).filter
    (fun c => decide (genFeasible sixCardGenConfig wT0 0 1 14 (1 / 1000) c))).map
    (fun c => (c.r 0, c.r 1, c.r 2)))
#eval "GENOPT cutoff=0,1,14 selected=" ++
  toString ((gBest genBetter (genFeasible sixCardGenConfig wT0 0 1 14 (1 / 1000))
    (genDomain sixCardGenConfig 0 1 14)).map (fun c => c.seq.length))

#eval "GENOPT budgetEmptySeq=" ++
  toString (genCertifiedBudget sixCardGenConfig wT0 sameR_c1).num ++ "/" ++
  toString (genCertifiedBudget sixCardGenConfig wT0 sameR_c1).den
#eval "GENOPT budgetOneExchange=" ++
  toString (genCertifiedBudget sixCardGenConfig wT0 sameR_c2).num ++ "/" ++
  toString (genCertifiedBudget sixCardGenConfig wT0 sameR_c2).den
#eval "GENOPT budgetsDiffer=" ++
  (if decide (genCertifiedBudget sixCardGenConfig wT0 sameR_c1 =
             genCertifiedBudget sixCardGenConfig wT0 sameR_c2)
   then "false" else "true")

#eval "GENOPT witness feasible=" ++
  (if decide (genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000) witnessGenCandidate)
   then "true" else "false")
#eval "GENOPT witness budget=" ++
  toString (genCertifiedBudget sixCardGenConfig wT0 witnessGenCandidate).num ++ "/" ++
  toString (genCertifiedBudget sixCardGenConfig wT0 witnessGenCandidate).den
#eval "GENOPT witness cost=" ++ toString (genCost witnessGenCandidate)

end Driver