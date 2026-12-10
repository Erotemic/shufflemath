import Shufflemath.FiniteDeck.WitnessSelection

open Shufflemath.FiniteDeck
open Shufflemath.FiniteDeck.MixedOptimizer

/-!
# Fail-first driver: the CURRENT production optimizer (HEAD f5a96e8)

One-shot demonstration of the HIGH-severity semantic defect the operator
identified in `Shufflemath/FiniteDeck/WitnessSelection.lean`:

* `wFeasible maxLen maxK maxR B c` takes an **externally supplied** histogram
  budget `B`, identical for every candidate.  With `B = wHistTVBudget` (the
  oracle-confirmed exact histogram TV of the *witness* 12-exchange schedule),
  the zero-exchange candidate `{seq := [], r := (13,13,14)}` passes: its
  telescope is `5/16384 = 3600/11796480` and `3600/11796480 + 8191/11796480
  = 11791/11796480 < 1/1000`, at cost `40`.
* Its ACTUAL histogram TV is `89/90` (computed independently by
  `check_witness_optimizer.py` through `experiments/histogram_protocol.py`),
  so feasibility does not imply operational soundness, and because feasibility
  is sequence-independent the generic fold's minimum-cost selection
  necessarily contains zero exchanges.

This driver emits a stable `CURDEF` schema consumed by
`check_witness_optimizer.py`.  It evaluates only the ENUMERABLE cutoff
`(maxLen, maxK, maxR) = (0, 1, 14)` (3375 candidates); the operational cutoff
`(12, 1, 14)` has ≈4.4e13 candidates and cannot be `#eval`'d — which is
itself part of the defect (the selection theorem there is only Prop-level
existence).  This file is evidence, not production: it is retired (its
compilation becomes optional) once the repair replaces the defective API.
-/

namespace Acceptance20261210

/-- The operator's counterexample: empty exchange sequence, riffle counts
`(13, 13, 14)`, declared cost `40`. -/
def zeroExchangeCandidate : WPairCandidate := { seq := [], r := wRiffle3 13 13 14 }

/-- The enumerable cutoff used for the defect demonstration. -/
def cLen : Nat := 0
def cK : Nat := 1
def cR : Nat := 14

def domainAt0 : List WPairCandidate := witnessDomain cLen cK cR

def acceptedAt0 : List WPairCandidate :=
  domainAt0.filter (fun c => decide (wFeasible cLen cK cR wHistTVBudget c))

def selectedAt0 : Option WPairCandidate :=
  gBest wBetter (wFeasible cLen cK cR wHistTVBudget) domainAt0

-- Domain size at the enumerable cutoff.
#eval "CURDEF cutoff0 domainLength=" ++ toString domainAt0.length

-- The defect: the zero-exchange candidate is ACCEPTED by the production
-- predicate at cost 40.
#eval "CURDEF zeroExchange feasible=" ++
  (if decide (wFeasible cLen cK cR wHistTVBudget zeroExchangeCandidate)
   then "true" else "false")
#eval "CURDEF zeroExchange cost=" ++ toString (wCost zeroExchangeCandidate)
#eval "CURDEF zeroExchange telescope=" ++
  toString (wTelescope zeroExchangeCandidate).num ++ "/" ++
  toString (wTelescope zeroExchangeCandidate).den

-- The externally supplied shared budget and the predicate's threshold sum.
#eval "CURDEF sharedBudget=" ++ toString wHistTVBudget.num ++ "/" ++
  toString wHistTVBudget.den
#eval "CURDEF zeroExchange predicateSum=" ++
  toString (wTelescope zeroExchangeCandidate + wHistTVBudget).num ++ "/" ++
  toString (wTelescope zeroExchangeCandidate + wHistTVBudget).den

-- How many candidates the production predicate accepts at the cutoff, and
-- what the generic fold selects (expected: a zero-exchange candidate, cost 40,
-- r = (13,13,14) — the first lexicographic minimum among the accepted).
#eval "CURDEF cutoff0 acceptedCount=" ++ toString acceptedAt0.length
#eval "CURDEF cutoff0 acceptedR=" ++
  toString (acceptedAt0.map (fun c => (c.r 0, c.r 1, c.r 2)))
#eval "CURDEF cutoff0 selectedSeqLen=" ++
  toString (selectedAt0.map (fun c => c.seq.length))
#eval "CURDEF cutoff0 selectedCost=" ++ toString (selectedAt0.map wCost)
#eval "CURDEF cutoff0 selectedR=" ++
  toString (selectedAt0.map (fun c => (c.r 0, c.r 1, c.r 2)))

-- The witness candidate's arithmetic: cost 54, telescope 3/16384, predicate
-- sum 10351/11796480 (preserved by the repair).  NOTE: the witness's
-- FEASIBILITY at the operational cutoffs `(12,1,14)` is deliberately NOT
-- `decide`d here: `wFeasible` includes `c ∈ witnessDomain 12 1 14`, and that
-- domain has ~4.4e13 candidates — not evaluable (this is itself part of the
-- defect: the operational selection theorem is Prop-level only).  The typed
-- consumer `c_witness_accepted` covers operational feasibility (compiled,
-- not evaluated).
#eval "CURDEF witness cost=" ++ toString (wCost witnessCandidate)
#eval "CURDEF witness telescope=" ++
  toString (wTelescope witnessCandidate).num ++ "/" ++
  toString (wTelescope witnessCandidate).den
#eval "CURDEF witness predicateSum=" ++
  toString (wTelescope witnessCandidate + wHistTVBudget).num ++ "/" ++
  toString (wTelescope witnessCandidate + wHistTVBudget).den

end Acceptance20261210