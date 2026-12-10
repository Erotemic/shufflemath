# Operator rejection 2026-12-10 — fail-first acceptance checks

**Status.** Phase 1 of the repair is landed: the operator's counterexample and
the five reopened finite-model obligations are converted into executable
acceptance checks and typed Lean consumers, and the checks are **demonstrated
to fail against the current implementation** (HEAD `f5a96e8`), per the
ordering directive. Repairs (Phases 2–3) follow.

**Binding inputs.**

* Operator rejection of the completion declaration at `f5a96e8` (HIGH-severity
  semantic defect in `WitnessSelection.lean`; reopen the arbitrary-pile
  optimizer obligation and the outstanding finite-model obligations O1–O5).
* Ordering directive: executable acceptance checks and typed consumers first,
  demonstrated failing against the current implementation; no weakened checks,
  no externally supplied unverified budgets, no specialization away required
  generality, no reclassification of binding obligations as research residue.
* Goal `20261203162023-wiz03m` completion contract, ledger
  `docs/planning/final-repository-acceptance.md`, finish guide
  `docs/planning/proof-strategies/2026-12-09-finish-after-9181298.md`.

## 1. The defect (confirmed by execution, not only by reading)

`Shufflemath/FiniteDeck/WitnessSelection.lean:296`:

```lean
def wFeasible (maxLen maxK maxR : Nat) (B : Rat) (c : WPairCandidate) : Prop :=
  c ∈ witnessDomain maxLen maxK maxR ∧ wTelescope c + B < 1/1000
```

The budget `B` is supplied **externally** and is the same for every candidate;
it does not depend on `c.seq`. With `B = wHistTVBudget` (the exact histogram TV
of the *witness* 12-exchange schedule, `8191/11796480`):

* The zero-exchange candidate `{seq := [], r := (13,13,14)}` has telescope
  `5/16384 = 3600/11796480`, so `wTelescope c + B = 11791/11796480 < 1/1000`
  and the candidate is **accepted** at declared cost `40`.
* Its **actual** histogram TV is `89/90` (independently computed below) —
  feasibility says nothing about it.
* Because feasibility is sequence-independent, the minimum-cost selection
  (`gBest wBetter`) **necessarily** picks a zero-exchange candidate.

`driver_current.lean` (evaluated, full output in
`dev/acceptance_20261210/fail_first_evidence.txt`) reproduces the operator's
counterexample through the production predicate:

```
CURDEF cutoff0 domainLength=3375
CURDEF zeroExchange feasible=true      ← accepted
CURDEF zeroExchange cost=40
CURDEF sharedBudget=8191/11796480
CURDEF zeroExchange predicateSum=11791/11796480   ← < 1/1000
CURDEF cutoff0 acceptedCount=7
CURDEF cutoff0 selectedSeqLen=(some 0)  ← zero exchanges selected
CURDEF cutoff0 selectedCost=(some 40)
CURDEF cutoff0 selectedR=(some (13, (13, 14)))
```

(At the enumerable cutoff `(0,1,14)` the domain has 3375 candidates, all with
empty exchange sequences; the predicate accepts exactly the 7 riffle-count
vectors with telescope `5/16384` or smaller, and the fold selects
`(13,13,14)` at cost 40. The operational cutoff `(12,1,14)` has ≈4.4e13
candidates and is not `decide`-able — itself a symptom: the operational
selection theorem is Prop-level existence only.)

## 2. Independent arithmetic (verified before any repair code exists)

`dev/acceptance_20261210/check_witness_optimizer.py` recomputes the ACTUAL
histogram TVs with the production evaluator `experiments/histogram_protocol.py`
(exact rational `propagate` + closed-form `stationary_mass` + half-sum TV over
all 21 margin-compatible tables), from first principles — not from the oracle
script's constants. All 11 pins PASS:

| quantity | value |
|---|---|
| actual histTV, empty exchange seq (start T0) | `89/90` |
| actual histTV, one exchange `(0,1,1)` | `43/45` |
| actual histTV, witness 12-exchange seq | `8191/11796480` |
| telescope `(13,13,14)` | `5/16384` |
| telescope `(14,14,14)` | `3/16384` |
| certified budget empty-seq `= 5/16384 + 89/90` | `11669008/11796480` |
| certified budget one-exchange `= 5/16384 + 43/45` | `11275792/11796480` |
| certified budget witness `= 3/16384 + 8191/11796480` | `10351/11796480 < 1/1000` |
| zero-exchange actual TV `≥ 1/1000` | yes (`89/90`) |

Key structural facts used by the repair: riffles do not change the histogram
table (pile membership and colors are invariant), so the actual histogram TV of
a candidate depends only on its exchange sequence; the riffle counts enter the
budget through the telescope term. Hence a **candidate-specific** certified
budget `telescope(r) + actualHistTV(seq)` is both computable and sound.

## 3. Fail-first harness (landed in this patch)

All files under `dev/acceptance_20261210/`:

* `README.md` — protocol, contract P1–P5 and O1–O5, pins, run instructions.
* `driver_current.lean` — defect evidence against the CURRENT production
  predicate (schema `CURDEF`, parsed by the checker).
* `consumers/optimizer_repair.lean` — typed consumers C1–C6 + executable
  schema `GENOPT` for the repaired optimizer (compiles only when
  `Shufflemath.FiniteDeck.GeneralOptimizer` exists with the committed API).
* `consumers/biased_histories.lean`, `correlated_cut_first.lean`,
  `positive_minorization.lean`, `robust_certificates.lean`,
  `periodic_control.lean` — typed consumers for O1–O5.
* `check_witness_optimizer.py`, `check_obligations.py` — the two gates; they
  exit 0 **without modification** only when the repaired code satisfies the
  contract.
* `fail_first_evidence.txt` — captured output of both gates at HEAD `f5a96e8`.

Gate results at HEAD `f5a96e8` (all as designed):

* `check_witness_optimizer.py`: 11 pins PASS, 3 defect-demonstration checks
  PASS (evidence), consumer gate **FAIL** (module missing) → **EXIT 1**.
* `check_obligations.py`: 40 independent O1–O5 pin computations PASS, all 5
  typed consumers **FAIL** to compile (modules missing) → **EXIT 1**.

### The repaired optimizer contract (P1–P5, binding)

* **P1** the zero-exchange candidate `{seq := [], r := (13,13,14)}` is NOT
  feasible under the production predicate (its certified budget
  `11669008/11796480 ≥ 1/1000`);
* **P2** every candidate accepted by the production fold has ACTUAL histogram
  TV `< 1/1000` — at the enumerable cutoff every candidate has an empty
  sequence with actual TV `89/90`, so the only correct `acceptedCount` is 0;
* **P3** the selected candidate has actual TV `< 1/1000`; at operational
  cutoffs the selection theorem is the typed consumer `c_selected_sound`
  (compiled; the operational domain is not evaluable);
* **P4** the witness remains feasible with certified budget exactly
  `10351/11796480` and cost `54`;
* **P5** the budget is candidate-specific: computed from each candidate's
  actual ordered exchange sequence; two candidates with the same riffle counts
  but different sequences receive different budgets, each exactly
  `telescope + actualHistTV(seq)`. No externally supplied budget is accepted
  anywhere (the consumer's type signatures take no budget argument).

**Evaluability constraint (binding, documented in the consumer docstring):**
`genFeasible cfg t0 maxLen maxK maxR eps c` checks the candidate's cutoff
bounds and its per-candidate certified budget; it must NOT re-scan the domain
list for membership (the operational domain has ≈4.4e13 candidates, so any
feasibility test enumerating it is non-evaluable). Domain membership is
supplied separately by the fold over `genDomain`.

### Reopened obligations (O1–O5) — pins independently verified

Each consumer states the compiled obligation; `check_obligations.py`
recomputes every pin from first principles (enumerated collision sums, an
independent forced-tail word-law implementation, direct TV half-sums,
Eulerian-likelihood product TV, matrix-power minorization search):

* **O1** biased independent-history composition: fixed-pair collision
  `= ∏_t Σ_a p_t(a)²` (including zero-probability labels);
  `TV ≤ bad mass ≤ min(1, choose(N,2)·collision)`. Pins: N=2 collision
  `5/16` (enumerated); N=3 collision `11/64`, some-pair `227/512 ≤ 33/64`.
* **O2** actual correlated cut-first physical kernel with forced tails:
  word masses `3/8, 3/8, 3/32, 3/32, 1/32, 1/32`; TV `5/12` to the uniform
  fixed-cut interleaving; reference `3/4` to full uniform; **direct** pin
  `37/48` for the actual kernel to full uniform (the chained bound
  `5/12 + 3/4 > 1` is vacuous — recorded, not claimed).
* **O3** positive-component minorization: atom `≥ 1/a^N`,
  `alpha = eta·N!/a^N`, contraction `(1−alpha)^t·TV`; instance N=3, a=3,
  eta=1/2 gives `alpha = 1/9` and one-step bound `20/27`.
* **O4** instantiated robust operational certificates: N=4, split 2/2, k=1,
  r=s=4 — exact actual deck TV `1/3`; product TV `33/1024`; certificate
  `1123/3072 < 2/5`; `1/3 ≤ cert` (the equality is not replaced by a bound).
* **O5** compiled balanced periodic control: k=2 full exchange = deterministic
  membership complement (two-cycles, no fixed points); uniform stationary;
  TV from a point mass `5/6` at EVERY t; k=1 swap contrast has the odd cycle
  `{0,1}→{0,2}→{0,3}` and a positive minorization for some power (first
  all-positive power m=2, beta=1/8, alpha=3/4 against U).

## 4. Repair plan (Phases 2–4)

* **Phase 2 — `Shufflemath/FiniteDeck/GeneralOptimizer`**: LIST-based
  executable histogram evaluator (exact rational); LIST-sum↔Finset-sum bridge;
  chain-level `represents` induction for the exchange steps and riffle
  telescope; generalized `GenCandidate p` / `GenConfig` (pile count is a
  parameter, six cards are the instance); per-candidate `genCertifiedBudget`
  from the actual ordered sequence; `genFeasible` as a `DecidablePred`
  (bounds + budget only, per the evaluability constraint); operational
  soundness for EVERY accepted candidate AND the selected candidate via the
  `ArbitraryPileLift` physical certificate (`arbitraryPile_deck_certificate`);
  zero-exchange regression `gen_zeroExchange_not_feasible`; witness acceptance
  `gen_witness_feasible` + budget pin `10351/11796480`. `gBest` selection spec
  unchanged (same fold, now over a sound predicate).
* **Phase 3** — the five obligation modules `BiasedHistories`,
  `CorrelatedCutFirst`, `PositiveMinorization`, `RobustControl`,
  `BalancedPeriodic` with exactly the APIs the consumers import.
* **Phase 4** — update `dev/final_typed_consumer.lean` (compiled periodic
  control replaces the residue text; optimizer soundness rows added); re-run
  the full verification suite (18 sections + three operator acceptance packs +
  both spectral checkers + oracle + api-edge + `make test` + `--pair` + import
  probe) at the new candidate; axiom-closure differences audit; fresh
  adversarial semantic audit; the same-candidate/same-semantics identity audit
  (production executable, feasibility predicate, selection theorem, and
  physical soundness theorem all refer to the same candidate and the same
  operational semantics — a theorem conditional on an externally established
  bound is NOT a substitute for a certified executable optimizer); manifest /
  ledger / audit updates; tally publish.

All completed mathematics and all operator-owned fixtures
(`dev/operator_acceptance/`, `_20261205/`, `_20261207/`) are preserved; the
defective `wFeasible` API is replaced, not weakened, and the witness's
verified arithmetic (cost 54, budget `10351/11796480`) is a regression pin,
not a casualty.