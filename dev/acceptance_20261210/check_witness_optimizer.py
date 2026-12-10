#!/usr/bin/env python3
"""Executable acceptance check for the 2026-12-10 operator rejection:
the arbitrary-pile witness optimizer repair (WitnessSelection defect).

FAIL-FIRST GATE.  At HEAD ``f5a96e8`` this script exits NON-ZERO: the typed
consumer ``consumers/optimizer_repair.lean`` cannot compile (the production
module ``Shufflemath.FiniteDeck.GeneralOptimizer`` does not exist), and the
current-implementation driver ``driver_current.lean`` demonstrates the defect
(the zero-exchange candidate is ACCEPTED at cost 40 although its actual
histogram TV is 89/90).  The script exits 0 — without modification — only when
the repaired production code satisfies P1–P5 below.

Contract (operator rejection 2026-12-10, binding):

* **P1** The zero-exchange candidate ``{seq := [], r := (13,13,14)}`` is
  **not** feasible under the production predicate.
* **P2** Every candidate accepted by the production fold has **actual**
  histogram TV ``< 1/1000``.  At the enumerable cutoff ``(0,1,14)`` every
  candidate has an empty exchange sequence, hence actual histogram TV
  ``89/90 >= 1/1000``; the check therefore forces ``acceptedCount = 0``.
* **P3** The selected candidate has actual histogram TV ``< 1/1000``; at the
  operational cutoffs the selection theorem is the typed consumer
  ``c_selected_sound`` (compiled, not evaluated — the operational domain has
  ~4.4e13 candidates).
* **P4** The witness remains feasible, with certified budget
  ``10351/11796480 < 1/1000``, cost ``54``, and actual histogram TV
  ``8191/11796480`` (operator-confirmed pin).
* **P5** The production budget is **candidate-specific**: computed from each
  candidate's actual ordered exchange sequence.  Two candidates with the same
  riffle counts but different exchange sequences receive different certified
  budgets, each exactly ``telescope + actualHistTV(seq)``.  No externally
  supplied budget is accepted anywhere (enforced by the consumer's type
  signatures: ``genCertifiedBudget cfg t0 c`` and ``genFeasible cfg t0 ...``
  take no budget argument).

The ACTUAL histogram TVs below are computed independently with the production
evaluator ``experiments/histogram_protocol.py`` (exact rational
``propagate`` + closed-form ``stationary_mass`` + half-sum TV over all
margin-compatible tables).  Riffles do not change the histogram table
(pile membership and colors are invariant), so the actual histogram TV of a
candidate depends only on its exchange sequence; the riffle counts enter the
budget through the telescope term.
"""

from __future__ import annotations

import ast
import importlib.util
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]

FAILURES: list[str] = []


def check(name: str, cond: bool, detail: str = "") -> None:
    print(f"[{'PASS' if cond else 'FAIL'}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        FAILURES.append(name)


def load_histogram_protocol():
    spec = importlib.util.spec_from_file_location(
        "histogram_protocol", REPO / "experiments" / "histogram_protocol.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# --------------------------------------------------------------------------
# Independent ACTUAL-histogram-TV computation (production evaluator).
# --------------------------------------------------------------------------

hp = load_histogram_protocol()

# Six-card witness configuration: N=6, three piles of two, three colors
# (original-owner colors).  Start table: pile i holds two cards of color i.
T0 = ((2, 0, 0), (0, 2, 0), (0, 0, 2))


def compositions(total: int, parts: int):
    if parts == 1:
        yield (total,)
        return
    for v in range(total + 1):
        for rest in compositions(total - v, parts - 1):
            yield (v,) + rest


def all_compatible_tables():
    """All 3x3 histogram tables with pile margins (2,2,2) and color margins
    (2,2,2) — exactly the support of the stationary histogram law."""
    out = []
    for r0 in compositions(2, 3):
        for r1 in compositions(2, 3):
            r2 = tuple(2 - r0[h] - r1[h] for h in range(3))
            if all(v >= 0 for v in r2):
                out.append((r0, r1, r2))
    return out


TABLES = all_compatible_tables()
STATIONARY = {t: hp.stationary_mass(t) for t in TABLES}


def actual_hist_tv(steps) -> Fraction:
    """Actual histogram TV after the ordered exchange sequence ``steps``
    (riffles do not change the table): exact ``propagate`` law vs the
    stationary histogram law, half-sum over all compatible tables."""
    law = hp.propagate({T0: Fraction(1)}, list(steps))
    total = Fraction(0)
    for t in set(law) | set(TABLES):
        total += abs(law.get(t, Fraction(0)) - STATIONARY.get(t, Fraction(0)))
    return total / 2


def telescope(rv) -> Fraction:
    """Pile telescope bound sum_i C(n_i,2)/2^{r_i} with n_i = 2 (C(2,2)=1)."""
    return sum(Fraction(1, 2 ** x) for x in rv)


WITNESS_SEQ = [(0, 1, 1), (0, 2, 1), (1, 2, 1)] * 4
ONE_EXCHANGE_SEQ = [(0, 1, 1)]
ZE_RIFLES = (13, 13, 14)
W_RIFLES = (14, 14, 14)

# --- ground-truth pins (operator-confirmed / independently derived) ---
TV_ZERO = actual_hist_tv([])                    # expected 89/90
TV_ONE = actual_hist_tv(ONE_EXCHANGE_SEQ)       # expected 43/45
TV_WITNESS = actual_hist_tv(WITNESS_SEQ)        # expected 8191/11796480
BUDGET_ZERO = telescope(ZE_RIFLES) + TV_ZERO    # expected 11669008/11796480
BUDGET_ONE = telescope(ZE_RIFLES) + TV_ONE      # expected 11275792/11796480
BUDGET_WITNESS = telescope(W_RIFLES) + TV_WITNESS  # expected 10351/11796480

print(f"# compatible tables: {len(TABLES)}")
print(f"# actual histTV empty-seq (13,13,14) = {TV_ZERO}")
print(f"# actual histTV one-exchange (0,1,1) = {TV_ONE}")
print(f"# actual histTV witness 12-exchange  = {TV_WITNESS}")
print(f"# certified budget empty-seq = {BUDGET_ZERO}")
print(f"# certified budget one-exchange = {BUDGET_ONE}")
print(f"# certified budget witness = {BUDGET_WITNESS}")

check("pin: actual histTV empty-seq == 89/90", TV_ZERO == Fraction(89, 90), f"got {TV_ZERO}")
check("pin: actual histTV one-exchange == 43/45", TV_ONE == Fraction(43, 45), f"got {TV_ONE}")
check("pin: actual histTV witness == 8191/11796480",
      TV_WITNESS == Fraction(8191, 11796480), f"got {TV_WITNESS}")
check("pin: telescope(13,13,14) == 5/16384", telescope(ZE_RIFLES) == Fraction(5, 16384))
check("pin: telescope(14,14,14) == 3/16384", telescope(W_RIFLES) == Fraction(3, 16384))
check("pin: budget empty-seq == 11669008/11796480",
      BUDGET_ZERO == Fraction(11669008, 11796480), f"got {BUDGET_ZERO}")
check("pin: budget one-exchange == 11275792/11796480",
      BUDGET_ONE == Fraction(11275792, 11796480), f"got {BUDGET_ONE}")
check("pin: budget witness == 10351/11796480",
      BUDGET_WITNESS == Fraction(10351, 11796480), f"got {BUDGET_WITNESS}")
check("pin: witness budget < 1/1000", BUDGET_WITNESS < Fraction(1, 1000))
check("pin: actual histTV witness < 1/1000", TV_WITNESS < Fraction(1, 1000))
check("pin: zero-exchange actual TV >= 1/1000 (so it MUST be rejected)",
      TV_ZERO >= Fraction(1, 1000), f"{TV_ZERO} >= 1/1000")


# --------------------------------------------------------------------------
# Lean drivers.
# --------------------------------------------------------------------------

def run_lean(path: Path, timeout: int = 900):
    # Plain `lake env lean` elaborates the file and executes every `#eval`
    # (elaboration-time commands); `--run` would additionally require a `main`
    # declaration and exit non-zero without one.
    cmd = ["lake", "env", "lean", str(path)]
    proc = subprocess.run(cmd, cwd=REPO, capture_output=True, text=True, timeout=timeout)
    return proc


def norm(value: str) -> str:
    """Strip redundant outer parentheses when they are balanced around the
    whole value (`(some 0)` -> `some 0`, `(some (13, (13, 14)))` ->
    `some (13, (13, 14))`)."""
    value = value.strip()
    while value.startswith("(") and value.endswith(")"):
        depth = 0
        closes_at_end = False
        for i, ch in enumerate(value):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    closes_at_end = (i == len(value) - 1)
                    break
        if not closes_at_end:
            break
        value = value[1:-1].strip()
    return value


def parse_schema(proc: subprocess.CompletedProcess, tag: str) -> dict:
    out = {}
    for line in proc.stdout.splitlines():
        line = line.strip()
        # Lean's #eval prints string results wrapped in double quotes.
        if line.startswith('"'):
            line = line[1:]
        if line.endswith('"'):
            line = line[:-1]
        if not line.startswith(tag + " "):
            continue
        body = line[len(tag) + 1:]
        key, sep, value = body.rpartition("=")
        if not sep:
            continue
        out[key.strip()] = value.strip()
    return out


def frac(s: str) -> Fraction:
    num, den = s.split("/")
    return Fraction(int(num), int(den))


# --- 1. current-implementation driver: EVIDENCE of the defect (non-gating
#        once the repair retires the defective API) ---
print("\n# --- driver_current.lean (current-implementation defect evidence) ---")
drv = run_lean(HERE / "driver_current.lean")
if drv.returncode == 0:
    cur = parse_schema(drv, "CURDEF")
    print(drv.stdout.strip())
    check("defect demonstrated: zero-exchange ACCEPTED by current predicate",
          cur.get("zeroExchange feasible") == "true",
          f"got {cur.get('zeroExchange feasible')}")
    check("defect demonstrated: current selection has zero exchanges at cost 40",
          norm(cur.get("cutoff0 selectedSeqLen", "")) == "some 0"
          and norm(cur.get("cutoff0 selectedCost", "")) == "some 40",
          f"seqLen={cur.get('cutoff0 selectedSeqLen')} cost={cur.get('cutoff0 selectedCost')}")
    check("defect demonstrated: shared external budget 8191/11796480",
          cur.get("sharedBudget") == "8191/11796480", f"got {cur.get('sharedBudget')}")
else:
    print("(driver_current.lean did not run — legacy API retired by the repair; non-gating)")
    print(drv.stderr[-2000:] if drv.stderr else "")

# --- 2. repaired optimizer consumer: THE GATE ---
print("\n# --- consumers/optimizer_repair.lean (repaired-contract gate) ---")
opt = run_lean(HERE / "consumers" / "optimizer_repair.lean")
if opt.returncode != 0:
    print("COMPILER/ELABORATOR OUTPUT (tail):")
    print((opt.stderr or opt.stdout)[-4000:])
    check("optimizer repair consumer compiles and runs", False,
          "module Shufflemath.FiniteDeck.GeneralOptimizer missing or contract violated")
else:
    check("optimizer repair consumer compiles and runs", True)
    gen = parse_schema(opt, "GENOPT")
    print(opt.stdout.strip())

    # P1: zero-exchange rejected.
    check("P1 zero-exchange NOT feasible", gen.get("zeroExchange feasible") == "false",
          f"got {gen.get('zeroExchange feasible')}")
    check("P1 zero-exchange certified budget == telescope + actualHistTV(empty)",
          frac(gen.get("zeroExchange budget", "0/1")) == BUDGET_ZERO,
          f"got {gen.get('zeroExchange budget')} expected {BUDGET_ZERO}")

    # P2: every accepted candidate has actual histTV < 1/1000.  At cutoff
    # (0,1,14) all candidates have empty seq => actual TV = 89/90, so the
    # only correct acceptedCount is 0.
    accepted_r = gen.get("cutoff=0,1,14 acceptedR", "[]")
    accepted = ast.literal_eval(accepted_r)
    check("P2 acceptedCount == 0 at enumerable cutoff",
          gen.get("cutoff=0,1,14 acceptedCount") == "0" and len(accepted) == 0,
          f"count={gen.get('cutoff=0,1,14 acceptedCount')} list={accepted_r}")
    for rv in accepted:
        check(f"P2 accepted candidate {rv} actual histTV < 1/1000",
              actual_hist_tv([]) < Fraction(1, 1000),
              "empty-seq candidate has actual TV 89/90")

    # P3: selection at the enumerable cutoff is none (nothing is sound);
    # the operational-cutoff selection theorem is the typed consumer
    # c_selected_sound (compiled above — same candidate, same semantics).
    check("P3 selected == none at enumerable cutoff",
          norm(gen.get("cutoff=0,1,14 selected", "")) == "none",
          f"got {gen.get('cutoff=0,1,14 selected')}")

    # P4: witness remains feasible with the pinned certified budget and cost.
    check("P4 witness feasible", gen.get("witness feasible") == "true",
          f"got {gen.get('witness feasible')}")
    check("P4 witness budget == 10351/11796480",
          frac(gen.get("witness budget", "0/1")) == Fraction(10351, 11796480),
          f"got {gen.get('witness budget')}")
    check("P4 witness cost == 54", gen.get("witness cost") == "54",
          f"got {gen.get('witness cost')}")
    check("P4 witness budget == telescope(14,14,14) + actualHistTV(witnessSeq)",
          frac(gen.get("witness budget", "0/1")) == BUDGET_WITNESS)

    # P5: candidate-specific budgets, no externally supplied budget.
    check("P5 budgets differ for same riffles / different sequences",
          gen.get("budgetsDiffer") == "true", f"got {gen.get('budgetsDiffer')}")
    check("P5 budgetEmptySeq == telescope + actualHistTV(empty) exactly",
          frac(gen.get("budgetEmptySeq", "0/1")) == BUDGET_ZERO,
          f"got {gen.get('budgetEmptySeq')}")
    check("P5 budgetOneExchange == telescope + actualHistTV([(0,1,1)]) exactly",
          frac(gen.get("budgetOneExchange", "0/1")) == BUDGET_ONE,
          f"got {gen.get('budgetOneExchange')}")

print()
if FAILURES:
    print(f"RESULT: {len(FAILURES)} check(s) FAILED: {FAILURES}")
    sys.exit(1)
print("RESULT: all witness-optimizer acceptance checks PASS")
sys.exit(0)