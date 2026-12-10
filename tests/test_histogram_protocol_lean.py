"""Cross-check of the executable Lean histogram evaluator against the Python
production API.

Goal ``20261203162023-wiz03m`` section 2 requires the *executable reduced
histogram evaluator* (not merely a theorem about the noncomputable quotient
kernel) to be tested on 3+ piles/3+ colors, zero categories, ``k = 0``, and
the two-pile Bernoulli-Laplace specialization.  The executable counterpart is
``dev/export_histogram_protocol.lean`` — a fully computable Lean mirror of
``experiments/histogram_protocol.py`` (recursive color-profile enumeration,
state-by-state propagation, factorial stationary mass; NOT full permutation
enumeration).

This test runs the Lean driver via ``lake env lean --run`` and cross-checks
every emitted exact rational value against ``experiments.histogram_protocol``
(the actual production API).  Agreement of two independently written
evaluator implementations is the certification the semantic-acceptance
standard asks for: a statement about the noncomputable kernel alone does not
certify the executable evaluator.
"""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))
import histogram_protocol as hp  # noqa: E402  (production API under test)

DRIVER = ROOT / "dev" / "export_histogram_protocol.lean"


def _find_lake():
    found = shutil.which("lake")
    if found:
        return found
    fallback = Path.home() / ".elan" / "bin" / "lake"
    if fallback.exists():
        return str(fallback)
    return None


def _run_driver():
    lake = _find_lake()
    if lake is None:
        raise unittest.SkipTest(
            "lake not found on PATH or ~/.elan/bin; Lean toolchain required "
            "to cross-check the executable histogram evaluator")
    proc = subprocess.run(
        [lake, "env", "lean", "--run", str(DRIVER)],
        capture_output=True, text=True, cwd=str(ROOT), timeout=900)
    if proc.returncode != 0:
        raise AssertionError(
            "Lean histogram export driver failed (rc=%d):\n%s" %
            (proc.returncode, proc.stderr))
    return proc.stdout


def _reconstruct(p, c, flat):
    entries = [] if flat == "" else [int(x) for x in flat.split(",")]
    rows = [entries[i * c:(i + 1) * c] for i in range(p)]
    return tuple(tuple(r) for r in rows)


def _parse(output):
    cases = {}
    order = []
    current = None
    for line in output.strip().splitlines():
        if not line or line == "HISTOGRAM_PROTOCOL_EXPORT_V1":
            continue
        fields = line.split("|")
        tag = fields[0]
        if tag == "C":
            kind = fields[1]
            current = {"kind": kind, "dests": [], "stat": None}
            if kind == "transition":
                current.update(name=fields[2], i=int(fields[3]), j=int(fields[4]),
                               k=int(fields[5]), p=int(fields[6]), c=int(fields[7]),
                               flat=fields[8])
            elif kind == "propagate":
                current.update(name=fields[2], p=int(fields[3]), c=int(fields[4]),
                               flat=fields[5], nsteps=int(fields[6]),
                               flat_steps=fields[7])
            elif kind == "stationary":
                current.update(name=fields[2], p=int(fields[3]), c=int(fields[4]),
                               flat=fields[5])
            else:
                raise AssertionError("unknown case kind %r" % kind)
            cases[current["name"]] = current
            order.append(current["name"])
        elif tag == "D":
            current["dests"].append(
                (_reconstruct(int(fields[1]), int(fields[2]), fields[3]),
                 F(int(fields[4]), int(fields[5]))))
        elif tag == "S":
            current["stat"] = F(int(fields[1]), int(fields[2]))
        else:
            raise AssertionError("unknown line tag %r" % tag)
    return cases, order


class TestHistogramProtocolLean(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases, cls.order = _parse(_run_driver())

    def case(self, name):
        self.assertIn(name, self.cases,
                      "driver did not emit case %r (emitted: %s)" % (name, self.order))
        return self.cases[name]

    def check_transition(self, name):
        c = self.case(name)
        self.assertEqual(c["kind"], "transition")
        table = _reconstruct(c["p"], c["c"], c["flat"])
        expected = hp.transition_row(table, c["i"], c["j"], c["k"])
        got = dict(c["dests"])
        self.assertEqual(
            got, expected,
            "transition_row mismatch for %r: table=%s (i,j,k)=(%d,%d,%d)\n"
            "  lean=%s\n  python=%s" % (name, table, c["i"], c["j"], c["k"], got, expected))
        # sanity: the row is normalized (total mass 1)
        self.assertEqual(sum(got.values(), F(0)), F(1),
                         "transition row for %r is not normalized" % name)

    def test_two_pile_bl_specialization(self):
        self.check_transition("two_pile_bl")

    def test_three_pile_three_color(self):
        self.check_transition("three_pile")

    def test_k_zero_identity(self):
        self.check_transition("k0")

    def test_zero_categories(self):
        self.check_transition("zero_cat_k0")

    def test_zero_count_color_column(self):
        self.check_transition("zero_column")

    def test_repeated_destinations_merge(self):
        self.check_transition("repeated")
        # the repeated destination must carry the summed mass 1/2
        table = _reconstruct(2, 2, "1,1,1,1")
        got = dict(self.case("repeated")["dests"])
        self.assertEqual(got[table], F(1, 2))

    def test_propagate_empty_schedule(self):
        c = self.case("empty_sched")
        self.assertEqual(c["kind"], "propagate")
        table = _reconstruct(c["p"], c["c"], c["flat"])
        expected = hp.propagate({table: F(1)}, [])
        self.assertEqual(dict(c["dests"]), expected)

    def test_propagate_two_step(self):
        c = self.case("two_step")
        table = _reconstruct(c["p"], c["c"], c["flat"])
        steps = [tuple(int(x) for x in g.split(",")) for g in c["flat_steps"].split(";") if g]
        self.assertEqual(len(steps), c["nsteps"])
        expected = hp.propagate({table: F(1)}, steps)
        got = dict(c["dests"])
        self.assertEqual(got, expected)
        self.assertEqual(sum(got.values(), F(0)), F(1))

    def test_stationary_masses(self):
        for name, table_repr in (("stat_two_pile", (2, 3, "1,1,0,0,1,1")),
                                 ("stat_three_pile", (3, 3, "1,1,0,0,1,1,1,0,1"))):
            c = self.case(name)
            self.assertEqual(c["kind"], "stationary")
            table = _reconstruct(c["p"], c["c"], c["flat"])
            self.assertEqual(table, _reconstruct(*table_repr))
            expected = hp.stationary_mass(table)
            self.assertEqual(c["stat"], expected,
                             "stationary_mass mismatch for %r: lean=%s python=%s" %
                             (name, c["stat"], expected))

    def test_coverage_of_contract_cases(self):
        required = {"two_pile_bl", "three_pile", "k0", "zero_cat_k0", "zero_column",
                    "repeated", "empty_sched", "two_step", "stat_two_pile",
                    "stat_three_pile"}
        self.assertTrue(required.issubset(set(self.order)),
                        "missing required cases: %s" % (required - set(self.order)))


if __name__ == "__main__":
    unittest.main()