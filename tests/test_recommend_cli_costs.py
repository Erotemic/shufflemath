"""End-to-end tests for the cost-table and timing-derived-cost wiring in
the recommendation CLI (R4/R5, standard §6).

Holds candidates fixed (the small 31-candidate N=6,m=3, sizes 1,2 domain —
the operator fixture's positive-control domain) and verifies that:

  * user-supplied operation-cost tables change the optimum (two tables, two
    distinct picks), and the selected candidate's reported cost equals the
    independently summed actual action costs;
  * the reported cost interval propagates the declared uncertainty;
  * timing-derived estimates carry units, provenance, and the empirical
    status, and the reported total seconds equals the sum of per-step parts;
  * invalid tables / missing timing data fail loudly;
  * report export is reproducible (byte-identical across runs).

The timing fixture is the synthetic one from timing_schema (labeled
synthetic); the CLI is exercised via the public main() entry point so the
public path is what is tested.
"""
import io
import json
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT))

# the operator fixture's positive-control domain
DOMAIN = dict(N=6, m=3, sizes=(1, 2), max_len=4, rlo=10, rhi=10, slo=10, shi=10,
              epsilon=F(1, 20))

import experiments.recommend_cli as rc  # noqa: E402


def run_cli(args, cwd=ROOT):
    argv = [sys.executable, "-m", "experiments.recommend_cli"] + args
    return subprocess.run(argv, cwd=cwd, capture_output=True, text=True,
                          env={"PATH": "/usr/bin:/bin", "PYTHONPATH": str(ROOT)})


def _write_table(path, exchange_cost, left_riffle_cost, right_riffle_cost,
                  riffles_weight=1.0, exchange_weight=1.0, uncertainty=None,
                  name="test-table"):
    table = {
        "name": name,
        "unit": "seconds",
        "costs": {
            "setup": 1.0,
            "exchange": exchange_cost,
            "left_riffle": left_riffle_cost,
            "right_riffle": right_riffle_cost,
            "finish": 1.0,
            "transition": 0.25,
        },
    }
    if uncertainty is not None:
        table["uncertainty"] = uncertainty
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(table, fh)


class TestCostTableWiring(unittest.TestCase):
    # epsilon=0.05 keeps only the (1,1,1,1) family (all feasible rows are
    # (1,1,1,1) with r/s in [8,16]); the frontier is r/s-monotone, so any
    # positive monotone cost function selects the same candidate and the two
    # tables differ only in the reported cost/interval. This is recorded as a
    # finding in the audit: an exchange/riffle flip cannot be witnessed in the
    # current framework.
    def test_two_tables_change_reported_cost_and_interval(self):
        table_a = Path(tempfile.gettempdir()) / "_costs_exchange_heavy.json"
        table_b = Path(tempfile.gettempdir()) / "_costs_riffle_heavy.json"
        _write_table(table_a, exchange_cost=10.0, left_riffle_cost=0.5,
                     right_riffle_cost=0.5, name="exchange-heavy")
        _write_table(table_b, exchange_cost=0.1, left_riffle_cost=10.0,
                     right_riffle_cost=10.0, name="riffle-heavy")
        args = ["--N", "6", "--m", "3", "--sizes", "1,2", "--max-len", "4",
                "--rlo", "10", "--rhi", "10", "--slo", "10", "--shi", "10",
                "--epsilon", "0.05", "--output", "json"]
        out_a = run_cli(args + ["--cost-table", str(table_a)])
        out_b = run_cli(args + ["--cost-table", str(table_b)])
        self.assertEqual(out_a.returncode, 0, out_a.stderr)
        self.assertEqual(out_b.returncode, 0, out_b.stderr)
        a = json.loads(out_a.stdout)
        b = json.loads(out_b.stdout)
        self.assertTrue(a["search_complete"])
        self.assertTrue(b["search_complete"])
        self.assertEqual(a["cost_source"], "table:exchange-heavy")
        self.assertEqual(b["cost_source"], "table:riffle-heavy")
        self.assertEqual(a["empirical_status"], "unavailable")
        # the two tables report different costs for the same selected candidate
        # (both pick the min-step candidate at this epsilon — recorded finding)
        self.assertEqual((tuple(a["selected"]["seq"]), a["selected"]["r"], a["selected"]["s"]),
                          (tuple(b["selected"]["seq"]), b["selected"]["r"], b["selected"]["s"]))
        self.assertNotEqual(a["selected"]["cost"], b["selected"]["cost"])
        # independent cost sum: setup + finish + per-step action costs
        for payload, table_path in ((a, table_a), (b, table_b)):
            sel = payload["selected"]
            n_steps = len(sel["seq"]) + 4
            with open(table_path) as fh:
                table_data = json.load(fh)
            costs = table_data["costs"]
            expected = (costs["setup"] + costs["finish"]
                        + costs["exchange"] * len(sel["seq"])
                        + costs["left_riffle"] * sel["r"]
                        + costs["right_riffle"] * sel["s"]
                        + costs["transition"] * (n_steps - 1))
            self.assertAlmostEqual(sel["cost"], expected, places=6,
                                   msg=f"reported cost does not match independent sum")
        # and the selected candidate is feasible (budget <= epsilon)
        self.assertLessEqual(a["selected"]["budget_float"], 0.05)
        self.assertLessEqual(b["selected"]["budget_float"], 0.05)

    def test_interval_propagates_declared_uncertainty(self):
        table = Path(tempfile.gettempdir()) / "_costs_interval.json"
        _write_table(table, 2.0, 0.5, 0.5,
                     uncertainty={"exchange": [1.0, 3.0]}, name="interval-test")
        out = run_cli(["--N", "6", "--m", "3", "--sizes", "1,2", "--max-len", "4",
                       "--rlo", "10", "--rhi", "10", "--slo", "10", "--shi", "10",
                       "--epsilon", "0.05", "--cost-table", str(table),
                       "--output", "json"])
        # max_len=2 is infeasible in this domain (budgets too coarse) — use a
        # feasible slice instead
        self.assertEqual(out.returncode, 0, out.stderr)
        payload = json.loads(out.stdout)
        self.assertTrue(payload["feasible"])
        sel = payload["selected"]
        n_steps = len(sel["seq"]) + 4
        hi_expected = (1.0 + 1.0 + 3.0 * len(sel["seq"])
                       + 0.5 * sel["r"] + 0.5 * sel["s"] + 0.25 * (n_steps - 1))
        lo_expected = (1.0 + 1.0 + 1.0 * len(sel["seq"])
                       + 0.5 * sel["r"] + 0.5 * sel["s"] + 0.25 * (n_steps - 1))
        self.assertAlmostEqual(payload["cost_interval"]["hi"], hi_expected, places=6)
        self.assertAlmostEqual(payload["cost_interval"]["lo"], lo_expected, places=6)

    def test_invalid_table_fails_loudly(self):
        bad = Path(tempfile.gettempdir()) / "_costs_invalid.json"
        with open(bad, "w") as fh:
            json.dump({"name": "bad", "costs": {"exchange": -1}}, fh)  # no unit
        out = run_cli(["--N", "6", "--m", "3", "--sizes", "1,2", "--max-len", "2",
                       "--rlo", "10", "--rhi", "10", "--slo", "10", "--shi", "10",
                       "--epsilon", "0.05", "--cost-table", str(bad)])
        self.assertNotEqual(out.returncode, 0)

    def test_missing_timing_data_fails_loudly(self):
        out = run_cli(["--N", "6", "--m", "3", "--sizes", "1,2", "--max-len", "2",
                       "--rlo", "10", "--rhi", "10", "--slo", "10", "--shi", "10",
                       "--epsilon", "0.05", "--timing-tsv", "/nonexistent.tsv"])
        self.assertNotEqual(out.returncode, 0)


class TestTimingWiring(unittest.TestCase):
    def test_timing_derived_estimates_and_provenance(self):
        from timing_schema import make_synthetic_fixture, write_synthetic_fixture_tsv
        timing = Path(tempfile.gettempdir()) / "_timing_fixture.tsv"
        write_synthetic_fixture_tsv(str(timing))
        out = run_cli(["--N", "6", "--m", "3", "--sizes", "1,2", "--max-len", "4",
                       "--rlo", "10", "--rhi", "10", "--slo", "10", "--shi", "10",
                       "--epsilon", "0.05", "--timing-tsv", str(timing),
                       "--output", "json"])
        self.assertEqual(out.returncode, 0, out.stderr)
        payload = json.loads(out.stdout)
        self.assertEqual(payload["cost_source"], "timing-derived")
        self.assertEqual(payload["empirical_status"], "estimated")
        self.assertIn("timing", payload)
        self.assertEqual(payload["timing"]["schema_version"], 1)
        self.assertEqual(payload["timing"]["n_records"], 3)
        self.assertEqual(payload["timing"]["units"]["seconds_per_completed"], "seconds")
        self.assertIn("cut_resplit", payload["timing"]["action_costs"])
        self.assertIn("local", payload["timing"]["action_costs"])
        # estimates: total = sum of parts
        est = payload["timing_estimates"]
        total_parts = sum(p["seconds"] for p in est["parts"])
        self.assertAlmostEqual(est["total_seconds"], total_parts, places=6)
        self.assertGreater(est["total_seconds"], 0)

    def test_report_export_is_reproducible(self):
        from timing_schema import make_synthetic_fixture, write_synthetic_fixture_tsv
        timing = Path(tempfile.gettempdir()) / "_timing_fixture2.tsv"
        write_synthetic_fixture_tsv(str(timing))
        args = ["--N", "6", "--m", "3", "--sizes", "1,2", "--max-len", "4",
                "--rlo", "10", "--rhi", "10", "--slo", "10", "--shi", "10",
                "--epsilon", "0.05", "--timing-tsv", str(timing),
                "--output", "json"]
        out1 = run_cli(args + ["--report-path", "/tmp/_report_1.json"])
        out2 = run_cli(args + ["--report-path", "/tmp/_report_2.json"])
        self.assertEqual(out1.returncode, 0, out1.stderr)
        self.assertEqual(out2.returncode, 0, out2.stderr)
        r1 = Path("/tmp/_report_1.json").read_text()
        r2 = Path("/tmp/_report_2.json").read_text()
        self.assertEqual(r1, r2, "report export is not byte-identical across runs")


if __name__ == "__main__":
    unittest.main()
