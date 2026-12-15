"""H6 acceptance tests: timing-store rows -> estimate-provenance profiles."""
import os
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle.profile_input import (
    OPERATION_MAP, eligible_attempts, estimate_from_rows,
)
from experiments.timing_schema import TimingRecord


def rec(action, *, elapsed, completed=1, block=2, session="s1", success=True,
        n=50, technique="natural-table"):
    return TimingRecord(
        session_id=session, trial_index=1, block_order=block, action=action,
        technique=technique, deck_config_id="cfg", N=n,
        pile_sizes=[n] if action == "local" else [n // 2, n - n // 2],
        k=None if action in ("local", "setup", "finish") else 25,
        planned_count=completed, completed_count=completed,
        elapsed_s=elapsed, success=success, retry_count=0,
    )


def estimate(records, **kw):
    return estimate_from_rows(
        records, name="t", source_note="synthetic test rows",
        max_riffle_cards=50, max_storage_piles=6, **kw)


class TestEstimateFromRows(unittest.TestCase):
    def test_median_riffle_estimate_exact(self):
        rows = [rec("local", elapsed=6.0), rec("local", elapsed=7.0),
                rec("local", elapsed=5.0)]
        prof = estimate(rows)
        self.assertEqual(prof.costs_constant["riffle"], F(6))
        self.assertEqual(prof.provenance, "estimate")
        self.assertIn("timing source", prof.provenance_notes)

    def test_warmup_and_failures_excluded(self):
        rows = [
            rec("local", elapsed=100.0, block=1),          # warm-up block
            rec("local", elapsed=999.0, success=False),    # failed
            rec("local", elapsed=6.0),
        ]
        prof = estimate(rows)
        self.assertEqual(prof.costs_constant["riffle"], F(6))

    def test_block_totals_divide_by_completed_count(self):
        # One block timing 4 repetitions: per-attempt = 40/4 = 10.
        rows = [rec("local", elapsed=40.0, completed=4)]
        prof = estimate(rows)
        self.assertEqual(prof.costs_constant["riffle"], F(10))

    def test_round_up_to_sixtieth_tick(self):
        # 6.02 s = 301/50 per attempt -> next 1/60 tick is 362/60 = 181/30.
        rows = [rec("local", elapsed=6.02)]
        prof = estimate(rows)
        self.assertEqual(prof.costs_constant["riffle"], F(181, 30))

    def test_even_count_averages_middle_two(self):
        rows = [rec("local", elapsed=5.0), rec("local", elapsed=7.0)]
        prof = estimate(rows)
        self.assertEqual(prof.costs_constant["riffle"], F(6))

    def test_technique_filter(self):
        rows = [rec("local", elapsed=6.0, technique="natural-table"),
                rec("local", elapsed=30.0, technique="mash")]
        prof = estimate(rows, techniques=("natural-table",))
        self.assertEqual(prof.costs_constant["riffle"], F(6))
        prof2 = estimate(rows)  # pooled: max never undercharges -> F(30)?
        # median of {6, 30} = mean = 18
        self.assertEqual(prof2.costs_constant["riffle"], F(18))

    def test_unmapped_actions_never_invent_costs(self):
        rows = [rec("uniform_swap", elapsed=9.0), rec("protocol", elapsed=99.0)]
        with self.assertRaises(ValueError):
            estimate(rows)

    def test_mapping_table_shape(self):
        self.assertEqual(OPERATION_MAP["local"][0], "riffle")
        self.assertTrue(OPERATION_MAP["cut_resplit"][1])   # conservative
        self.assertTrue(OPERATION_MAP["block_swap"][1])
        self.assertNotIn("uniform_swap", OPERATION_MAP)
        self.assertNotIn("protocol", OPERATION_MAP)

    def test_missing_source_note_rejected(self):
        rows = [rec("local", elapsed=6.0)]
        with self.assertRaises(ValueError):
            estimate_from_rows(rows, name="t", source_note="  ",
                               max_riffle_cards=50, max_storage_piles=6)

    def test_eligible_attempts_helper(self):
        rows = [rec("local", elapsed=6.0), rec("local", elapsed=1.0, block=1)]
        out = eligible_attempts(rows)
        self.assertEqual(len(out), 1)
        self.assertEqual(out[0][1], F(6))

    def test_cli_roundtrip(self):
        import json
        import tempfile
        from experiments.timing_schema import render_tsv
        from experiments.human_shuffle_profile_from_timing import main
        rows = [
            rec("local", elapsed=8.0, block=1),   # warm-up: excluded
            rec("local", elapsed=6.0),
            rec("cut_resplit", elapsed=12.0),
            rec("setup", elapsed=20.0),
        ]
        with tempfile.TemporaryDirectory() as td:
            tsv = os.path.join(td, "rows.tsv")
            with open(tsv, "w") as fh:
                fh.write(render_tsv(rows))
            out = os.path.join(td, "profile.json")
            rc = main(["--rows", tsv, "--name", "cli-test",
                       "--source-note", "synthetic rows (test)",
                       "--max-riffle-cards", "50", "--max-storage-piles", "6",
                       "--out", out])
            self.assertEqual(rc, 0)
            from experiments.human_shuffle.profile import load_profile
            prof = load_profile(out)
        self.assertEqual(prof.provenance, "estimate")
        self.assertEqual(prof.costs_constant["riffle"], F(6))
        self.assertEqual(prof.costs_constant["cut"], F(12))
        self.assertEqual(prof.costs_constant["setup"], F(20))
        self.assertNotIn("finish", prof.costs_constant)  # no rows -> unusable

    def test_end_to_end_small_plan(self):
        # Riffle-only profile (cap=2, n=2): the exact oracle searches the
        # riffle-only grammar; 6 passes reach TV = 2^-7 = 1/128 <= 1/100.
        rows = [rec("local", elapsed=3.0, n=2)]
        prof = estimate(rows)
        from experiments.human_shuffle.planner import plan
        res = plan(prof, 2, F(1, 100), model="ideal")
        self.assertEqual(res.status, "OPTIMAL")
        self.assertEqual(res.incumbent_seconds, F(18))  # six 3-second riffles
        self.assertEqual(res.tv_upper, F(1, 128))


if __name__ == "__main__":
    unittest.main()