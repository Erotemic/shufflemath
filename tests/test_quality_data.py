"""Tests for the optional quality-data interface (contract §5 bullet 3,
semantic-acceptance §6): validated words/runs/tails, missingness, normalized
fitted source model or supplied parameter intervals, uncertainty and
diagnostics, and robust analysis with no actual observations."""
import json
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from quality_data import (  # noqa: E402
    QualityDataError, QualityRecord, SuppliedInterval, FittedSourceModel,
    parse_record, parse_tsv, render_tsv, word_to_runs, collected_runs,
    fit_clumpiness, normalized_fit_check, implied_mean_run_length,
    missingness_report, robust_q_interval, worst_case_discrepancy, main,
)

HEADER = "record_id\tkind\tdeck_size\tpayload\tnotes\tsynthetic"


def row(rid, kind, payload, deck="4", notes="", synthetic="true"):
    return f"{rid}\t{kind}\t{deck}\t{payload}\t{notes}\t{synthetic}"


class TestParsing(unittest.TestCase):
    def test_valid_word_record(self):
        rec = parse_record(row("w1", "word", "0;1;1;0").split("\t"))
        self.assertEqual(rec.kind, "word")
        self.assertEqual(rec.payload, (0, 1, 1, 0))
        self.assertEqual(rec.deck_size, 4)
        self.assertTrue(rec.synthetic)
        self.assertTrue(rec.censored_tail)

    def test_valid_runs_record(self):
        rec = parse_record(row("r1", "runs", "2;3;1").split("\t"))
        self.assertEqual(rec.payload, (2, 3, 1))
        self.assertFalse(rec.censored_tail)

    def test_valid_tails_record_missing_deck(self):
        rec = parse_record("t1\ttails\t\t3;1\t\tyes".split("\t"))
        self.assertIsNone(rec.deck_size)
        self.assertTrue(rec.synthetic)

    def test_reject_empty_payload(self):
        with self.assertRaises(QualityDataError):
            parse_record(row("w1", "word", "").split("\t"))

    def test_reject_zero_run_length(self):
        with self.assertRaises(QualityDataError):
            parse_record(row("r1", "runs", "2;0;3").split("\t"))

    def test_reject_negative_run_length(self):
        with self.assertRaises(QualityDataError):
            parse_record(row("r1", "runs", "2;-1").split("\t"))

    def test_reject_bad_word_symbol(self):
        with self.assertRaises(QualityDataError):
            parse_record(row("w1", "word", "0;2;1").split("\t"))

    def test_reject_short_word(self):
        with self.assertRaises(QualityDataError):
            parse_record(row("w1", "word", "1").split("\t"))

    def test_reject_unknown_kind(self):
        with self.assertRaises(QualityDataError):
            parse_record(row("x1", "colors", "1;0").split("\t"))

    def test_reject_noninteger_payload(self):
        with self.assertRaises(QualityDataError):
            parse_record(row("w1", "word", "0;one;1").split("\t"))

    def test_reject_bad_deck_size(self):
        with self.assertRaises(QualityDataError):
            parse_record(row("w1", "word", "0;1", deck="1").split("\t"))

    def test_reject_wrong_column_count(self):
        with self.assertRaises(QualityDataError):
            parse_record(["w1", "word", "0;1"])

    def test_parse_tsv_header_and_duplicates(self):
        with self.assertRaises(QualityDataError):
            parse_tsv("bad\theader\nw1\tword\t4\t0;1\t\tyes\n")
        text = HEADER + "\n" + row("w1", "word", "0;1") + "\n" + \
            row("w1", "runs", "2")
        with self.assertRaises(QualityDataError):
            parse_tsv(text)

    def test_render_roundtrip(self):
        recs = [parse_record(row("w1", "word", "0;1;1").split("\t")),
                parse_record(row("r1", "runs", "3;1", deck="", synthetic="no")
                             .replace("\tno", "\tfalse").split("\t"))]
        text = render_tsv(recs)
        self.assertEqual(parse_tsv(text), recs)


class TestRunExtraction(unittest.TestCase):
    def test_word_to_runs(self):
        runs, censored = word_to_runs((0, 1, 1, 0, 0))
        self.assertEqual(runs, (1, 2, 2))
        self.assertTrue(censored)

    def test_collected_runs_mixed(self):
        recs = [parse_record(row("w1", "word", "1;1;0").split("\t")),
                parse_record(row("r1", "runs", "2").split("\t"))]
        runs, k, total = collected_runs(recs)
        self.assertEqual(runs, (2, 1, 2))
        self.assertEqual(k, 3)
        self.assertEqual(total, 5)

    def test_collected_runs_empty_raises(self):
        with self.assertRaises(QualityDataError):
            collected_runs([])


class TestFitting(unittest.TestCase):
    def _runs_rec(self, payload):
        return [parse_record(row("r1", "runs", payload).split("\t"))]

    def test_exact_mle(self):
        model = fit_clumpiness(self._runs_rec("2;3;1"))
        # q_hat = C/(C+S) = 3/(3+3) = 1/2 (complete runs 2;3;1:
        # C = 1+2+0 = 3 continuations, S = 3 terminations)
        self.assertEqual(model.q_hat, F(1, 2))
        self.assertEqual(model.n_runs, 3)
        self.assertEqual(model.total_length, 6)
        self.assertEqual(model.mean_run_length, F(2))
        self.assertFalse(model.censored_tail)

    def test_alternating_word_fits_q_zero(self):
        # boundary: anti-correlated source -> q_hat = 0
        recs = [parse_record(row("w1", "word", "0;1;0;1").split("\t"))]
        model = fit_clumpiness(recs)
        self.assertEqual(model.q_hat, F(0))
        self.assertTrue(model.censored_tail)

    def test_clumped_word(self):
        # A word contributes only its observed adjacent transitions: "1111"
        # has C=3 equal pairs, S=0 switches -> q_hat = 3/3 = 1 (endpoint).
        recs = [parse_record(row("w1", "word", "1;1;1;1").split("\t"))]
        model = fit_clumpiness(recs)
        self.assertEqual(model.q_hat, F(1))

    def test_combined_word_and_runs_no_boundary_transition(self):
        # Word "1111" (C=3, S=0) + complete runs 2;3;1 (C=3, S=3): no switch
        # is counted at the boundary between records -> q_hat = 6/9 = 2/3.
        recs = [parse_record(row("w1", "word", "1;1;1;1").split("\t")),
                parse_record(row("r1", "runs", "2;3;1").split("\t"))]
        model = fit_clumpiness(recs)
        self.assertEqual(model.q_hat, F(2, 3))
        self.assertEqual((model.continuations, model.terminations), (6, 3))

    def test_single_run_boundary(self):
        model = fit_clumpiness(self._runs_rec("1"))
        self.assertEqual(model.q_hat, F(0))
        model = fit_clumpiness(self._runs_rec("10"))
        self.assertEqual(model.q_hat, F(9, 10))

    def test_hat_in_unit_interval(self):
        model = fit_clumpiness(self._runs_rec("5;1;1;1;7"))
        # closed interval: the conditional MLE attains the endpoints q=0,1
        self.assertTrue(F(0) <= model.q_hat <= F(1))

    def test_default_band_is_full(self):
        model = fit_clumpiness(self._runs_rec("2;3"))
        self.assertEqual(model.band, SuppliedInterval(F(0), F(1)))

    def test_declared_band_narrowing(self):
        band = SuppliedInterval(F(1, 4), F(3, 4))
        model = fit_clumpiness(self._runs_rec("2;3"), band=band)
        self.assertEqual(model.band, band)

    def test_normalized_fit_check(self):
        self.assertTrue(normalized_fit_check(6, F(1, 2), F(1, 2)))
        self.assertTrue(normalized_fit_check(5, F(1, 3), F(0)))
        with self.assertRaises(QualityDataError):
            normalized_fit_check(4, F(3, 2), F(1, 2))
        with self.assertRaises(QualityDataError):
            normalized_fit_check(4, F(1, 2), F(-1, 2))

    def test_implied_mean_run_length(self):
        self.assertEqual(implied_mean_run_length(F(1, 2)), F(2))
        self.assertEqual(implied_mean_run_length(F(3, 4)), F(4))
        self.assertIsNone(implied_mean_run_length(F(1)))


class TestSuppliedInterval(unittest.TestCase):
    def test_valid(self):
        SuppliedInterval(F(1, 4), F(3, 4))

    def test_reject_inverted(self):
        with self.assertRaises(QualityDataError):
            SuppliedInterval(F(3, 4), F(1, 4))

    def test_reject_out_of_range(self):
        with self.assertRaises(QualityDataError):
            SuppliedInterval(F(-1, 4), F(1, 2))
        with self.assertRaises(QualityDataError):
            SuppliedInterval(F(0), F(5, 4))

    def test_reject_non_fraction(self):
        with self.assertRaises(QualityDataError):
            SuppliedInterval(0.1, 0.5)  # type: ignore[arg-type]


class TestMissingness(unittest.TestCase):
    def test_report_flags(self):
        recs = [
            parse_record(row("w1", "word", "0;1;1", deck="").split("\t")),
            parse_record(row("r1", "runs", "2;3").split("\t")),
        ]
        diag = missingness_report(recs)
        self.assertEqual(diag.n_records, 2)
        self.assertEqual(diag.missing_deck_size, ("w1",))
        self.assertEqual(diag.synthetic_records, ("w1", "r1"))
        self.assertEqual(diag.censored_word_records, ("w1",))
        text = diag.readiness()
        self.assertIn("deck_size missing", text)
        self.assertIn("censored", text)
        self.assertIn("synthetic", text)


class TestRobustAnalysis(unittest.TestCase):
    def test_no_data_declared_default(self):
        interval = robust_q_interval(None)
        self.assertEqual((interval.lo, interval.hi), (F(0), F(1)))
        self.assertEqual(interval.status, "declared_default")
        self.assertIsNone(interval.q_hat)

    def test_empty_records_declared_default(self):
        interval = robust_q_interval([])
        self.assertEqual(interval.status, "declared_default")

    def test_fitted_band_with_point(self):
        recs = [parse_record(row("r1", "runs", "2;3;1").split("\t"))]
        interval = robust_q_interval(recs)
        self.assertEqual(interval.status, "fitted_band")
        self.assertEqual(interval.q_hat, F(1, 2))
        self.assertEqual((interval.lo, interval.hi), (F(0), F(1)))

    def test_supplied_dominates(self):
        recs = [parse_record(row("r1", "runs", "2;3;1").split("\t"))]
        supplied = SuppliedInterval(F(1, 8), F(3, 8))
        interval = robust_q_interval(recs, supplied=supplied)
        self.assertEqual(interval.status, "supplied_interval")
        self.assertEqual((interval.lo, interval.hi), (F(1, 8), F(3, 8)))

    def test_worst_case_discrepancy_bounds(self):
        from clumped_sources import source_discrepancy
        interval = robust_q_interval(None)
        worst = worst_case_discrepancy(5, F(1, 2), interval)
        self.assertIsInstance(worst, F)
        tv_mid, _, _ = source_discrepancy(5, F(1, 2), F(1, 2))
        self.assertTrue(worst >= tv_mid)
        # worst case over [0,1] >= discrepancy at any interior q
        tv_q1, _, _ = source_discrepancy(5, F(1, 2), F(1))
        self.assertTrue(worst >= tv_q1)

    def test_worst_case_with_fit_includes_hat(self):
        recs = [parse_record(row("r1", "runs", "2;3;1").split("\t"))]
        interval = robust_q_interval(recs, band=SuppliedInterval(F(1, 4), F(3, 4)))
        worst = worst_case_discrepancy(5, F(1, 2), interval)
        self.assertTrue(worst >= F(0))

    def test_worst_case_rejects_bad_n(self):
        with self.assertRaises(QualityDataError):
            worst_case_discrepancy(0, F(1, 2), robust_q_interval(None))
        with self.assertRaises(QualityDataError):
            worst_case_discrepancy(5, F(1, 2), robust_q_interval(None),
                                   grid_points=1)


class TestCLI(unittest.TestCase):
    def test_cli_fitted_synthetic_labeled(self):
        with tempfile.TemporaryDirectory() as td:
            tsv = Path(td) / "q.tsv"
            tsv.write_text(HEADER + "\n" + row("r1", "runs", "2;3;1") + "\n")
            out = Path(td) / "report.json"
            rc = main(["--records", str(tsv), "--n", "5", "--p", "1/2",
                       "--report-path", str(out)])
            self.assertEqual(rc, 0)
            report = json.loads(out.read_text())
            self.assertEqual(report["robust_interval"]["status"], "fitted_band")
            self.assertEqual(report["fitted_model"]["q_hat"], "1/2")
            self.assertEqual(report["missingness"]["synthetic_records"], ["r1"])
            self.assertIn("synthetic", report["note"])

    def test_cli_no_data_robust(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "report.json"
            rc = main(["--n", "5", "--report-path", str(out)])
            self.assertEqual(rc, 0)
            report = json.loads(out.read_text())
            self.assertEqual(report["robust_interval"]["status"],
                             "declared_default")
            self.assertIsNone(report["fitted_model"])
            self.assertIn("no observations", report["readiness"])
            # a real worst-case number was still computed
            self.assertNotEqual(report["worst_case_discrepancy"], "0")

    def test_cli_supplied_interval(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "report.json"
            rc = main(["--supplied", "1/4", "3/4", "--report-path", str(out)])
            self.assertEqual(rc, 0)
            report = json.loads(out.read_text())
            self.assertEqual(report["robust_interval"]["status"],
                             "supplied_interval")
            self.assertEqual(report["robust_interval"]["lo"], "1/4")
            self.assertEqual(report["robust_interval"]["hi"], "3/4")


if __name__ == "__main__":
    unittest.main()
