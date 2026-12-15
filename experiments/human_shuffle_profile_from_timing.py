#!/usr/bin/env python3
"""Build an estimate-provenance planner profile from timing-store rows (H6).

Reads a v1 timing-store TSV/CSV (``experiments/timing_schema.py``), applies
the declared action mapping and aggregation rules in
``experiments/human_shuffle/profile_input.py``, and writes a planner profile
JSON.  Physical-capability limits (riffle size, storage piles) are operator
declarations supplied here — the timing store does not record them.

Example:
  python3 experiments/human_shuffle_profile_from_timing.py \
      --rows experiments/fixtures/timing_study_v1.tsv \
      --name alice-2026 --source-note "fixtures/timing_study_v1.tsv, 6 sessions" \
      --max-riffle-cards 50 --max-storage-piles 6 \
      --technique natural-table --out examples/profiles/alice-2026.json
"""
from __future__ import annotations

import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle.profile_input import estimate_from_rows, write_profile
from experiments.timing_schema import load_csv, load_tsv


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--rows", required=True, help="timing-store TSV/CSV path")
    ap.add_argument("--name", required=True)
    ap.add_argument("--source-note", required=True,
                    help="citation of the timing source (never fabricated)")
    ap.add_argument("--max-riffle-cards", type=int, required=True)
    ap.add_argument("--max-storage-piles", type=int, required=True)
    ap.add_argument("--technique", action="append", default=None,
                    help="restrict to this technique (repeatable)")
    ap.add_argument("--out", default=None, help="output JSON (default stdout)")
    args = ap.parse_args(argv)

    loader = load_csv if args.rows.endswith(".csv") else load_tsv
    records = loader(args.rows)
    profile = estimate_from_rows(
        records, name=args.name, source_note=args.source_note,
        max_riffle_cards=args.max_riffle_cards,
        max_storage_piles=args.max_storage_piles,
        techniques=tuple(args.technique) if args.technique else None)

    if args.out:
        write_profile(profile, args.out)
        print(f"wrote {args.out}")
    else:
        import json
        print(json.dumps(profile.to_json(), indent=1))
    print(f"\nderived operations: {sorted(profile.costs_constant)}",
          file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())