"""Test recorded riffle packets by replay or with independent held-out runs."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from math import floor
from pathlib import Path
from typing import Iterable, Sequence, Tuple

from ..quality_data import QualityRecord, fit_clumpiness, parse_tsv, word_to_runs
from .holdout import held_out
from .tv import riffle_positions, word_positions


def _packet_orders(records: Sequence[QualityRecord]):
    if not records or len({r.synthetic for r in records}) != 1:
        raise ValueError("provide one dataset without mixing synthetic and observed rows")
    n = records[0].deck_size
    if not n or any(r.kind != "word" or r.deck_size != n or len(r.payload) != n for r in records):
        raise ValueError("need complete binary source words for one declared pile size")
    return (word_positions(r.payload) for r in records)


def packet_law(records: Sequence[QualityRecord]) -> Counter:
    """Integer frequencies of forward permutations, retaining cut and packet dependence."""
    return Counter(_packet_orders(records))


def run_orders(records: Sequence[QualityRecord], passes: int):
    """Compose successive complete words, restarting labels for each run."""
    if passes <= 0 or len(records) % passes:
        raise ValueError("need a positive pass count and complete runs with no leftover rows")
    steps = _packet_orders(records)
    if len({r.record_id for r in records}) != len(records):
        raise ValueError("each pass needs its own record ID")
    n = records[0].deck_size
    orders = []
    for _ in range(len(records)//passes):
        deck = tuple(range(n))
        for _ in range(passes):
            deck = riffle_positions(deck, 0, n, next(steps))
        orders.append(deck)
    return orders


def tagged_tv(law: Counter, tag: int, passes: int) -> Fraction:
    """Exact TV of one named card's position after iid local permutations.

    The input is a histogram of permutations in output-to-input convention.
    Integer propagation avoids rounding; the denominator is total**passes.
    """
    if not law or passes < 0:
        raise ValueError("need a nonempty law and a nonnegative pass count")
    n = len(next(iter(law)))
    if not 0 <= tag < n:
        raise ValueError("tag outside pile")
    rows = [Counter() for _ in range(n)]
    for order, weight in law.items():
        if sorted(order) != list(range(n)) or not isinstance(weight, int) or weight < 1:
            raise ValueError("need permutations of a common size with positive integer weights")
        for out, card in enumerate(order):
            rows[card][out] += weight
    counts = [int(i == tag) for i in range(n)]
    for _ in range(passes):
        moved = [0] * n
        for row, c in zip(rows, counts):
            if c:
                for out, weight in row.items():
                    moved[out] += weight * c
        counts = moved
    total = sum(counts)
    return Fraction(sum(abs(n * c - total) for c in counts), 2 * n * total)


def packet_obstruction(law: Counter, tags: Iterable[int], passes: int,
                       radius: Fraction = Fraction(0)) -> Tuple[int, Fraction]:
    """Conditional lower bound for the full order when each pass is within radius TV.

    The premise must hold at every history. The radius is an assumption,
    never estimated from the training records.
    """
    if not 0 <= radius <= 1:
        raise ValueError("radius must be in [0, 1]")
    distance, tag = max((tagged_tv(law, i, passes), i) for i in tags)
    return tag, max(Fraction(0), distance - (1 - (1 - Fraction(radius)) ** passes))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tsv", type=Path, help="quality_data TSV, one complete source word per riffle")
    parser.add_argument("--passes", type=int, required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--radius", type=Fraction, default=Fraction(0),
                      help="assumed conditional per-pass TV error from independent replay")
    mode.add_argument("--holdout-runs", type=int,
                      help="reserve the last R independent whole runs for a single validation test")
    parser.add_argument("--alpha", type=Fraction, help="holdout error probability, default 1/20")
    args = parser.parse_args()
    try:
        records = parse_tsv(args.tsv.read_text())
        if args.holdout_runs is not None:
            orders = run_orders(records, args.passes)
            result = held_out(orders, args.holdout_runs,
                              args.alpha if args.alpha is not None else Fraction(1, 20))
            print("Synthetic fixture." if records[0].synthetic else "Input records without a synthetic flag.")
            print(f"{len(orders)-result.runs} pilot runs. Each run uses {args.passes} passes "
                  f"on {len(orders[0])} cards.")
            print(f"Pilot event: {result.event.describe()}.")
            print(f"Uniform probability {result.event.uniform}. Held-out hits {result.hits}/{result.runs}.")
            print(f"One-sided full-order TV lower confidence bound "
                  f"{floor(result.lower * 10**6)/10**6:.6f} at confidence {1-result.alpha}.")
            print("Requires fresh independent runs with the same law, a preselected split and one test. "
                  "A small bound cannot certify a shuffle.")
            return
        if args.alpha is not None:
            parser.error("--alpha requires --holdout-runs")
        law = packet_law(records)
        n = records[0].deck_size
        tags = sorted({0, n // 2, n - 1})
        tag, low = packet_obstruction(law, tags, args.passes, args.radius)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    runs = [word_to_runs(r.payload)[0] for r in records]
    cuts = Counter(r.payload.count(0) for r in records)
    print("Synthetic fixture." if records[0].synthetic else "Input records without a synthetic flag.")
    print(f"{len(records)} passes of {n} cards. {len(law)} different permutations.")
    print(f"Cut sizes and counts {dict(sorted(cuts.items()))}")
    print(f"Packet lengths and counts {dict(sorted(Counter(x for row in runs for x in row).items()))}")
    print(f"Final packet lengths and counts {dict(sorted(Counter(row[-1] for row in runs).items()))}")
    print(f"Observed stay fraction {fit_clumpiness(records).q_hat}, including forced endings.")
    print(f"Independent replay with assumed conditional TV radius {args.radius} per pass.")
    print(f"After {args.passes} passes full TV is at least {floor(low * 10**6)/10**6:.6f} "
          f"by the card starting at position {tag + 1}.")
    print("Conditional model only. A small lower bound cannot certify a shuffle.")


if __name__ == "__main__":
    main()
