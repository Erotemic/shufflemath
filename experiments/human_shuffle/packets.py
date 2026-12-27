"""Detect persistent card positions under independent replay of observed riffle packets."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from math import floor
from pathlib import Path
from typing import Iterable, Sequence, Tuple

from ..quality_data import QualityRecord, fit_clumpiness, parse_tsv, word_to_runs
from .tv import word_positions


def packet_law(records: Sequence[QualityRecord]) -> Counter:
    """Integer frequencies of forward permutations, retaining cut and packet dependence."""
    if not records or len({r.synthetic for r in records}) != 1:
        raise ValueError("provide one dataset without mixing synthetic and observed rows")
    n = records[0].deck_size
    if not n or any(r.kind != "word" or r.deck_size != n or len(r.payload) != n for r in records):
        raise ValueError("need complete binary source words for one declared pile size")
    return Counter(word_positions(r.payload) for r in records)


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
    parser.add_argument("--radius", type=Fraction, default=Fraction(0),
                        help="assumed conditional per-pass TV error from independent replay")
    args = parser.parse_args()
    try:
        records = parse_tsv(args.tsv.read_text())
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
