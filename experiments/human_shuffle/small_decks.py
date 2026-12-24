"""Fast exact optimum for decks of at most 7 cards: the search of ``small_decks.c``.

The same grammar and stochastic model as :func:`.oracle.exact_min_time`, which stays the
independent reference.  Two things make it fast: C, and that renaming the cards changes
neither the distance to uniform nor any future, so laws are searched up to renaming.
Masses and the test TV <= eps are exact integers.  States are recognised by a hash (54 bits
and the table slot), so an exclusion is exact up to a hash collision; ``seed`` changes
the hash.  A witness is replayed here with the oracle's own riffle.
"""
from __future__ import annotations

import hashlib
import os
import platform
import shutil
import subprocess
from fractions import Fraction
from functools import lru_cache
from math import factorial, lcm
from pathlib import Path
from typing import NamedTuple, Optional, Tuple

from .oracle import _apply_pile_swap, _relabel_piles, _riffle_step, _tv_deviation
from .profile import HumanProfile

SOURCE = Path(__file__).with_name("small_decks.c")
MAX_N = 7


class Search(NamedTuple):
    cost: Optional[Fraction]    # of the cheapest script with TV <= eps; None if there is none
    path: Tuple                 # as in oracle.exact_min_time
    tv: Fraction                # of that script, else the least TV met within the budget
    nodes: int


@lru_cache(maxsize=None)
def _program() -> Optional[Path]:
    """The compiled search, or None without a C compiler."""
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if cc is None:
        return None
    key = hashlib.sha256(SOURCE.read_bytes() + platform.node().encode()).hexdigest()[:16]
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "shufflemath"
    out = cache / f"small_decks-{key}"
    if not out.exists():
        try:
            cache.mkdir(parents=True, exist_ok=True)
            part = out.with_suffix(f".{os.getpid()}")
            for extra in (["-fopenmp"], []):
                if subprocess.run([cc, "-O3", "-march=native", *extra, str(SOURCE), "-o", str(part)],
                                  capture_output=True).returncode == 0:
                    part.replace(out)
                    break
            else:
                return None
        except OSError:
            return None
    return out


def replay(path, n: int) -> Fraction:
    """Exact TV distance at the end of a script, which must leave one pile."""
    sizes, law = [n], (0, ((tuple(range(n)), 1),))
    for op, args in path:
        i = args[0]
        start = sum(sizes[:i])
        if op == "riffle":
            law = _riffle_step(law[1], law[0], start, sizes[i])
        elif op == "cut":
            sizes[i:i + 1] = [args[1], sizes[i] - args[1]]
        elif op == "stack":
            sizes[i:i + 2] = [sizes[i] + sizes[i + 1]]
        else:
            s, t = sizes[i:i + 2]
            law = _relabel_piles(law[1], law[0], lambda d: _apply_pile_swap(d, start, s, t))
            sizes[i:i + 2] = [t, s]
    if len(sizes) != 1:
        raise ValueError("the script does not end in one pile")
    M = factorial(n)
    return Fraction(_tv_deviation(law[1], law[0], M), 2 * M << law[0])


def search(profile: HumanProfile, n: int, eps: Fraction, below: Fraction, *,
           log2_table: Optional[int] = None, seed: int = 1) -> Optional[Search]:
    """Decide every script that costs less than ``below``.  None if not supported here."""
    program = _program()
    if not 2 <= n <= MAX_N or program is None or not (
            profile.has_cost("riffle") and profile.has_cost("cut") and profile.has_cost("stack")):
        return None
    R = range(1, n + 1)
    cap = min(n, profile.max_riffle_cards)
    zero = Fraction(0)
    move = profile.has_cost("move_chunk")
    rows = [[profile.cost("riffle", s=s) if 2 <= s <= cap else zero for s in R],
            *([profile.cost("cut", s=s, k=k) if k < s else zero for k in R] for s in R),
            *([profile.cost("stack", s=s, t=t) if s + t <= n else zero for t in R] for s in R),
            [profile.cost("move_chunk", s=s) if move and s < n else zero for s in R]]
    needed = ([rows[0][s - 1] for s in R if 2 <= s <= cap]
              + [rows[s][k - 1] for s in R for k in range(1, s)]
              + [rows[n + s][t - 1] for s in R for t in range(1, n - s + 1)]
              + (rows[-1][:n - 1] if move else []))
    unit = lcm(*(x.denominator for x in (*needed, below)))
    budget = int(below * unit) - 1
    if cap < 2 or min(needed) <= 0 or not 0 <= budget < 1024 or max(needed) * unit >= 1 << 20:
        return None
    if log2_table is None:
        passes = below / min(rows[0][1:cap])        # a table that is too small is only slower
        log2_table = 24 if n < 6 else 31 if passes > 9 else 28
    run = subprocess.run(
        [str(program), *map(str, (n, budget, eps.numerator, eps.denominator, cap, log2_table, seed))],
        input="\n".join(" ".join(str(int(x * unit)) for x in row) for row in rows),
        capture_output=True, text=True)
    if run.returncode:
        return None
    nodes, least, cost, *steps = [line.split() for line in run.stdout.splitlines()]
    path = tuple({"r": ("riffle", (i, 1)), "c": ("cut", (i, k)), "s": ("stack", (i,)),
                  "m": ("swap", (i,))}[op] for op, i, k in ((a, int(b), int(c)) for a, b, c in steps))
    if cost[1] == "-1":
        off = (int(least[1]) << 64) + int(least[2])
        return Search(None, (), Fraction(off, 2 * factorial(n) << int(least[3])), int(nodes[1]))
    tv = replay(path, n)
    if tv > eps:
        raise AssertionError("the C search and the replay disagree")
    return Search(Fraction(int(cost[1]), unit), path, tv, int(nodes[1]))
