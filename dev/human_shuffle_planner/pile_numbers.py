#!/usr/bin/env python3
"""Numbers for the mixing rate of a deck dealt by a symmetric table (`Rates` in
Shufflemath/HumanTime/PilePlans.lean), printed as Lean definitions.

    python3 dev/human_shuffle_planner/pile_numbers.py 4:2x12+2x13 --routes 2 3 4 5
    python3 dev/human_shuffle_planner/pile_numbers.py 10:10x5 --routes 2 3 4 5 --top 3=1/331776
    python3 dev/human_shuffle_planner/pile_numbers.py 8:9x4+2x5 3:10x4+1x5 --low 109 --routes 2 3 4 5 --top 1=2525/1000000 2=7042/10000000 3=5371/100000000

8:9x4+2x5 stands for 8 piles that send 4 cards to 9 piles and 5 to 2 piles, 46 cards each.
Nothing here is trusted: Lean checks every number.
"""
import argparse
from fractions import Fraction as F
from math import comb, factorial, isqrt, log, prod


def times(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def traces(rows, sizes):
    """Exact trace of a round on J cards, less 1; `rows` has (number of piles, their row)."""
    piles, orders = [], 1
    for m, row in rows:
        poly, s = [1], sum(row)
        for t in row:
            poly = times(poly, [comb(t, k) ** 2 * factorial(k) for k in range(t + 1)])
        piles.append((m, [c * factorial(s - k) ** 2 for k, c in enumerate(poly)]))
        orders *= factorial(s) ** (2 * m)
    w, power = prod(sum(c) ** m for m, c in piles).bit_length(), 1
    for m, c in piles:
        power *= sum(x << (w * k) for k, x in enumerate(c)) ** m
    return {J: F(factorial(J) * (power >> (w * J) & (1 << w) - 1), orders) - 1 for J in sizes}


def gain(c, q):
    return (comb(c + q, q) ** 4 // (q + 1) ** 4).bit_length() - 1


def table(n, p, cap):
    """D[c][m]: quarter bits of the dimension that m cards give, at most c of them free."""
    cols = [[0] + [4095] * n]
    for c in range(1, cap + 1):
        new = cols[-1][:]
        for m in range(c, min(p * c, n) + 1):
            q = min(c, m - c)
            new[m] = min(new[m], gain(c, q) + new[m - c - q])
        cols.append(new)
    return cols


def overlap(n, J, k):
    return sum(F(comb(k, j) * comb(J - k, j), comb(n - k, j) ** 2) for j in range(min(k, J - k) + 1))


def lg(x):
    return (log(x.numerator) - log(x.denominator)) / log(10) if x > 0 else -1e9


def up(x, digits=4):
    """(m, e) with x <= m / 10^e and `digits` digits in m."""
    if x <= 0:
        return 0, 0
    e = max(0, digits - 1 - int(lg(x) // 1))
    return -(-x.numerator * 10 ** e // x.denominator), e


def val(me):
    return F(me[0], 10 ** me[1])


def show(name, kind, items, doc):
    lines, line = [], "   "
    for x in items:
        word = " " + str(x).replace("'", "") + ","
        if len(line + word) > 99:
            lines.append(line)
            line = "   "
        line += word
    lines.append(line)
    print(f"/-- {doc} -/\ndef {name} : List {kind} := [\n" + "\n".join(lines)[:-1] + "]\n")


def sizes(n):
    """Numbers of cards whose traces are used."""
    return sorted(set(range(1, min(n, 100) + 1)) | set(range(10, n + 1, 10)) | {n})


def distance(n, low, ev, rounded, ev_high, k, top=None):
    """Bound for the squared distance after `k` symmetric operators (`Rates`), times 4."""
    top = top or {}
    return sum(comb(n, j) * top.get(j, val(ev[j])) ** (k - 1) * val(ev[j]) for j in range(1, low + 1)) + val(ev_high) ** (k - 1) * val(rounded[n])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("rows", nargs="+")
    ap.add_argument("--routes", type=int, nargs="+", default=[3, 4])
    ap.add_argument("--low", type=int, help="last degree to sum individually")
    ap.add_argument("--top", nargs="+", default=[], help="K=X: squared eigenvalues for K cards are at most X (`Shrinks`)")
    a = ap.parse_args()
    rows = []
    for x in a.rows:
        m, row = x.split(":")
        rows.append((int(m), [int(t) for y in row.split("+") for t in [y.split("x")[1]] * int(y.split("x")[0])]))
    n, p = sum(m * sum(row) for m, row in rows), sum(m for m, _ in rows)
    top = {int(k): F(x) for k, x in (t.split("=") for t in a.top)}
    numbers(n, p, traces(rows, sizes(n)), a.routes, top=top, low=a.low)


def hook_base(p, cap):
    """Least integer b with p(p+1)…(p+cap-1) ≤ b^cap (Rates.hooks)."""
    if cap == 0:
        return 0
    target = prod(range(p, p + cap))
    lo, hi = p - 1, p + cap - 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** cap >= target:
            hi = mid
        else:
            lo = mid
    return hi


def high_degrees(n, p, low, rounded):
    """Try the hook bound immediately above low and at each subsequent multiple of ten.

    Each group below the cutoff uses one trace and the elementary overlap
    bound J-k+1. Above it the whole deck and the hook bound suffice.
    All comparisons use the rounded-up traces the kernel will see.
    """
    if not 0 <= low < n:
        raise ValueError("low must be nonnegative and less than the deck size")
    big = [j for j in rounded if j % 10 == 0 or j == n]
    mid = {}
    best = None
    worst = F(0)
    groups = range((low + 1) // 10, n // 10 + 1)
    for d in groups:
        start = max(10 * d, low + 1)
        cap = n - start
        b = hook_base(p, cap)
        tail = val(rounded[n]) * b ** n / factorial(n)
        candidate = max(worst, tail), cap, b
        if best is None or candidate < best:
            best = candidate
        if worst >= tail or d == n // 10:
            break  # no later cutoff can improve the running maximum
        ks = range(start, 10 * (d + 1))
        choices = [j for j in big if j >= ks[-1] and all(k * (j - k) <= (n - k) ** 2 for k in ks)]
        if not choices:
            break  # this group must already use the full-deck bound
        bound, mid[d] = min(
            (max(val(rounded[j]) * (j - k + 1) / comb(j, k) for k in ks), j) for j in choices)
        worst = max(worst, bound)
    high, cap, base = best
    via = {d: mid[d] if d < (n - cap) // 10 else n for d in groups}
    return up(high, 3), cap, base, via


def numbers(n, p, tr, routes, turn=1, source="pile_numbers.py", top=None, low=None):
    """Print the lists for the traces `tr` of `turn` routes in turn."""
    if low is None:
        # Sum at most 80 degrees by default. Raise --low when a shorter
        # routine needs a smaller tail, as in the 503-card example.
        low = min(n - 1, 10 * min(8, max(1, n // 50)) - 1)
    big = [j for j in tr if j % 10 == 0 or j == n]
    rounded = {j: up(t) for j, t in tr.items()}
    ev_high, cap, base, via = high_degrees(n, p, low, rounded)
    few = {}
    ev = [(0, 0)]
    for k in range(1, low + 1):
        bound, few[k] = min((val(rounded[j]) * overlap(n, j, k) / comb(j, k), j)
                            for j in [k] + big if j >= k and j in tr)
        ev.append(up(bound))
    used = sorted(set(few.values()) | set(via.values()) | {n})
    print(f"-- low = {low}, cap = {cap}, base = {base}\n")
    show("traces", "(ℕ × ℕ × ℕ)", [(j,) + rounded[j] for j in used],
         "Traces less 1 on `J` cards, rounded up, as `(J, m, e)` for `m / 10 ^ e`.")
    show("eigens", "(ℕ × ℕ)", ev, "Squared eigenvalues of clean statistics of `k` cards, rounded up.")
    show("viaLow", "ℕ", [0] + [few[k] for k in range(1, low + 1)],
         "Number of cards whose trace bounds `ev k`.")
    show("viaHigh", "ℕ", [via.get(d, 0) for d in range(n // 10 + 1)], "The same for `k` in the tens.")
    print(f"def evHigh : ℚ := {ev_high[0]} / 10 ^ {ev_high[1]}\n")
    print(f'/-- The mixing rate; the numbers are from `dev/human_shuffle_planner/{source}`. -/')
    print("def far : ℕ → ℚ")
    for R in routes:
        total = distance(n, low, ev, rounded, ev_high, R // turn, top)
        x = total * 10 ** 24 / 4
        far = F(isqrt(-(-x.numerator // x.denominator)) + 1, 10 ** 12)
        if far < 1:
            print(f"  | {R} => {up(far)[0]} / 10 ^ {up(far)[1]}")
    print("  | _ => 1")


if __name__ == "__main__":
    main()
