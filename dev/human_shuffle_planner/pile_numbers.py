#!/usr/bin/env python3
"""Numbers for the mixing rate of a deck dealt by a symmetric table (`Rates` in
Shufflemath/HumanTime/PilePlans.lean), printed as Lean definitions.

    python3 dev/human_shuffle_planner/pile_numbers.py 20:10x2+10x3 --routes 6 7
    python3 dev/human_shuffle_planner/pile_numbers.py 8:9x4+2x5 3:10x4+1x5 --routes 3 4 5 --top 1=2525/1000000 2=7042/10000000

8:9x4+2x5 stands for 8 piles that send 4 cards to 9 piles and 5 to 2 piles, 46 cards each.
Nothing here is trusted: Lean checks every number.
"""
import argparse
from fractions import Fraction as F
from math import comb, exp, factorial, isqrt, lgamma, log, log10, prod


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


def lg_overlap(n, J, k):
    """log10 of the overlap, in floating point."""
    ch = lambda a, b: lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)
    x = [ch(k, j) + ch(J - k, j) - 2 * ch(n - k, j) for j in range(min(k, J - k) + 1)]
    return (max(x) + log(sum(exp(y - max(x)) for y in x))) / log(10)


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
    return sorted(set(range(1, 101)) | set(range(10, n + 1, 10)) | {n})


def distance(n, low, ev, rounded, ev_high, k, top={}):
    """Bound for the squared distance after `k` symmetric operators (`Rates`), times 4."""
    return sum(comb(n, j) * top.get(j, val(ev[j])) ** (k - 1) * val(ev[j]) for j in range(1, low + 1)) + val(ev_high) ** (k - 1) * val(rounded[n])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("rows", nargs="+")
    ap.add_argument("--routes", type=int, nargs="+", default=[3, 4])
    ap.add_argument("--top", nargs="+", default=[], help="K=X: squared eigenvalues for K cards are at most X (`Shrinks`)")
    a = ap.parse_args()
    rows = []
    for x in a.rows:
        m, row = x.split(":")
        rows.append((int(m), [int(t) for y in row.split("+") for t in [y.split("x")[1]] * int(y.split("x")[0])]))
    n, p = sum(m * sum(row) for m, row in rows), sum(m for m, _ in rows)
    top = {int(k): F(x) for k, x in (t.split("=") for t in a.top)}
    numbers(n, p, traces(rows, sizes(n)), a.routes, top=top)


def numbers(n, p, tr, routes, turn=1, source="pile_numbers.py", top={}):
    """Print the lists for the traces `tr` of `turn` routes in turn."""
    big = [J for J in tr if J % 10 == 0 or J == n]
    L = {J: lg(t) for J, t in tr.items()}
    cap0 = (n // 2 - n % 10) // 10 * 10 + n % 10
    D = table(n, p, cap0)

    def mid(d):
        ks = [k for k in range(10 * d, min(10 * d + 9, n) + 1) if k]
        return min((max(L[J] + lg_overlap(n, J, k) - log10(comb(J, k)) for k in ks), J) for J in big if J >= ks[-1])

    def rare(d):
        ks = range(10 * d, min(10 * d + 9, n) + 1)
        return min((max(L[J] - D[n - k][J] / 4 * log10(2) for k in ks), J) for J in big if J >= ks[-1])

    mids = {d: mid(d) for d in range(n // 10 + 1)}
    tops = {d: rare(d) for d in range((n - cap0) // 10, n // 10 + 1)}
    high, cap = min((max([mids[d][0] for d in range(8, (n - c) // 10)] +
                         [tops[d][0] for d in range((n - c) // 10, n // 10 + 1)]), c)
                    for c in range(10 + n % 10, cap0 + 1, 10))
    ev_high = up(F(10 ** 12) * F(10 ** (high + 40)) / 10 ** 52 * F(1001, 1000), 3)
    first = next(d for d in range(1, 9) if all(mids[e][0] <= high for e in range(d, max(9, (n - cap) // 10))))
    low = 10 * first - 1
    few = {}
    for k in range(1, low + 1):
        few[k] = min((lg(tr[J] * overlap(n, J, k) / comb(J, k)), J) for J in [k] + big if J >= k)[1]
    via = {d: (mids[d] if 10 * d < n - cap else tops[d])[1] for d in range(first, n // 10 + 1)}
    used = sorted(set(few.values()) | set(via.values()) | {n})
    rounded = {J: up(tr[J]) for J in used}
    ev = [(0, 0)] + [up(val(rounded[few[k]]) * overlap(n, few[k], k) / comb(few[k], k))
                     for k in range(1, low + 1)]
    want = {J: max(0, int(4 * (lg(val(rounded[J])) - lg(val(ev_high))) / log10(2)) + 1) for J in used}
    print(f"-- low = {low}, cap = {cap}, evHigh = 10^{lg(val(ev_high)):.2f}, trace = 10^{L[n]:.2f}, "
          f"cells = {sum(min(p * c, n) - c for c in range(1, cap + 1))}\n")
    show("traces", "(ℕ × ℕ × ℕ × ℕ)", [(J, want[J]) + rounded[J] for J in used],
         "Traces less 1 on `J` cards, rounded up, as `(J, want J, m, e)` for `m / 10 ^ e`.")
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
