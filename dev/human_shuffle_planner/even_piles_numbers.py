#!/usr/bin/env python3
"""Numbers for the mixing rate of N cards in p piles of 50 (`Rates` in
Shufflemath/HumanTime/EvenPiles.lean), printed as Lean definitions.

    python3 dev/human_shuffle_planner/even_piles_numbers.py 1000 2x10 3x10 --routes 6 7

The row 2x10 3x10 says that a pile sends 2 cards to each of 10 piles and 3 to each of 10
others.  Nothing here is trusted: Lean checks every number.
"""
import argparse
from fractions import Fraction as F
from math import comb, factorial, isqrt, log, log2, log10

S = 50


def times(a, b):
    out = [0] * min(S + 1, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[:len(out) - i]):
            out[i + j] += x * y
    return out


def traces(n, p, row, sizes):
    """Exact trace of a round on J cards, less 1."""
    poly = [1]
    for t in row:
        poly = times(poly, [comb(t, k) ** 2 * factorial(k) for k in range(t + 1)])
    pile = [c * factorial(S - k) ** 2 for k, c in enumerate(poly)]
    w = (sum(pile) ** p).bit_length()
    power = sum(c << (w * k) for k, c in enumerate(pile)) ** p
    return {J: F(factorial(J) * (power >> (w * J) & (1 << w) - 1), factorial(S) ** (2 * p)) - 1
            for J in sizes}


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


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("n", type=int)
    ap.add_argument("row", nargs="+")
    ap.add_argument("--routes", type=int, nargs="+", default=[3, 4])
    a = ap.parse_args()
    n, p = a.n, a.n // S
    row = [int(t) for x in a.row for t in [x.split("x")[0]] * int(x.split("x")[1])]
    tr = traces(n, p, row, sorted(set(range(1, 101)) | set(range(10, n + 1, 10))))
    big = [J for J in tr if J % 10 == 0]
    L = {J: lg(t) for J, t in tr.items()}
    cap0 = n // 2 // 10 * 10
    D = table(n, p, cap0)

    def mid(d):
        ks = [k for k in range(10 * d, min(10 * d + 9, n) + 1) if k]
        return min([(max(L[J] + log10(J - k + 1) - log10(comb(J, k)) for k in ks), J) for J in big
                    if J >= ks[-1] and all(k * (J - k) <= (n - k) ** 2 for k in ks)], default=(999, 0))

    def top(d):
        ks = range(10 * d, min(10 * d + 9, n) + 1)
        return min((max(L[J] - D[n - k][J] / 4 * log10(2) for k in ks), J) for J in big if J >= ks[-1])

    mids = {d: mid(d) for d in range(n // 10 + 1)}
    tops = {d: top(d) for d in range((n - cap0) // 10, n // 10 + 1)}
    high, cap = min((max([mids[d][0] for d in range(8, (n - c) // 10)] +
                         [tops[d][0] for d in range((n - c) // 10, n // 10 + 1)]), c)
                    for c in range(10, cap0 + 1, 10))
    ev_high = up(F(10 ** 12) * F(10 ** (high + 40)) / 10 ** 52 * F(1001, 1000), 3)
    first = next(d for d in range(1, 9) if all(mids[e][0] <= high for e in range(d, 9)))
    low = 10 * first - 1
    few = {}
    for k in range(1, low + 1):
        few[k] = min((lg(tr[J] * overlap(n, J, k) / comb(J, k)), J) for J in [k] + big if J >= k)[1]
    via = {d: (mids[d] if 10 * d < n - cap else tops[d])[1] for d in range(first, n // 10 + 1)}
    used = sorted(set(range(1, low + 1)) | set(few.values()) | set(via.values()) | {n})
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
    for R in a.routes:
        total = sum(comb(n, k) * val(ev[k]) ** (R - 1) * val(rounded[k]) for k in range(1, low + 1)) \
            + val(ev_high) ** (R - 1) * val(rounded[n])
        x = total * 10 ** 24 / 4
        far = F(isqrt(-(-x.numerator // x.denominator)) + 1, 10 ** 12)
        print(f"  | {R} => {up(far)[0]} / 10 ^ {up(far)[1]}  -- {float(far):.3e}")


if __name__ == "__main__":
    main()
