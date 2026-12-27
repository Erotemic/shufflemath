#!/usr/bin/env python3
"""Compare the hook bound with a guess for the minimum Specht dimension.

Floating point only. Use the same trace estimates for low and middle degrees
in both runs. For high degrees the first run applies the row bound proved in
HookBound.lean separately at every degree. The second guesses that the shape
filling rows greedily minimizes dimension. This remains a heuristic. The Lean
certificates in PilePlans.lean use one hook bound for the whole tail.
This comparison omits the extra Shrinks estimates for up to three cards.
Estimates above 1 are inconclusive.

    python3 dev/human_shuffle_planner/true_dimensions.py
"""
from math import lgamma, log, log10

from pile_numbers import hook_base, lg, overlap, traces


def log_factorial(n):
    return lgamma(n + 1) / log(10)


def logdim(rows):
    """Base-ten logarithm of the Specht dimension for this particular shape."""
    shifted = [size + len(rows) - i - 1 for i, size in enumerate(rows)]
    differences = sum(log10(x - y) for i, x in enumerate(shifted) for y in shifted[i + 1:])
    return log_factorial(sum(rows)) + differences - sum(map(log_factorial, shifted))


def greedy_logdim(n, p, cap):
    """Dimension of one admissible shape. Its minimality is unproved."""
    full, last = divmod(n, cap)
    rows = [cap] * full + ([last] if last else [])
    if len(rows) > p:
        raise ValueError("no shape fits")
    return logdim(rows + [0] * (p - len(rows)))


def log_choose(n, k):
    return log_factorial(n) - log_factorial(k) - log_factorial(n - k)


def copies(n, k, trace):
    """Log bound using copies of a statistic on k cards, before using hooks."""
    bounds = []
    if k <= 60:
        for j in range(k, min(n, k + 350) + 1, 1 if k < 30 else 10):
            bounds.append(trace[j] + lg(overlap(n, j, k)) - log_choose(j, k))
    for j in range(k, n + 1):
        if k * (j - k) <= (n - k) ** 2:
            bounds.append(trace[j] + log10(j - k + 1) - log_choose(j, k))
    return min(bounds)


def study(rows, routes, n, p):
    trace = {j: lg(x) for j, x in traces(rows, range(1, n + 1)).items()}
    # A degree k needs room for all n cells in p rows of at most n-k cells.
    degrees = range(1, n - (n + p - 1) // p + 1)
    low = {k: copies(n, k, trace) for k in degrees}
    # Fair.trace_low bounds the trace on one clean subset by the same
    # copies estimate as Fair.eigen_low. There are n.choose(k) subsets.
    share = {k: min(log_choose(n, k) + low[k], trace[n]) for k in degrees}
    hooks = {k: log_factorial(n) - n * log10(hook_base(p, n - k)) for k in degrees}
    guess = {k: greedy_logdim(n, p, n - k) for k in degrees}
    print(f"{n} cards, {p} piles, log10 trace {trace[n]:.1f} (floating point)")
    for label, dims in [("row bound", hooks), ("greedy conjecture", guess)]:
        eigen = {k: min(0.0, low[k], trace[n] - dims[k]) for k in degrees}
        for r in routes:
            terms = {k: share[k] + (r - 1) * eigen[k] for k in degrees}
            worst = max(terms, key=terms.get)
            peak = terms[worst]
            total = sum(10 ** (x - peak) for x in terms.values())
            log_tv = (peak + log10(total / 4)) / 2
            print(f"  {label}, {r} routes, TV bound estimate 10^{log_tv:.2f}, worst degree {worst}")


if __name__ == "__main__":
    study([(20, [2] * 10 + [3] * 10)], (2, 3, 4, 5), 1000, 20)
    study([(8, [4] * 9 + [5, 5]), (3, [4] * 10 + [5])], (2, 3, 4), 503, 11)
    study([(10, [5] * 10)], (2, 3, 4), 500, 10)
    study([(4, [12, 12, 13, 13])], (1, 2, 3, 4), 200, 4)
