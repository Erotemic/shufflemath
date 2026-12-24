"""Mixing of the ideal route between p equal piles, without representation theory.

Floating point; a check of docs/planning/proof-strategies/2026-12-24-elementary-mixing.md,
not a certificate.  With squared norms, 4 TV^2 <= sum_k s_k c_k^(R-1) where
  c_k <= (T_J - 1) / r(J, k) for every J >= k, and c_k <= (1/pi) / dim(k),
  s_k <= min(C(N, k) (T_k - 1), 1/pi).
"""
import sys
from pathlib import Path
from math import exp, inf, lgamma, log
from fractions import Fraction as F

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from experiments.human_shuffle import plancherel as P

lc = lambda n, k: -inf if k < 0 or k > n else lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)


def log_sum(v):
    m = max(v)
    return m if m == -inf else m + log(sum(exp(x - m) for x in v))


def log_rank(N, J, k):
    """Dimensions spanned by copies of a clean statistic of k cards on the k-subsets of J."""
    return lc(J, k) - log_sum([lc(k, j) + lc(J - k, j) - 2 * lc(N - k, j)
                               for j in range(min(k, J - k, N - k) + 1)])


def log_dim(N, k):
    """The same after fixing k - q cards, for the best q."""
    return max(log_rank(N - k + q, N - k + q, q) for q in range(1, min(k, N - k) + 1))


def bounds(N, p, J_max):
    """[(log s_k, log c_k)] for k = 1, 2, ..."""
    s = N // p
    sizes, table = (s,) * p, P.full_table((s,) * p)
    top = (lgamma(N + 1) + sum(lgamma(m + 1) for r in table for m in r)
           - 2 * p * lgamma(s + 1))
    T = [P.flog(t - 1) if 1 < t < 10 ** 12 else P.flog(t) if t > 1 else -inf
         for t in P.trace_upper(sizes, table, J_max)]
    two = P.two_classes(table)
    exact = (P.h_exact(p, two[0], two[1], 6) if two
             else [1, P.h1_exact(sizes, table), P.h2_exact(sizes, table)])
    out = []
    for k in range(1, N - s + 1):
        c = min([T[J] - log_rank(N, J, k) for J in range(k, J_max + 1)] + [top - log_dim(N, k)])
        size = T[k] if k <= J_max else inf
        if k < len(exact):
            c, size = min(c, P.flog(exact[k])), P.flog(exact[k])
        out.append((min(lc(N, k) + size, top), c))
    return out


def tv(terms, R):
    return exp(log_sum([s + (R - 1) * c for s, c in terms]) / 2) / 2


def main():
    for N, p, J in ((100, 2, 50), (200, 2, 100), (200, 4, 120)):
        terms = bounds(N, p, J)
        print(f"N={N} p={p}:", ", ".join(f"R={R} TV<={tv(terms, R):.3g}" for R in (2, 3, 4)))


if __name__ == "__main__":
    main()
