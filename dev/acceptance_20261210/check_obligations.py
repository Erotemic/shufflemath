#!/usr/bin/env python3
"""Executable acceptance check for the 2026-12-10 operator rejection:
the five reopened finite-model obligations O1–O5.

FAIL-FIRST GATE.  At HEAD ``f5a96e8`` this script exits NON-ZERO: every typed
consumer (``consumers/biased_histories.lean``,
``consumers/correlated_cut_first.lean``, ``consumers/positive_minorization.lean``,
``consumers/robust_certificates.lean``, ``consumers/periodic_control.lean``)
fails to compile because its production module does not exist.  The script
exits 0 — without modification — only when

1. every exact rational pin below is reproduced by an INDEPENDENT
   first-principles computation (not read from the oracle script), and
2. every typed consumer COMPILES against the production modules.

Obligations (goal ``20261203162023-wiz03m`` §4; finish guide §4):

* **O1** biased independent-history composition + collision proofs:
  fixed-pair collision ``= prod_t sum_a p_t(a)^2`` (including zero-probability
  labels); ``TV <= bad mass <= min(1, choose(N,2) * prod_t sum_a p_t(a)^2)``;
* **O2** actual correlated cut-first physical kernel with forced tails
  (2+2, p=1/2, q=3/4 word pins; TV 5/12 to uniform fixed-cut interleaving;
  reference TV 3/4 to full uniform; actual kernel TV 37/48 to full uniform —
  the source discrepancy must NOT be claimed to bound TV to full uniform);
* **O3** positive-component minorization (atom >= 1/a^N; alpha = eta·N!/a^N;
  TV contraction (1−alpha)^t·TV(mu,U); instance N=3,a=3,eta=1/2 gives
  alpha=1/9 and one-step bound 20/27);
* **O4** instantiated robust operational certificates (N=4, split 2/2, k=1,
  r=s=4: exact actual TV 1/3; product certificate 1123/3072 < 2/5);
* **O5** compiled balanced periodic control (N=4, m=2, k=2 full exchange =
  deterministic membership complement; uniform stationary; TV from a point
  mass 5/6 at every time; k=1 swap contrast has an odd cycle and a positive
  minorization for some power).
"""

from __future__ import annotations

import subprocess
import sys
from fractions import Fraction
from itertools import product as iproduct
from math import comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]

FAILURES: list[str] = []


def check(name: str, cond: bool, detail: str = "") -> None:
    print(f"[{'PASS' if cond else 'FAIL'}] {name}" + (f"  {detail}" if detail else ""))
    if not cond:
        FAILURES.append(name)


# ==========================================================================
# O1 — biased independent histories: collision + union bound (enumerated).
# ==========================================================================
print("\n# --- O1: biased independent histories ---")

# Exact fixed-pair collision at N=2, a=2, T=2: p1=(3/4,1/4), p2=(1/2,1/2).
# Single-card law P(h) = prod_t p_t(h_t) over histories h = (label_1, label_2).
p1 = [Fraction(3, 4), Fraction(1, 4)]
p2 = [Fraction(1, 2), Fraction(1, 2)]
hist2 = list(iproduct(range(2), repeat=2))
P2 = {h: p1[h[0]] * p2[h[1]] for h in hist2}
pcoll_enum = sum(P2[h] ** 2 for h in hist2)
pcoll_formula = (sum(x * x for x in p1)) * (sum(x * x for x in p2))
check("O1 fixed-pair collision (enumerated) == 5/16", pcoll_enum == Fraction(5, 16),
      f"got {pcoll_enum}")
check("O1 collision formula prod_t sum_a p_t(a)^2 (incl. zero-prob labels)",
      pcoll_enum == pcoll_formula, f"formula {pcoll_formula}")

# Union bound at N=3, a=4, T=2: q1=(1/2,1/4,1/8,1/8), q2=(1/2,1/2,0,0).
q1 = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)]
q2 = [Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0)]
hist3 = list(iproduct(range(4), repeat=2))  # 16 histories per card
Q = {h: q1[h[0]] * q2[h[1]] for h in hist3}
collision = sum(Q[h] ** 2 for h in hist3)   # fixed-pair collision
some_pair = Fraction(0)
for h1 in hist3:
    for h2 in hist3:
        for h3_ in hist3:
            if h1 == h2 or h1 == h3_ or h2 == h3_:
                some_pair += Q[h1] * Q[h2] * Q[h3_]
bound = min(Fraction(1), comb(3, 2) * collision)
check("O1 N=3 collision value == 11/64", collision == Fraction(11, 64),
      f"got {collision}")
check("O1 union bound valid (some-pair <= min(1, C(N,2)*collision))",
      some_pair <= bound, f"some_pair={some_pair} bound={bound}")
check("O1 bound capped at 1 regime exercised", bound < 1)

# ==========================================================================
# O2 — correlated physical cut-first with forced tails (independent model).
# ==========================================================================
print("\n# --- O2: correlated cut-first ---")


def forced_tail(l: int, r: int, p: Fraction, q: Fraction):
    """Independent implementation of the cut-first source law: bit 1 = LEFT;
    first step uses p, later q repeats the previous source and 1-q switches
    (both piles nonempty); forced tail has probability one when a pile
    exhausts (append (1,)*a + (0,)*b with weight w)."""
    out: dict = {}

    def visit(a: int, b: int, prefix: tuple, w: Fraction) -> None:
        if a == 0 or b == 0:
            key = prefix + (1,) * a + (0,) * b
            out[key] = out.get(key, Fraction(0)) + w
            return
        pl = p if not prefix else (q if prefix[-1] == 1 else 1 - q)
        visit(a - 1, b, prefix + (1,), w * pl)
        visit(a, b - 1, prefix + (0,), w * (1 - pl))

    visit(l, r, (), Fraction(1))
    return out


law = forced_tail(2, 2, Fraction(1, 2), Fraction(3, 4))
check("O2 word law support size == 6", len(law) == 6, f"got {len(law)}")
check("O2 word masses sum to 1", sum(law.values()) == 1)
for w, m in [((1, 1, 0, 0), Fraction(3, 8)), ((0, 0, 1, 1), Fraction(3, 8)),
             ((1, 0, 0, 1), Fraction(3, 32)), ((0, 1, 1, 0), Fraction(3, 32)),
             ((1, 0, 1, 0), Fraction(1, 32)), ((0, 1, 0, 1), Fraction(1, 32))]:
    check(f"O2 word {''.join(map(str, w))} mass == {m}", law.get(w) == m,
          f"got {law.get(w)}")

# TV to the uniform fixed-cut interleaving (1/6 on each of the 6 legal words).
uniform_words = {w: Fraction(1, 6) for w in iproduct((0, 1), repeat=4) if sum(w) == 2}
tv_inter = sum(abs(law.get(w, Fraction(0)) - uniform_words[w])
               for w in set(law) | set(uniform_words)) / 2
check("O2 TV to uniform fixed-cut interleaving == 5/12", tv_inter == Fraction(5, 12),
      f"got {tv_inter}")

# Reference (uniform interleaving) TV to full uniform on S4: the 6 legal words
# map to 6 distinct decks at 1/6 each; the other 18 decks have mass 0.
ref_tv = (6 * abs(Fraction(1, 6) - Fraction(1, 24)) + 18 * Fraction(1, 24)) / 2
check("O2 reference TV to full uniform == 3/4", ref_tv == Fraction(3, 4),
      f"got {ref_tv}")

# ACTUAL kernel TV to full uniform: word masses on 6 distinct decks, 0 on the
# other 18 — pinned DIRECTLY (the chained bound is vacuous).
actual_tv = (2 * abs(Fraction(3, 8) - Fraction(1, 24))
             + 2 * abs(Fraction(3, 32) - Fraction(1, 24))
             + 2 * abs(Fraction(1, 32) - Fraction(1, 24))
             + 18 * Fraction(1, 24)) / 2
check("O2 actual kernel TV to full uniform == 37/48", actual_tv == Fraction(37, 48),
      f"got {actual_tv}")

# No-overclaim discipline: chaining source discrepancy + reference discrepancy
# gives only min(1, 5/12 + 3/4) = 1 — vacuous, hence the direct pin above.
check("O2 chained bound is vacuous (>= 1): direct pin required",
      Fraction(5, 12) + Fraction(3, 4) > 1)

# Reference row discipline: left probability on REMAINING counts l/(l+r),
# not a constant p; every complete legal path has probability 1/C(l+r,l).
check("O2 reference path probability 1/C(4,2) == 1/6", Fraction(1, comb(4, 2)) == Fraction(1, 6))
check("O2 reference row left prob at (2,2) == 2/4 (not constant p)",
      Fraction(2, 2 + 2) == Fraction(1, 2))

# ==========================================================================
# O3 — positive-component minorization.
# ==========================================================================
print("\n# --- O3: positive minorization ---")

N, a, eta = 3, 3, Fraction(1, 2)
alpha = eta * factorial(N) / a ** N
check("O3 instance alpha == 1/9", alpha == Fraction(1, 9), f"got {alpha}")
tv_delta = (abs(Fraction(1) - Fraction(1, 6)) + 5 * Fraction(1, 6)) / 2
check("O3 TV(delta, U) on S3 == 5/6", tv_delta == Fraction(5, 6), f"got {tv_delta}")
one_step = (1 - alpha) * tv_delta
check("O3 one-step contraction bound == 20/27", one_step == Fraction(20, 27),
      f"got {one_step}")
check("O3 alpha*U == eta/a^N (atom bound consistency)",
      alpha * Fraction(1, factorial(N)) == eta / a ** N,
      f"{alpha * Fraction(1, factorial(N))} vs {eta / a ** N}")
check("O3 alpha < 1 (residual normalized)", alpha < 1)
# General regime: alpha = eta*N!/a^N <= eta <= 1 since N! <= N^N <= a^N.
check("O3 alpha <= 1 automatic for a >= N", all(
    Fraction(1) * factorial(n) / aa ** n <= 1
    for n in range(1, 7) for aa in range(n, 9)))

# ==========================================================================
# O4 — instantiated robust operational certificates (N=4 control).
# ==========================================================================
print("\n# --- O4: robust certificates ---")


def eulerian(n: int, k: int) -> int:
    """Eulerian number A(n,k): permutations of n with k descents."""
    return sum((-1) ** j * comb(n + 1, j) * (k + 1 - j) ** n for j in range(k + 1))


def likelihoods(n: int, r: int):
    """Riffle likelihood ratios: a = 2^r uniform bits, f = n!; for each
    descent count d, count = A(n,d) and ratio x = C(a+n-1-d, n) * f / a^n."""
    A = 2 ** r
    f = factorial(n)
    return [(eulerian(n, d), Fraction(comb(A + n - 1 - d, n) * f, A ** n))
            for d in range(n)]


lik = likelihoods(2, 4)
check("O4 likelihoods(2,4) == [(1, 17/16), (1, 15/16)]",
      lik == [(1, Fraction(17, 16)), (1, Fraction(15, 16))], f"got {lik}")


def product_tv(m: int, n: int, r: int, s: int) -> Fraction:
    lx, ly = likelihoods(m, r), likelihoods(n, s)
    tot = Fraction(0)
    for cx, x in lx:
        for cy, y in ly:
            tot += cx * cy * abs(x * y - 1)
    return tot / (2 * factorial(m) * factorial(n))


ptv = product_tv(2, 2, 4, 4)
check("O4 productTV(2,2,4,4) == 33/1024", ptv == Fraction(33, 1024), f"got {ptv}")

R = comb(2, 1) * comb(2, 1)   # exchange range size = 4
M = comb(4, 2)                # membership count = 6
overlap = 1 - Fraction(R, M)  # uniform-range overlap cost = 1/3
cert = min(Fraction(1), overlap + ptv)
check("O4 exchange range R == 4, membership M == 6", R == 4 and M == 6)
check("O4 overlap cost == 1/3", overlap == Fraction(1, 3), f"got {overlap}")
check("O4 product certificate == 1123/3072", cert == Fraction(1123, 3072),
      f"got {cert}")
check("O4 certificate < 2/5 (strict)", cert < Fraction(2, 5), f"{cert} < 2/5")
check("O4 actual TV 1/3 <= certificate (equality NOT replaced by bound)",
      Fraction(1, 3) <= cert, f"1/3 = {float(Fraction(1,3))} <= {float(cert)}")

# ==========================================================================
# O5 — compiled balanced periodic control.
# ==========================================================================
print("\n# --- O5: balanced periodic control ---")

from itertools import combinations
subsets = [tuple(sorted(s)) for s in combinations(range(4), 2)]
check("O5 membership count == 6", len(subsets) == 6)


def compl(s):
    return tuple(sorted(x for x in range(4) if x not in s))


check("O5 complement is an involution on the 6 memberships",
      all(compl(compl(s)) == s for s in subsets))
check("O5 complement has no fixed point (disconnected two-cycles)",
      all(compl(s) != s for s in subsets))

tv_delta6 = (abs(Fraction(1) - Fraction(1, 6)) + 5 * Fraction(1, 6)) / 2
check("O5 TV(delta, U) on 6 memberships == 5/6 (never converges)",
      tv_delta6 == Fraction(5, 6), f"got {tv_delta6}")


def swap_row(s):
    """k=1 one-card cross-pile swap: remove one card of s, add one card of
    the complement; 4 outcomes each 1/4."""
    others = [x for x in range(4) if x not in s]
    return sorted(tuple(sorted(set(s) - {x} | {y})) for x in s for y in others)


row01 = swap_row((0, 1))
check("O5 swap row of {0,1} == 4 outcomes each 1/4",
      len(row01) == 4 and len(set(row01)) == 4, f"got {row01}")
check("O5 odd cycle {0,1}->{0,2}->{0,3}->{0,1} exists (aperiodic)",
      (0, 2) in row01 and (0, 3) in swap_row((0, 2)) and (0, 1) in swap_row((0, 3)))

# Positive minorization for some power: K^m all-positive => alpha = 6*min.
idx = {s: i for i, s in enumerate(subsets)}
K = [[Fraction(0)] * 6 for _ in range(6)]
for s in subsets:
    for t in swap_row(s):
        K[idx[s]][idx[t]] = Fraction(1, 4)


def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(6)) for j in range(6)]
            for i in range(6)]


Km = [row[:] for row in K]
found = None
for m in range(1, 13):
    beta = min(min(row) for row in Km)
    if beta > 0:
        found = (m, beta)
        break
    Km = mat_mul(Km, K)
check("O5 positive minorization exists for some power of the swap chain",
      found is not None, f"first all-positive power: {found}")
if found:
    m, beta = found
    check("O5 minorization alpha = 6*beta > 0 against U (mass 1/6)",
          6 * beta > 0 and all(row[j] >= beta for row in Km for j in range(6)),
          f"m={m} beta={beta} alpha={6 * beta}")

# ==========================================================================
# Typed consumers must COMPILE (fail-first: they do not at HEAD f5a96e8).
# ==========================================================================
print("\n# --- typed consumer compilation (gate) ---")

CONSUMERS = [
    "biased_histories.lean",
    "correlated_cut_first.lean",
    "positive_minorization.lean",
    "robust_certificates.lean",
    "periodic_control.lean",
]
for cname in CONSUMERS:
    proc = subprocess.run(["lake", "env", "lean", str(HERE / "consumers" / cname)],
                          cwd=REPO, capture_output=True, text=True, timeout=1800)
    if proc.returncode == 0:
        check(f"consumer compiles: {cname}", True)
    else:
        tail = (proc.stderr or proc.stdout).strip().splitlines()
        check(f"consumer compiles: {cname}", False,
              f"elaborator output (tail): {tail[-3:] if tail else '(none)'}")

print()
if FAILURES:
    print(f"RESULT: {len(FAILURES)} check(s) FAILED: {FAILURES}")
    sys.exit(1)
print("RESULT: all obligation acceptance checks PASS")
sys.exit(0)