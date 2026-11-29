"""Independent exact tests for the inverse stable-sort prefix projection.

Not Lean proofs. No enumeration of large permutation or label spaces.
Run from the repository root with Python 3. The existing reference evaluator
supplies exact full-order TV; the new boundary-count and coupling tests use
explicit small decks and independent exact counting.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '2026-11-28-literature'))
from check_new_math import local_tv, pair_tv  # existing independent scalar evaluator


def prefix(w, k, priority=None):
    if priority is None:
        priority = range(len(w))
    return frozenset(sorted(range(len(w)), key=lambda i: (w[i], priority[i]))[:k])


def boundary(w, k):
    p = sorted(range(len(w)), key=lambda i: (w[i], i))
    return p[k-1], p[k]


def projected_bound(n, a, k=None):
    if n <= 1 or k in (0, n):
        return F(0)
    # Half the boundary-tie probability plus half the triple-tie probability.
    return min(F(1), F(n, 4*a) + F(comb(n, 3), 2*a*a))


def test_small():
    ties = injections = couplings = laws = 0
    for n in range(2, 6):
        ps = tuple(permutations(range(n)))
        for a in range(1, 5):
            ws = tuple(product(range(a), repeat=n))
            for k in range(1, n):
                seen = set()
                mismatches = 0
                actual = Counter()
                uniform_tie = Counter()
                tie_count = triple_count = 0
                for w in ws:
                    S = prefix(w, k)
                    actual[S] += 1
                    x, y = boundary(w, k)
                    tied = w[x] == w[y]
                    if tied:
                        tie_count += 1
                        for i in (x, y):
                            rest = w[:i] + w[i+1:]
                            code = (i, rest)
                            # Both deleted positions have a surviving equal label
                            # at zero-based order-statistic index k-1.
                            recovered = sorted(rest)[k-1]
                            assert recovered == w[i]
                            assert code not in seen
                            seen.add(code)
                            injections += 1
                    triple = any(v >= 3 for v in Counter(w).values())
                    triple_count += triple
                    bad = 0
                    for u in ps:
                        T = prefix(w, k, u)
                        uniform_tie[T] += 1
                        bad += S != T
                    if not tied:
                        assert bad == 0
                    if tied and not triple:
                        assert 2 * bad == len(ps)
                    mismatches += bad
                    couplings += len(ps)
                assert len(seen) == 2*tie_count <= n*a**(n-1)
                assert F(triple_count, len(ws)) <= F(comb(n,3), a*a)
                assert len(uniform_tie) == comb(n,k)
                assert all(F(v,len(ws)*len(ps)) == F(1,comb(n,k)) for v in uniform_tie.values())
                tv = sum(abs(F(actual[S],len(ws))-F(1,comb(n,k))) for S in uniform_tie)/2
                mismatch = F(mismatches,len(ws)*len(ps))
                assert tv <= mismatch <= F(tie_count+triple_count,2*len(ws))
                assert mismatch <= projected_bound(n,a,k)
                ties += tie_count
                laws += 1
    print(f'Small decks: {laws} projected laws, {ties} boundary-tied words, {injections} injective encodings, {couplings} coupling samples')


def best_phase(m, n, limit, epsilon, projected):
    """Return best feasible error and split at each total <= limit.

    Skip only when both candidate sufficient bounds are >= epsilon. For the
    full-order TV candidate, marginal TV is a valid lower bound by projection.
    This is a lower bound on the *certificate*, not on an arbitrary protocol.
    """
    out = {}
    L = [local_tv(m, 2**r) for r in range(limit+1)]
    R = [local_tv(n, 2**s) for s in range(limit+1)]
    for t in range(limit+1):
        candidates = []
        for r in range(t+1):
            s = t-r
            proj = projected_bound(m,2**r) + projected_bound(n,2**s) if projected else F(1)
            full_possible = max(L[r],R[s]) < epsilon
            if not full_possible and proj >= epsilon:
                continue
            # If full >= epsilon and projected < epsilon, projected wins.
            e = min(proj, pair_tv(m,n,r,s)) if full_possible else proj
            if e < epsilon:
                candidates.append((e,r,s))
        if candidates:
            out[t] = min(candidates)
    return out


def search_one_cut(m=50, n=49, limit=68, eps=F(1,1000)):
    """One independent Fisher-Yates-size block cut; inverse local shuffles.

    Equal unit local-riffle cost, fixed cut/sample overhead excluded because
    common across all candidates in this family. Exact product TV for the
    terminal phase. Pre-phase uses min(full product TV, sum of the new uniform
    prefix/suffix bounds); bound uniform over k, including endpoint sizes.
    No claim that either certificate equals actual full protocol TV.
    """
    post = best_phase(m,n,limit,eps,False)
    for projected in (False, True):
        pre = best_phase(m,n,limit,eps,projected)
        feasible=[]
        for t,(p,r,s) in pre.items():
            for u,(q,v,w) in post.items():
                if t+u <= limit and p+q < eps:
                    feasible.append((t+u,p+q,r,s,v,w))
        assert feasible
        best=min(feasible)
        total,budget,r,s,v,w=best
        assert total == (66 if projected else 68), best
        print(f'{"Projected" if projected else "Full-order"} pre-bound: minimum certified {total} riffles, pre {r}+{s}, post {v}+{w}, budget {float(budget):.12g}')
        print(f'  exact rational budget: {budget.numerator}/{budget.denominator}')
    # Simple balanced projected witness: no search is needed for its proof.
    e = projected_bound(m,2**16)+projected_bound(n,2**16)+pair_tv(m,n,17,17)
    assert e < eps
    print(f'Balanced 66-riffle witness: pre 16+16, post 17+17; {float(e):.12g}')


if __name__ == '__main__':
    test_small()
    search_one_cut()
