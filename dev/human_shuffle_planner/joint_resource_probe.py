"""Joint resource lower-bound probe: component confinement, handling costs
(2026-12-17).

Operator direction 3 (GPT feedback): scalar information bounds cap at the 228 s
support knapsack, but the knapsack is a *support-necessity* relaxation — it
prices every grammar action and finds the cheapest multiset reaching the
``(1-eps) N!`` support target, yet its optimal solution uses only riffles
(deterministic actions have support multiplier 1 and never bind).  The joint
resource question: what handling (cuts/stacks/moves/routes) is NECESSARY on
top of the riffle budget?

Mechanism verified here (the operator's hypergraph route, made concrete):

* The deterministic routing is a position map ``T`` (old position -> new
  position).  A riffle at macro ``k`` acts on the position block ``B`` of the
  then-current layout; pulled back through the routing maps, its ACTIVE SET in
  initial coordinates is ``rho_k^{-1}(B)`` — deterministic, because routing is
  deterministic even though the cards inside are random.
* Hypergraph of pulled-back active sets: positions linked when they co-occur
  in some active set.  Connected components ``C_1..C_k`` (sizes ``n_1..n_k``).
* CONFINEMENT: every riffle's card set is one active set, hence inside one
  component; routing moves whole chunks and never interleaves cards within a
  block.  So cards of different components never share a riffled block, and
  the deck law is confined: ``|supp| <= prod n_j!`` (fixed membership) and
  ``TV >= 1 - prod n_j! / N!`` forever.
* Earlier evidence this is real: the (3,3) block-swap plan's deck support
  saturated at exactly 36 = 3! * 3! (redistribution probe, 2026-12-17).

This probe verifies the mechanism by exact deck-law enumeration on small
plans, prices the handling of each routing table, and states what the joint
bound would need to improve the certified 228 s.

Run: python3 dev/human_shuffle_planner/joint_resource_probe.py
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from math import factorial

sys.path.insert(0, "/home/joncrall/code/shufflemath")
sys.path.insert(0, "/home/joncrall/code/shufflemath/dev/human_shuffle_planner")
from redistribution_info_probe import (  # noqa: E402
    apply_macro, route_perm, spans_of, tv_to_uniform, _noise_combos,
)
from reference import forward_noise  # noqa: E402

REPO = "/home/joncrall/code/shufflemath"


# ------------------------------------------------------- active-set machinery
def size_preserving(sizes, table):
    """Can `table` be re-applied verbatim macro after macro?  A route sends
    column-sum-many cards to each destination, so the next layout has sizes =
    column sums; the same table is legal again only when the column sums equal
    the row sums (= current sizes).  Otherwise the table is a ONE-SHOT route
    inside a size-changing schedule (confinement still applies, but the
    connectivity question needs the whole schedule, not the fixed table)."""
    p = len(sizes)
    rows = tuple(sum(row) for row in table)
    cols = tuple(sum(table[i][j] for i in range(p)) for j in range(p))
    return rows == cols == tuple(sizes)


def active_sets(n, sizes, table, n_macros):
    """Pulled-back active sets: for each macro k and pile block, the set of
    INITIAL positions whose cards occupy that block during macro k.

    The pile sizes EVOLVE: a route sends column-sum-many cards to each
    destination, so macro k+1 riffles blocks of the new sizes.  The table must
    have row sums equal to the current sizes at every macro (else it is not a
    legal fixed-table protocol); sizes that are not preserved make the second
    application illegal, which the assertion catches.
    """
    out = []
    cur = list(range(n))  # cur[p] = initial position of the card at position p
    cur_sizes = tuple(sizes)
    p = len(cur_sizes)
    for k in range(n_macros):
        for i in range(p):
            assert sum(table[i]) == cur_sizes[i], (
                f"table row {i} sums to {sum(table[i])}, not {cur_sizes[i]}: "
                f"fixed-table protocol invalid at macro {k}")
        spans = spans_of(cur_sizes)
        # cards currently in block `span` started at positions cur[p] for p in span
        for span in spans:
            out.append(tuple(sorted(cur[p] for p in span)))
        # advance: apply the route position map (sizes = current layout)
        T = route_perm(n, cur_sizes, table)
        nxt = [0] * n
        for p_ in range(n):
            nxt[T[p_]] = cur[p_]
        cur = nxt
        cur_sizes = tuple(sum(table[i][j] for i in range(p)) for j in range(p))
    return out


def components(n, sets):
    """Connected components of the hypergraph on {0..n-1} with hyperedges
    `sets` (positions linked when they co-occur in an edge)."""
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    for s in sets:
        for x in s[1:]:
            union(s[0], x)
    sizes_by_root = {}
    for x in range(n):
        r = find(x)
        sizes_by_root[r] = sizes_by_root.get(r, 0) + 1
    return sorted(sizes_by_root.values(), reverse=True)


def plan_support_tv(deck_law, n):
    """(support, TV to uniform on n! arrangements)."""
    target = factorial(n)
    tv = tv_to_uniform(deck_law, target)
    return len(deck_law), tv


# ------------------------------------------------------- handling costs
def route_handling_cost(n, sizes, table, prof_costs):
    """Exact physical suboperations of one route_fixed, priced by the profile
    constants (riffle=3, cut=2, stack=2, move_chunk=1 in the reference)."""
    cut, stack, move = prof_costs
    cost = F(0)
    ncut = nstack = nmove = 0
    p = len(sizes)
    for i in range(p):
        chunks = [table[i][j] for j in range(p) if table[i][j] > 0]
        ncut += max(0, len(chunks) - 1)
        at = 0
        for c in chunks[:-1]:
            at += c
            cost += cut
    for j in range(p):
        recv = [table[i][j] for i in range(p) if table[i][j] > 0]
        nstack += max(0, len(recv) - 1)
        for _ in recv[1:]:
            cost += stack
    nmove = sum(1 for i, row in enumerate(table)
                for j, c in enumerate(row) if c > 0 and i != j)
    cost += nmove * move
    return cost, ncut, nstack, nmove


def table_mixes(n, sizes, table, n_macros):
    """Does the plan with this table connect all positions (one component)?"""
    sets = active_sets(n, sizes, table, n_macros)
    return len(components(n, sets)) == 1


# ------------------------------------------------------- cut-tree lemma (D)
def min_cuts_to_cover(n, cap, allow_stack):
    """Minimum number of `cut` actions so that every card has been in a pile
    of size <= cap at some point, starting from one pile of n.

    This computes a RELAXATION whose minimum lower-bounds the real grammar's:
      * state = sorted tuple of (pile size, number of covered cards);
      * a cut splits (s,c) into (k,c1) + (s-k, c-c1) for ANY split of the
        covered cards -- the grammar splits by layout prefix, so this only
        adds strategies (relaxed min <= true min);
      * after every action every card in a pile of size <= cap is covered
        (riffles are free for the cut count and covering is monotone, so
        riffling immediately is WLOG);
      * stacks (optional) merge two piles at zero cut cost.

    Claim checked here: the minimum is ceil(n/cap) - 1 (split into
    ceil(n/cap) pieces of size <= cap).  By the cut-tree lemma only cuts
    split piles above cap (routes need all input piles <= cap; stacks only
    merge), so this quantity is exactly the forced handling of the joint
    bound's 9-cut / 18 s term at N=500, cap=50.
    """
    import heapq
    INF = float("inf")
    if n <= cap:
        return 0
    start = ((n, 0),)
    dist = {start: 0}
    pq = [(0, start)]
    while pq:
        d, S = heapq.heappop(pq)
        if d > dist.get(S, INF):
            continue
        if all(c == s for (s, c) in S):
            return d
        # cuts (cost 1): split one pile, any distribution of its covered cards
        for idx, (s, c) in enumerate(S):
            others = [p for t, p in enumerate(S) if t != idx]
            for k in range(1, s):
                lo = max(0, c - (s - k))
                hi = min(c, k)
                for c1 in range(lo, hi + 1):
                    lst = others + [(k, c1), (s - k, c - c1)]
                    # invariant: after an action, every <=cap pile is covered
                    lst = [(s2, s2) if s2 <= cap else (s2, c2)
                           for (s2, c2) in lst]
                    lst = tuple(sorted(lst))
                    nd = d + 1
                    if nd < dist.get(lst, INF):
                        dist[lst] = nd
                        heapq.heappush(pq, (nd, lst))
        # stacks (cost 0): merge two piles
        if allow_stack:
            for i in range(len(S)):
                for j in range(i + 1, len(S)):
                    (s1, c1), (s2, c2) = S[i], S[j]
                    rest = [p for t, p in enumerate(S)
                            if t != i and t != j]
                    ms, mc = s1 + s2, c1 + c2
                    if ms <= cap:
                        ms = mc = ms
                    lst = rest + [(ms, mc)]
                    lst = [(s2, s2) if s2 <= cap else (s2, c2)
                           for (s2, c2) in lst]
                    lst = tuple(sorted(lst))
                    if d < dist.get(lst, INF):
                        dist[lst] = d
                        heapq.heappush(pq, (d, lst))
    return None


# ------------------------------------------------------- main probe
def main():
    # reference profile constants: cut=2, stack=2, move_chunk=1 (riffle=3 is
    # priced by the knapsack, not by route_handling_cost)
    prof_costs = (F(2), F(2), F(1))  # cut, stack, move_chunk
    print("(A) component confinement vs exact deck-law enumeration")
    plans = [
        (6, (3, 3), [[0, 3], [3, 0]], "block swap (non-mixing)"),
        (6, (3, 3), [[1, 2], [2, 1]], "split swap"),
        (6, (2, 2, 2), [[0, 1, 1], [1, 0, 1], [1, 1, 0]], "cyclic"),
        (6, (2, 2, 2), [[0, 0, 2], [1, 1, 0], [1, 1, 0]], "partial block"),
    ]
    for n, sizes, table, name in plans:
        noise_laws = [dict(forward_noise(s)) for s in sizes]
        combos = _noise_combos(noise_laws)
        deck_law = {tuple(range(n)): F(1)}
        print(f"\n  N={n} sizes={sizes} table={table}  [{name}]")
        sets = active_sets(n, sizes, table, 4)
        comp = components(n, sets)
        bound = 1
        for c in comp:
            bound *= factorial(c)
        print(f"    components (4 macros): {comp}  -> confinement bound "
              f"prod n_j! = {bound}")
        for m in range(1, 5):
            deck_law = apply_macro(deck_law, n, sizes, table, noise_laws,
                                   combos)
            supp, tv = plan_support_tv(deck_law, n)
            tv_floor = 1 - F(bound, factorial(n))
            confined = supp <= bound
            print(f"    macro {m}: |supp| = {supp}  (<= {bound}: {confined})  "
                  f"TV = {float(tv):.6f}  (>= 1 - prod/n! = {float(tv_floor):.6f}"
                  f": {tv >= tv_floor - F(1, 10**12)})")
        # handling price of the table
        cost, ncut, nstack, nmove = route_handling_cost(n, sizes, table,
                                                        prof_costs)
        mixes = table_mixes(n, sizes, table, 4)
        print(f"    route handling: {ncut} cuts + {nstack} stacks + {nmove} "
              f"moves = {float(cost)} s per route; components connect: "
              f"{mixes}")

    print("\n(B) handling trade-off: fixed-table census for (3,3)")
    # A fixed table iterates legally only when its column sums equal its row
    # sums; otherwise it is a one-shot route in a size-changing schedule.
    print("  (3,3) legal tables (rows sum to 3, both columns nonzero):")
    for a in range(0, 4):
        for b in range(0, 4):
            table = [[a, 3 - a], [b, 3 - b]]
            col0 = table[0][0] + table[1][0]
            col1 = table[0][1] + table[1][1]
            if col0 == 0 or col1 == 0:
                continue
            cost, ncut, nstack, nmove = route_handling_cost(6, (3, 3), table,
                                                            prof_costs)
            price = f"handling {float(cost)} s ({ncut}c/{nstack}s/{nmove}m)"
            if size_preserving((3, 3), table):
                mstar = None
                for m in range(1, 5):
                    if table_mixes(6, (3, 3), table, m):
                        mstar = m
                        break
                if mstar:
                    print(f"    table {table}: {price}, fixed-table iterable; "
                          f"connects after {mstar} macro(s)")
                else:
                    comp4 = components(6, active_sets(6, (3, 3), table, 4))
                    bound = 1
                    for c in comp4:
                        bound *= factorial(c)
                    print(f"    table {table}: {price}, fixed-table iterable; "
                          f"NEVER connects (components {comp4} stay proper: "
                          f"|supp| <= {bound}, TV >= {float(1 - F(bound, 720)):.4f})")
            else:
                print(f"    table {table}: {price}; one-shot route only "
                      f"(sizes -> ({col0}, {col1}); cannot iterate as a fixed table)")

    print("\n(D) cut-tree lemma: forced cuts to make every card riffle-able")
    print("  relaxed BFS (any covered-card split + free immediate riffles) vs")
    print("  the formula ceil(n/cap) - 1; 'stack' column allows zero-cost merges")
    ok_all = True
    for n in range(2, 13):
        for cap in (2, 3, 4, 5):
            if cap >= n:
                continue
            formula = -(-n // cap) - 1
            plain = min_cuts_to_cover(n, cap, allow_stack=False)
            stacked = min_cuts_to_cover(n, cap, allow_stack=True)
            ok = (plain == formula == stacked)
            ok_all &= ok
            print(f"    n={n:2d} cap={cap}: formula={formula}  bfs={plain}  "
                  f"bfs+stack={stacked}  {'OK' if ok else 'MISMATCH'}")
    print(f"  (D) all match ceil(n/cap)-1 (stacks never help): {ok_all}")

    print("\n(C) what it takes to beat 228 s (analysis)")
    print("  The support knapsack's optimal solution uses riffles only; its")
    print("  228 s assumes FREE support composition and ignores layout and")
    print("  legality (bounds.py: 'physical legality, layout, and final")
    print("  handling are ignored').  Confinement shows why that is")
    print("  optimistic: at any fixed time |supp| <= prod n_j! over the")
    print("  plan's pulled-back active-set components (routing gives")
    print("  deterministic block membership; every riffle acts inside one")
    print("  block, hence one component), and mass spreading (TV decay) is")
    print("  pair-coalescence-limited -- the split-swap plan reaches FULL")
    print("  support 720 by macro 4 yet TV is still 0.36.")
    print("  Forcing theorem: feasible (TV <= eps, eps < 1 - 1/N) => the")
    print("  hypergraph is fully connected, since max prod n_j! over proper")
    print("  partitions is (N-1)! < (1-eps) N!.  Connectivity needs")
    print("  recombination, and from the single-N-pile start (oracle.py)")
    print("  >= 9 cuts (18 s at N=500, cap 50) are forced just to make")
    print("  cards riffle-able (routes preserve pile count; only cuts")
    print("  raise it).  Both are disjoint from the 228 s of riffles, so a")
    print("  CANDIDATE joint bound is T >= 228 + 18 + (merge handling):")
    print("  hand-argued, Lean pending.  The real gap remains a TV-decay")
    print("  rate lower bound per action (open).")


if __name__ == "__main__":
    main()