"""Handling-cost probe: the chain cover+connect plan at production scale,
exact small-case minima via a relaxed component BFS, and route comparison
(2026-12-18).

Operator direction 2 (GPT feedback): "then turn into a physical handling cost
bound; develop a joint resource relaxation."  The 2026-12-17 note left the
recombination cost as a paper conjecture ("9 merge events x 6 s = 54 s, or
batched routes ~60 s => true H closer to 50-70 s").  This probe makes the
question concrete and answers part of it exactly:

(A) CHAIN PLAN, interpreter-verified at production scale (N=500, cap=50):
    cover (9 cuts -> ten 50-chunks) + internal riffles (chunk cliques) +
    one halving cut per chunk + G-1 chain stacks (hi_i + lo_{i+1}, each
    <= cap) + one riffle per chain pile.  Handling = 19 cuts + 9 stacks
    = 56 s; the pulled-back active-set hypergraph (10 chunk edges + 9 chain
    edges) is connected -- verified by union-find over all 500 cards.  So
    the forced cover+connect handling satisfies H_conn <= 56 s.  This
    REFUTES the 2026-12-17 note's "connect >= 54 s" conjecture as a lower
    bound: the chain connects in 38 s of link handling (10 link cuts + 9
    stacks), because each chunk's single halving cut serves TWO links (the
    note's per-merge pricing "2 cuts + 1 stack = 6 s" double-counts cuts).

(B) EXACT SMALL-CASE MINIMA: BFS over (canonical multiset of ORDERED piles,
    component partition) states using the grammar's actual actions.  Cut =
    prefix cut P -> (P[:k], P[k:]) -- NOT any split: an earlier relaxed BFS
    allowing any split was loose (6 s for (6,3) against the true 8 s) because
    it used the non-prefix cut [0,2,3]|[1,4,5] of a pile ordered
    [0,1,2,3,4,5], unreachable in the grammar.  Stack = any two piles in both
    merge orders; every pile of size 2..cap is riffled for free immediately
    after each action (riffles are knapsack-side and component merges are
    monotone, so immediate riffles are WLOG).  Routes and moves are dominated
    (a route's pile effect is its cut/stack suboperations plus move
    overhead).  Goal: all cards in one component (the forcing theorem's
    connectivity requirement, which subsumes cover).  Finding: the exact
    minimum EQUALS the equal-chunk chain formula 6G-4 (G = ceil(n/cap)) in
    every tested equal-chunk case -- (6,3)=8, (8,4)=8, (9,3)=14, (10,5)=8,
    (12,4)=14 -- so the chain is optimal when chunks are equal (the
    production shape); the unequal-chunk cases come in BELOW the formula
    ((7,3)=12, (8,3)=12) because a chunk smaller than cap needs no link cut
    (it can be stacked whole with a fragment).

(C) ROUTE COMPARISON at production scale: the banded route (each chunk sends
    25 cards to itself and 25 to its neighbour) needs the internal chunk-clique
    riffles FIRST -- without them the route's spanning edges send disjoint
    halves to shared piles, share no cards, and leave 10 components -- after
    which it connects in one route at 60 s of route handling (10 cuts + 10
    stacks + 20 moves), 78 s total with cover, interpreter-verified -- vs the
    chain's 56 s; the cheap cyclic route (10 s) never connects (each output
    pile is one relabelled chunk, so riffles stay inside chunks and
    components stay 10).

(D) SUMMARY: H_conn in [18, 56] s at production scale (cover lower bound 18 s
    is the cut-tree lemma -- arithmetic core Lean-certified, grammar level
    pending; chain upper bound 56 s is interpreter-verified here).  The exact
    production minimum -- the handling integer program -- remains open (the
    state space is astronomical): per-operation charging fails because one
    stack can merge several components at once when piles already span
    components (the "caterpillar"), so "9 stacks" is not a per-operation
    bound.  The exact small-case minima (equal chunks => chain optimal) are
    strong evidence the chain is optimal at production scale too.

Run: python3 dev/human_shuffle_planner/handling_cost_probe.py
"""
from __future__ import annotations

import os
import sys
from collections import deque
from fractions import Fraction as F

REPO = os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__))))
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, REPO)
sys.path.insert(0, HERE)

from experiments.human_shuffle.actions import (  # noqa: E402
    Action, apply_action, initial_layout, interpret)
from experiments.human_shuffle.profile import load_profile  # noqa: E402


def ref_profile(cap=50):
    """The reference profile (cap 50, flat cut=2 stack=2 move=1 riffle=3);
    small-cap variants are clearly-labelled synthetic profiles with the same
    flat costs."""
    if cap == 50:
        return load_profile(os.path.join(
            REPO, "examples", "profiles", "reference_constant_time.json"))
    from experiments.human_shuffle.profile import synthetic_profile
    return synthetic_profile(
        f"probe-flat-costs-cap{cap}", cap,
        {"riffle": "3", "cut": "2", "stack": "2", "move_chunk": "1"})


class _Builder:
    """Builds an action list while mirroring the interpreter's layout, so each
    logical operation can name its piles by card set (indices shift after
    every stack/cut)."""

    def __init__(self, profile, n):
        self.profile = profile
        self.n = n
        self.layout = initial_layout(n)

    def _idx(self, cards):
        cf = frozenset(cards)
        hits = [i for i, p in enumerate(self.layout)
                if frozenset(p) == cf]
        if len(hits) != 1:
            raise AssertionError(
                f"pile with cards {sorted(cf)} not found exactly once")
        return hits[0]

    def cut(self, cards, k):
        act = Action("cut", (self._idx(cards), k))
        self.layout, _ = apply_action(self.profile, self.layout, act, self.n)
        return act

    def stack(self, cards_a, cards_b):
        ia, ib = self._idx(cards_a), self._idx(cards_b)
        act = Action("stack", (ia, ib))
        self.layout, _ = apply_action(self.profile, self.layout, act, self.n)
        return act

    def riffle(self, cards):
        return Action("riffle", (self._idx(cards), 1))


def build_chain_plan(n, cap):
    """Cover + internal riffles + halving cuts + chain stacks + chain riffles.

    Requires every cover chunk to have size >= 2 (every pile must be
    riffle-able and every chunk cuttable).  Returns (actions, meta).
    """
    if n <= cap:
        raise ValueError("chain plan needs n > cap")
    prof = ref_profile(cap)
    G = -(-n // cap)
    b = _Builder(prof, n)
    actions = []

    # cover: cut cap-sized chunks off the remainder pile (the one holding
    # card n-1); after G-1 cuts the layout is exactly the G chunks
    rem = frozenset(range(n))
    for _ in range(G - 1):
        actions.append(b.cut(rem, cap))
        rem = next(p for p in b.layout if (n - 1) in p)
    chunks = list(b.layout)
    if min(len(c) for c in chunks) < 2:
        raise ValueError("chain builder needs all chunks >= 2")

    # internal riffles: one hyperedge per whole chunk (created BEFORE the
    # link cuts, so every chunk is internally connected and its pieces stay
    # connected when split)
    for c in chunks:
        actions.append(b.riffle(c))

    # link cuts: halve every chunk
    halves = []
    for c in chunks:
        cf = frozenset(c)
        k = len(c) // 2
        lo, hi = frozenset(c[:k]), frozenset(c[k:])
        actions.append(b.cut(cf, k))
        halves.append((lo, hi))

    # chain stacks: hi_i + lo_{i+1}, each <= cap (halves of chunks <= cap)
    for i in range(G - 1):
        merged = halves[i][1] | halves[i + 1][0]
        actions.append(b.stack(halves[i][1], halves[i + 1][0]))
        actions.append(b.riffle(merged))

    meta = dict(
        G=G,
        chunk_sizes=[len(c) for c in chunks],
        n_cover_cuts=G - 1,
        n_link_cuts=G,
        n_stacks=G - 1,
        n_riffles=2 * G - 1,
        expected_handling=F(2) * (3 * G - 2),
    )
    return actions, meta


def verify_plan(n, cap, actions):
    """Interpret a plan, split handling vs riffle time, extract the riffle
    active sets from the execution trace, and union-find the hypergraph."""
    prof = ref_profile(cap)
    ex = interpret(prof, actions, n, expect_final_single_pile=False)
    handling = F(0)
    riffle_t = F(0)
    ncut = nstack = nrif = 0
    for s in ex.steps:
        if s.action.kind == "riffle":
            riffle_t += s.seconds
            nrif += 1
        else:
            # cut / stack / move / route suboperations are all handling
            handling += s.seconds
            if s.action.kind == "cut":
                ncut += 1
            elif s.action.kind == "stack":
                nstack += 1
    edges = [frozenset(s.layout_before[s.action.args[0]])
             for s in ex.steps if s.action.kind == "riffle"]
    parent = list(range(n))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for e in edges:
        cs = sorted(e)
        r0 = find(cs[0])
        for c in cs[1:]:
            ra, rb = find(r0), find(c)
            if ra != rb:
                parent[rb] = ra
    ncomp = len({find(c) for c in range(n)})
    return dict(handling=handling,
                riffle_time=riffle_t, total=ex.total_seconds,
                n_cuts=ncut, n_stacks=nstack, n_riffles=nrif,
                n_edges=len(edges), components=ncomp,
                final_piles=len(ex.final_layout))


def _riffle_pass(piles, comps, cap):
    """Free immediate riffles: every pile of size 2..cap becomes one component
    (comps is a partition of ALL cards; merges only)."""
    parent = list(range(len(comps)))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    comp_of = {}
    for ci, C in enumerate(comps):
        for c in C:
            comp_of[c] = ci
    # merge every pile of size 2..cap into one component
    for P in piles:
        if 2 <= len(P) <= cap:
            cs = sorted(P)
            r0 = find(comp_of[cs[0]])
            for c in cs[1:]:
                rb = find(comp_of[c])
                if rb != r0:
                    parent[rb] = r0
    groups = {}
    for ci in range(len(comps)):
        groups.setdefault(find(ci), set()).update(comps[ci])
    return tuple(sorted(frozenset(g) for g in groups.values()))


def exact_min_handling_connect(n, cap, max_states=4_000_000):
    """EXACT minimum handling (seconds) to make the pulled-back active-set
    hypergraph connected, over the grammar's actual cut/stack actions.

    State: (canonical multiset of ORDERED piles, component partition).
    Actions, each cost 2 s (plain BFS by op count is exact, uniform cost):
      * prefix cut  P -> (P[:k], P[k:])  for 1 <= k < len(P) -- the grammar's
        cut.  NOT "any proper split": an earlier relaxed BFS that allowed any
        split was loose (it returned 6 s for (6,3) against the true 8 s)
        because it used the non-prefix cut [0,2,3]|[1,4,5] of a pile ordered
        [0,1,2,3,4,5], which the grammar cannot produce;
      * stack: any two piles, in BOTH merge orders (A+B and B+A), so the BFS
        explores every pile ordering reachable by the grammar;
      * immediate free riffles of every pile of size 2..cap after each action
        (riffles are knapsack-side and component merges are monotone, so
        immediate riffles are WLOG -- they never hurt connectivity).
    Moves and routes are dominated: a route's pile effect is exactly its
    cut/stack suboperations plus move overhead, so they never help
    connectivity.  Goal: all cards in one component (the forcing theorem's
    connectivity requirement, which subsumes cover).  Returns None if the
    state budget is exceeded.
    """
    if n <= cap:
        return F(0)
    start_piles = (tuple(range(n)),)
    start_comps = _riffle_pass(
        start_piles, tuple(frozenset([c]) for c in range(n)), cap)
    if len(start_comps) == 1:
        return F(0)
    seen = {(start_piles, start_comps)}
    q = deque([((start_piles, start_comps), 0)])
    while q:
        (piles, comps), d = q.popleft()
        nd = d + 1
        succs = []
        # prefix cuts of each pile
        for pi, P in enumerate(piles):
            for k in range(1, len(P)):
                rest = tuple(Q for qi, Q in enumerate(piles) if qi != pi)
                succs.append(rest + (P[:k], P[k:]))
        # stacks of any two piles, both merge orders
        for i in range(len(piles)):
            for j in range(i + 1, len(piles)):
                A, B = piles[i], piles[j]
                rest = tuple(Q for qi, Q in enumerate(piles) if qi not in (i, j))
                succs.append(rest + (A + B,))
                succs.append(rest + (B + A,))
        for new_piles in succs:
            cp = tuple(sorted(new_piles))
            new_comps = _riffle_pass(cp, comps, cap)
            if len(new_comps) == 1:
                return F(2 * nd)
            st = (cp, new_comps)
            if st not in seen:
                seen.add(st)
                q.append((st, nd))
        if max_states is not None and len(seen) >= max_states:
            return None
    return None


def main():
    print("(A) chain cover+connect plan at production scale (N=500, cap=50)")
    actions, meta = build_chain_plan(500, 50)
    res = verify_plan(500, 50, actions)
    G = meta["G"]
    print(f"    plan: {meta['n_cover_cuts']} cover cuts + {meta['n_link_cuts']} "
          f"link cuts + {meta['n_stacks']} chain stacks + {meta['n_riffles']} "
          f"riffles (free for handling)")
    print(f"    handling = {float(res['handling']):g} s "
          f"({res['n_cuts']} cuts + {res['n_stacks']} stacks); "
          f"riffle time = {float(res['riffle_time']):g} s; "
          f"total = {float(res['total']):g} s")
    print(f"    hypergraph edges = {res['n_edges']} "
          f"(10 chunk cliques + 9 chain links); components = "
          f"{res['components']}")
    assert res["handling"] == F(56), res
    assert res["riffle_time"] == F(57), res
    assert res["total"] == F(113), res
    assert res["n_cuts"] == 19 and res["n_stacks"] == 9 and res["n_riffles"] == 19
    assert res["components"] == 1, res
    assert res["final_piles"] == 11, res  # 9 chain piles + lo_1 + hi_G
    print(f"    => H_conn <= 56 s  (cover 18 s + link 38 s); the 2026-12-17 "
          f"note's 'connect >= 54 s' conjecture is refuted as a lower bound")

    print("\n(B) exact small-case minima (grammar prefix-cut BFS) vs chain")
    cases = [(6, 3), (7, 3), (8, 3), (8, 4), (9, 3), (10, 5), (12, 4)]
    for n, cap in cases:
        exact = exact_min_handling_connect(n, cap, max_states=4_000_000)
        builder = None
        try:
            acts, m = build_chain_plan(n, cap)
            r = verify_plan(n, cap, acts)
            builder = r["handling"]
            assert r["components"] == 1, (n, cap, r)
        except ValueError:
            builder = None
        formula = F(6 * G0(n, cap) - 4)
        ex_s = "exceeded budget" if exact is None else f"{float(exact):g} s"
        bld_s = "n/a" if builder is None else f"{float(builder):g} s"
        note = ""
        if exact is not None:
            if exact == formula:
                note = "= 6G-4 (chain optimal)"
            elif exact < formula:
                note = "< 6G-4 (a chunk < cap skips its link cut)"
            else:
                note = "> 6G-4 (?)"
        print(f"    n={n:2d} cap={cap}: exact={ex_s:>14s}  chain={bld_s:>6s}  "
              f"6G-4={float(formula):g}  {note}")

    print("\n(C) route comparison at production scale")
    # banded route: each chunk sends 25 to itself and 25 to the next chunk
    Gp = 10
    table = [[0] * Gp for _ in range(Gp)]
    for i in range(Gp):
        table[i][i] = 25
        table[i][(i + 1) % Gp] = 25
    banded_actions = []
    b = _Builder(ref_profile(50), 500)
    rem = frozenset(range(500))
    for _ in range(Gp - 1):
        banded_actions.append(b.cut(rem, 50))
        rem = next(p for p in b.layout if 499 in p)
    # internal riffles FIRST: each chunk becomes a clique, so the route's
    # spanning edges (which send DISJOINT halves of neighbouring chunks to a
    # shared pile) can chain the chunks together.  Without these the spanning
    # edges share no cards and the plan leaves 10 components -- caught by an
    # earlier assertion failure.
    for p in range(Gp):
        banded_actions.append(Action("riffle", (p, 1)))
    # then one banded route over the ten chunks, then riffle each output pile
    route_act = Action("route_fixed", (tuple(tuple(row) for row in table),))
    banded_actions.append(route_act)
    b.layout, _ = apply_action(b.profile, b.layout, route_act, 500)
    for p in range(Gp):
        banded_actions.append(Action("riffle", (p, 1)))
    res_b = verify_plan(500, 50, banded_actions)
    print(f"    banded route plan (with internal chunk riffles): handling = "
          f"{float(res_b['handling']):g} s (cover 18 + route 60 = 10 cuts + "
          f"10 stacks + 20 moves inside the route); components = "
          f"{res_b['components']}")
    assert res_b["handling"] == F(78), res_b
    assert res_b["components"] == 1, res_b
    # cyclic route: 50 cards to the next pile; cheapest possible but never connects
    cyc_table = [[0] * Gp for _ in range(Gp)]
    for i in range(Gp):
        cyc_table[i][(i + 1) % Gp] = 50
    cyc_cost, _, _, _ = _route_cost(500, [50] * Gp, cyc_table)
    print(f"    cyclic route: handling = {float(cyc_cost):g} s but NEVER "
          f"connects (output pile j is chunk j-1 relabelled; riffles stay "
          f"inside chunks; components stay 10)")
    assert cyc_cost == F(10), cyc_cost

    print("\n(D) summary")
    print("    H_conn (min handling making the active-set hypergraph "
          "connected) at (500, 50):")
    print("      lower bound: 18 s (cover; cut-tree lemma, Lean arithmetic "
          "core certified, grammar level pending)")
    print("      upper bound: 56 s (chain plan, interpreter-verified here)")
    print("      the note's '9 merge events x 6 s = 54 s' is NOT a valid "
          "lower bound (chain links in 38 s; cuts are shared between links)")
    print("      exact minimum at production: open (handling IP; state space "
          "astronomical); per-op charging fails -- one stack can merge "
          "several components at once (caterpillar)")
    print("      exact small cases: equal chunks => chain optimal (6G-4); "
          "unequal chunks can come in below (a chunk < cap skips its link cut)")
    print("      => candidate joint bound stays T >= 228 + 18 = 246 s "
          "pending the connect upgrade; a closed connect lower bound near 56 "
          "would give T >= ~284 s")


def G0(n, cap):
    return -(-n // cap)


def _route_cost(n, sizes, table):
    """Exact physical suboperation cost of one route_fixed, mirroring
    actions.py: per source pile, (nonzero chunks - 1) cuts; per destination,
    (nonzero receivers - 1) stacks; one move per nonzero cell off the diagonal."""
    cost = F(0)
    ncut = nstack = nmove = 0
    for row in table:
        nz = sum(1 for c in row if c > 0)
        if nz > 1:
            ncut += nz - 1
            cost += F(2) * (nz - 1)
    for j in range(len(table)):
        nz = sum(1 for i in range(len(table)) if table[i][j] > 0)
        if nz > 1:
            nstack += nz - 1
            cost += F(2) * (nz - 1)
    nmove = sum(1 for i, row in enumerate(table)
                for j, c in enumerate(row) if c > 0 and i != j)
    cost += F(1) * nmove
    return cost, ncut, nstack, nmove


if __name__ == "__main__":
    main()