"""Exact chi-square probes for the routing certificates (2026-12-17).

Three questions, all answered in exact rational arithmetic on small decks:

(A) Is ``routing.routing_chi2`` really the chi-square of the noise product
    (the scaffold's ``prod_l (1+chi2_l) - 1`` over source AND destination
    batches), and is the committed randomized-counts certificate valid?
    Test: enumerate the table law x all GSR noises at N=4 (2,2), r=2;
    verify (i) chi2(noise product) == routing_chi2 exactly,
    (ii) the uniform-noise pushforward of (table law x uniform piles) is
    exactly uniform (the scaffold's ideal fiber-count theorem),
    (iii) the table-sampled plan law has chi2 <= routing_chi2 and
    TV <= (1/2) sqrt(routing_chi2) (data processing through the plan map).

(B) Does the FIXED-TABLE (deterministic-model) 2-round protocol macro have
    chi2(delta K^m) <= routing_chi2 for m >= 2, as the N=4 (2,2) data
    suggested?  Answer: NO in general -- (2,2,2) violates it for m=1..3,
    and (2,2) violates it at m=1 for every r; (3,3) r=1 is the one family
    below routing_chi2 from the start.  The trajectory does decay
    geometrically (ratio 0.04-0.41 per macro on every tested instance),
    but the m=1 constant is family dependent, so no uniform m-threshold
    certificate exists.

(C) Scale viability of a chi-square certificate for the deterministic model
    (the spectral probe's "factorized assembly / word-level chi2" bridge):
    chi2(delta K) >= N!/support(delta K) - 1 with support <= 2^(2*r*p)
    (word count per macro), which at N=500, r=18, p=10 is ~10^1025.  With
    the measured decay ratios (0.04-0.41/macro), reaching chi2 <= 4 eps^2
    needs ~740-950 macros, i.e. ~7e5-1e6 s of riffle time -- ~6-8x WORSE
    than the q-coupling incumbent (121476 s).  The chi-square-from-point-mass route is
    structurally dominated for the fixed-table model; the sqrt(N!)
    assembly obstacle of the spectral probe reappears here as a support
    floor.  A deterministic certificate must come from a coupling/pair
    mechanism (the all-pairs (1-q)^t frontier), not from chi2.

Run: python3 dev/human_shuffle_planner/chi2_probe.py
"""
import math
import sys
from fractions import Fraction as F
from itertools import permutations, product as iproduct

REPO = "/home/joncrall/code/shufflemath"
sys.path.insert(0, REPO + "/dev/human_shuffle_planner")
sys.path.insert(0, REPO)
from calibrate_pair_coupling import batch_law  # noqa: E402
from experiments.human_shuffle import routing as R  # noqa: E402


# ---------------------------------------------------------------- helpers
def gen_tables(sizes):
    """All integer transportation tables with row sums = col sums = sizes."""
    p = len(sizes)

    def comp(rem, k):
        if k == 0:
            if rem == 0:
                yield ()
            return
        for v in range(rem + 1):
            for rest in comp(rem - v, k - 1):
                yield (v,) + rest

    out = []
    for rows in iproduct(*[list(comp(s, p)) for s in sizes]):
        cols = [sum(rows[i][j] for i in range(p)) for j in range(p)]
        if tuple(cols) == tuple(sizes):
            out.append(rows)
    return out


def table_law(t, sizes):
    """Pr(T=t) = (prod n_i! prod m_j!) / (N! prod t_ij!)."""
    num = 1
    for s in list(sizes) + list(sizes):
        num *= math.factorial(s)
    den = math.factorial(sum(sizes))
    for row in t:
        for c in row:
            den *= math.factorial(c)
    return F(num, den)


def spans_of(sizes):
    out = []
    st = 0
    for s in sizes:
        out.append(tuple(range(st, st + s)))
        st += s
    return tuple(out)


def route_deck(deck, t, sizes):
    """Chunk-stack routing: dest j receives source i's chunk i->j in
    source order (the interpreter's route semantics)."""
    p = len(sizes)
    spans = spans_of(sizes)
    offs = [[0] * p for _ in range(p)]
    for i in range(p):
        acc = 0
        for j in range(p):
            offs[i][j] = acc
            acc += t[i][j]
    out = []
    for j in range(p):
        for i in range(p):
            lo = spans[i][0] + offs[i][j]
            out.extend(deck[lo:lo + t[i][j]])
    return tuple(out)


def riffle_deck(deck, combo, piles):
    """Apply within-pile permutations.  ``piles`` is a tuple of POSITION
    TUPLES (spans_of convention), not (lo, hi) ranges: position ``p[k]``
    of the pile receives the card at ``p[perm[k]]`` (the spectral probe's
    deck_step convention, matching measure_overlap_tv.riffle_law)."""
    out = list(deck)
    for pile, perm in zip(piles, combo):
        for k in range(len(pile)):
            out[pile[k]] = deck[pile[perm[k]]]
    return tuple(out)


def route_perm(n, sizes, table):
    """Position map T[old] = new of the chunk-stack route (the spectral
    probe's convention, used by the fixed-table macro propagation)."""
    p = len(sizes)
    spans = spans_of(sizes)
    offsets = [[sum(table[i][j] for j in range(k)) for k in range(p)]
               for i in range(p)]
    src = []
    for j in range(p):
        for i in range(p):
            lo = spans[i][0]
            at = lo + offsets[i][j]
            for k in range(table[i][j]):
                src.append(at + k)
    T = [0] * n
    for pos, old in enumerate(src):
        T[old] = pos
    return T


def tv_chi2(law, n):
    N = math.factorial(n)
    tv = sum(abs(v - F(1, N)) for v in law.values()) / 2 \
        + (N - len(law)) * F(1, N) / 2
    chi2 = N * sum(v * v for v in law.values()) - 1
    return tv, chi2


# ---------------------------------------------------------------- (A)
def probe_randomized_certificate(n, sizes, r):
    """Table-sampled plan law vs routing_chi2; uniform pushforward check."""
    spans = spans_of(sizes)
    laws = [batch_law(s, r) for s in sizes]
    tables = gen_tables(sizes)

    # (i) noise-product chi2 == routing_chi2 (2p batches: src + dst).
    # chi2 = S * sum_{supp atoms} w^2 - 1 with S the FULL product-space
    # size prod_i (s_i!)^2 (uniform reference mass 1/S on every atom).
    batches = laws + laws
    atoms = []
    for combo in iproduct(*[list(l.keys()) for l in batches]):
        w = F(1)
        for l, pc in zip(batches, combo):
            w *= l[pc]
        atoms.append(w)
    S = 1
    for s in list(sizes) * 2:
        S *= math.factorial(s)
    chi2_noise = S * sum(w * w for w in atoms) - 1
    tv_noise = sum(abs(w - F(1, S)) for w in atoms) / 2 \
        + (S - len(atoms)) * F(1, S) / 2
    rc = R.routing_chi2(sizes, r)
    print(f"(A) N={n} sizes={sizes} r={r}:")
    print(f"    chi2(noise product) = {float(chi2_noise):.6g} "
          f"== routing_chi2: {chi2_noise == rc} "
          f"(TV(noise) = {float(tv_noise):.6g})")

    # (ii) uniform-noise pushforward of (table law x uniform) == uniform
    # (the scaffold's ideal fiber-count theorem).  Noise mass is the full
    # product over source AND destination within-pile permutations.
    unif_laws = [{p: F(1, math.factorial(s)) for p in permutations(range(s))}
                 for s in sizes]
    law_u = {}
    for t in tables:
        pt = table_law(t, sizes)
        for sc in iproduct(*[list(l.keys()) for l in unif_laws]):
            pw = pt
            for l, pc in zip(unif_laws, sc):
                pw *= l[pc]
            mid = riffle_deck(tuple(range(n)), sc, spans)
            routed = route_deck(mid, t, sizes)
            for dc in iproduct(*[list(l.keys()) for l in unif_laws]):
                w = pw
                for l, pc in zip(unif_laws, dc):
                    w *= l[pc]
                key = riffle_deck(routed, dc, spans)
                law_u[key] = law_u.get(key, F(0)) + w
    N = math.factorial(n)
    ok_u = len(law_u) == N and all(v == F(1, N) for v in law_u.values())
    print(f"    uniform pushforward == uniform: {ok_u}")

    # (iii) table-sampled plan law (GSR noises): chi2 <= routing_chi2,
    #       TV <= (1/2) sqrt(routing_chi2)  [data processing]
    law = {}
    for t in tables:
        pt = table_law(t, sizes)
        for sc in iproduct(*[list(l.keys()) for l in laws]):
            pw = pt
            for l, pc in zip(laws, sc):
                pw *= l[pc]
            mid = riffle_deck(tuple(range(n)), sc, spans)
            routed = route_deck(mid, t, sizes)
            for dc in iproduct(*[list(l.keys()) for l in laws]):
                w = pw
                for l, pc in zip(laws, dc):
                    w *= l[pc]
                key = riffle_deck(routed, dc, spans)
                law[key] = law.get(key, F(0)) + w
    tv, chi2 = tv_chi2(law, n)
    half_sqrt = R._sqrt_upper(rc) / 2
    print(f"    plan law (table sampled): TV = {float(tv):.6g}, "
          f"chi2 = {float(chi2):.6g} <= routing_chi2: {chi2 <= rc}")
    print(f"    TV <= (1/2)sqrt(routing_chi2) = {float(half_sqrt):.6g}: "
          f"{tv <= half_sqrt}")
    return chi2 <= rc and tv <= half_sqrt and ok_u


# ---------------------------------------------------------------- (B)
def fixed_table_macro_chi2(n, sizes, r, m_max):
    """chi2/TV trajectory of the fixed-table 2-round protocol macro
    (riffle each pile, route, twice) from the point mass."""
    N = math.factorial(n)
    spans = spans_of(sizes)
    table = R.balanced_overlap(sizes)
    T = route_perm(n, sizes, table)
    laws = [batch_law(s, r) for s in sizes]

    def step(deck, combo):
        out = riffle_deck(deck, combo, spans)
        s2 = [None] * n
        for old in range(n):
            s2[T[old]] = out[old]
        return tuple(s2)

    law = {tuple(range(n)): F(1)}
    rows = []
    for _m in range(m_max):
        for _round in range(2):
            new = {}
            for d, p in law.items():
                combos = [()]
                for lawi in laws:
                    combos = [(c + (perm,)) for c in combos for perm in lawi]
                for combo in combos:
                    w = p
                    for pi_i, perm in enumerate(combo):
                        w *= laws[pi_i][perm]
                    key = step(d, combo)
                    new[key] = new.get(key, F(0)) + w
            law = {k: v for k, v in new.items() if v}
        rows.append(tv_chi2(law, n))
    return rows


def probe_fixed_table():
    print("(B) fixed-table 2-round macro: chi2 trajectory vs routing_chi2")
    rc_all = {}
    for sizes in [(2, 2), (3, 3), (2, 2, 2)]:
        n = sum(sizes)
        for r in (1, 2, 3):
            rc = R.routing_chi2(sizes, r)
            rows = fixed_table_macro_chi2(n, sizes, r, 4)
            mark = "".join(
                ("." if c <= rc else "X") for _, c in rows)
            ratios = [rows[i + 1][1] / rows[i][1] for i in range(len(rows) - 1)]
            chi2_str = ", ".join("%.4g" % float(c) for _, c in rows)
            ratio_str = ", ".join("%.3g" % float(x) for x in ratios)
            print(f"    sizes={sizes} r={r}: routing_chi2={float(rc):.4g} "
                  f"marks(m=1..4)={mark} chi2=[{chi2_str}] "
                  f"decay ratios=[{ratio_str}]")
            rc_all[(sizes, r)] = (rc, rows)
    return rc_all


def probe_scale_floor():
    """Scale viability, by dominance.  chi2(mu || U) = N! sum mu^2 - 1 >=
    N!/|supp(mu)| - 1 (Cauchy-Schwarz), so ANY law supported on the
    <= 2^(2rp) word-reachable decks per macro starts at chi2 >= N!/2^(2rp)-1
    -- a floor of ~10^1025 at n=500, r=18, p=10.  Even granting the
    FASTEST decay ratio measured in (B) (0.041/macro; a representative
    0.08 is also printed) and applying it to that floor, reaching
    chi2 <= 4 eps^2 = 4e-6 (eps = 1/1000) takes ~740-950 macros, i.e.
    ~7e5-1e6 s of riffle time: still ~6-8x WORSE than the q-coupling
    all-pairs incumbent (121476 s).  The sqrt(N!) assembly
    obstacle of the spectral probe reappears here as a support floor, so
    the word-level chi2 bridge is closed as a certificate route for the
    deterministic model; deterministic certificates must come from a
    coupling/pair mechanism.  (Dominance heuristic, not a theorem: the
    rho decay is measured on the stochastic trajectory, applied here to
    the floor of the best-case small-support law.)"""
    print("(C) scale floor of a chi2 certificate for the fixed-table model")
    for n, p, r in [(500, 10, 16), (500, 10, 18), (1000, 20, 18)]:
        support_exp = 2 * r * p                    # word count per macro: 2^(2rp)
        # log10 of the floor N!/2^(2rp) - 1 without float overflow
        # (n! ~ 10^1134 at n=500 exceeds the float max)
        log10_n_fact = sum(math.log10(k) for k in range(1, n + 1))
        log10_floor = log10_n_fact - support_exp * math.log10(2)
        # macros to decay the floor to 4 eps^2 = 4e-6, at a representative
        # ratio (0.08/macro) and at the fastest ratio observed in (B) (0.041)
        need_log = math.log10(4e-6)
        print(f"    n={n} p={p} r={r}: support cap 2^(2rp) = 2^{support_exp}, "
              f"chi2 floor ~ 10^{int(log10_floor)}")
        for rho, tag in [(F(8, 100), "representative 0.08"),
                         (F(41, 1000), "fastest observed 0.041")]:
            rho_log = math.log10(rho)             # < 0
            m = math.ceil((log10_floor - need_log) / -rho_log)
            riffles = m * 2 * r * p               # 2 rounds x r passes x p piles
            seconds = riffles * 3                 # reference profile: 3 s/riffle
            print(f"      macros at {tag}/macro for chi2<=4e-6: ~{m} "
                  f"({riffles} riffles, >= {seconds:.4g}s of riffle time)"
                  f"  vs q-route incumbent 121476 s (n=500)")


if __name__ == "__main__":
    ok = probe_randomized_certificate(4, (2, 2), 2)
    print(f"    randomized certificate verified at N=4 r=2: {ok}")
    probe_fixed_table()
    probe_scale_floor()