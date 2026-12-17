"""Practical-impact evaluation of the projection exclusion hierarchy (increment 5).

Exact-rational measurement of what the single-card and two-card position
projection bounds actually contribute for the riffle family, and how they
compare with the exact full-deck TV on small decks.  This is the "evaluate
practical impact" step of the development order: it adds NO new theorem.  It
measures the ones already proved in

* ``Shufflemath.FiniteDeck.ProjectionTVExclusion`` (single-card box) and
* ``Shufflemath.FiniteDeck.TwoCardProjection`` (two-card box),

via the exact evaluators :mod:`.projection` (position kernel) and :mod:`.tv`
(enumerated literal forward-GSR law).

Why "strongest over observations".  A position marginal is a *pushforward* of
the deck law, and data processing says every such pushforward's TV is ``<=`` the
full-deck TV.  There are two natural order-1 observations of a deck permutation
``d`` (``d[pos]`` = the card at ``pos``):

* **A — "where does card ``c`` go?"**: the final position ``d^{-1}(c)`` of a
  fixed card ``c``.
* **B — "what card sits at position ``x``?"**: the card ``d[x]`` at a fixed
  position ``x``.  This is the ``posMatrix`` convention
  (``posMatrix mu x y = P(sigma x = y)``) and exactly what
  :func:`.projection.marginal_tv_lower_bound` computes; the cross-check below
  asserts the kernel bound equals observation B.

Both are valid lower bounds; the strongest order-1 exclusion is ``max(A, B)``.
The same duality lifts to order 2 (where two cards go vs which cards sit at two
positions), and the strongest order-2 bound dominates the strongest order-1
bound.  The evaluation reports the strongest bounds at each order.

For the ``t``-pass forward binary GSR riffle law started from the ordered deck
it computes, for every ``t``:

* the exact full-deck TV (:func:`.tv.tv`),
* the strongest order-1 (single-card) projection bound ``max(A, B)``,
* the strongest order-2 (two-card) projection bound, against the off-diagonal
  uniform target of ``TwoCardProjection.offDiagPairMass``,

and verifies the data-processing chain

    strongest order-1  <=  strongest order-2  <=  full-deck TV.

It then reports the minimum riffle-pass count each order certifies as necessary
at a given ``eps`` (the riffle-family exclusion strength) and contrasts that
with the exact full-deck requirement — the honest measure of whether the
projection machinery raises the certified lower bound or only excludes
riffle-family protocols.

All arithmetic is exact (:class:`fractions.Fraction`); no floating decisions.

Contents
--------
* :func:`riffle_law_sequence` — the per-pass full-deck forward-GSR laws.
* :func:`full_tv` — exact full-deck TV of a law.
* :func:`single_card_bounds` — ``(A_max, B_max)`` exact single-card marginals.
* :func:`two_card_bounds` — ``(C_max, D_max)`` exact two-card marginals.
* :func:`scan_pass_counts` — certified minimum pass counts per bound/order.
* :func:`evaluate_small_decks` / :func:`main` — the report.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Dict, List, Tuple

from .projection import marginal_tv_lower_bound, riffle_position_kernel
from .tv import Law, point_mass, riffle_step, tv

__all__ = [
    "riffle_law_sequence",
    "full_tv",
    "single_card_bounds",
    "two_card_bounds",
    "scan_pass_counts",
    "kernel_order1_bounds",
    "scaling_study",
    "evaluate_small_decks",
    "main",
]


def _inverse(perm: Tuple[int, ...]) -> Tuple[int, ...]:
    """``inv[c]`` = position of card ``c`` (``perm[pos]`` = card at ``pos``)."""
    inv = [0] * len(perm)
    for pos, card in enumerate(perm):
        inv[card] = pos
    return tuple(inv)


def riffle_law_sequence(s: int, max_t: int) -> List[Law]:
    """The laws ``[law_0, law_1, ..., law_max_t]`` of the full ``s``-card deck
    after ``0, 1, ..., max_t`` forward binary GSR passes from the ordered
    identity deck (each pass riffles positions ``[0, s)``).  Built
    incrementally so pass ``t+1`` extends pass ``t``."""
    laws: List[Law] = [point_mass(tuple(range(s)))]
    for _ in range(max_t):
        laws.append(riffle_step(laws[-1], 0, s))
    return laws


def full_tv(law: Law, s: int) -> Fraction:
    """Exact full-deck TV to uniform on ``S_s``."""
    return tv(law, s)


def _row_tv(row: List[Fraction], s: int) -> Fraction:
    """``(1/2) sum_y |row[y] - 1/s|`` for a probability row over ``s`` outcomes."""
    inv_s = Fraction(1, s)
    return Fraction(1, 2) * sum((abs(v - inv_s) for v in row), Fraction(0))


def single_card_bounds(law: Law, s: int) -> Tuple[Fraction, Fraction]:
    """``(A_max, B_max)``: strongest exact order-1 position-marginal bounds.

    ``A_max = max_c (1/2) sum_y | P(card c -> y) - 1/s |`` (where does card
    ``c`` go), and ``B_max = max_x (1/2) sum_y | P(card y at position x) - 1/s |``
    (what card sits at position ``x``; the ``posMatrix`` convention that
    :func:`.projection.marginal_tv_lower_bound` computes).  Both are valid
    data-processing lower bounds on the full-deck TV; ``max(A_max, B_max)`` is
    the strongest order-1 exclusion.
    """
    inv = [ _inverse(d) for d in law ]
    # Observation A: final position of each card c.
    a_best = Fraction(0)
    for c in range(s):
        row = [Fraction(0)] * s
        for (d, m), iv in zip(law.items(), inv):
            row[iv[c]] += m
        a_best = max(a_best, _row_tv(row, s))
    # Observation B: card at each position x.
    b_best = Fraction(0)
    for x in range(s):
        row = [Fraction(0)] * s
        for d, m in law.items():
            row[d[x]] += m
        b_best = max(b_best, _row_tv(row, s))
    return a_best, b_best


def two_card_bounds(law: Law, s: int) -> Tuple[Fraction, Fraction]:
    """``(C_max, D_max)``: strongest exact order-2 position-marginal bounds.

    ``C_max = max_{p<q} (1/2) sum_{c1 != c2} | P(card p -> c1, card q -> c2)
    - 1/(s(s-1)) |`` (where do cards ``p, q`` go) and ``D_max`` the analogous
    "which cards sit at positions ``x, y``" observation, both against the
    off-diagonal uniform target of ``TwoCardProjection.offDiagPairMass``.  The
    joint laws have zero diagonal (distinct cards never share a position), so
    the target is ``1/(s(s-1))`` off-diagonal and ``0`` on it.
    """
    if s < 2:
        return Fraction(0), Fraction(0)
    target = Fraction(1, s * (s - 1))
    inv_list = [ _inverse(d) for d in law ]
    items = list(law.items())
    c_best = Fraction(0)
    d_best = Fraction(0)
    for p in range(s):
        for q in range(p + 1, s):
            joint_c = [[Fraction(0)] * s for _ in range(s)]  # where cards go
            joint_d = [[Fraction(0)] * s for _ in range(s)]  # cards at positions
            for (d, m), iv in zip(items, inv_list):
                joint_c[iv[p]][iv[q]] += m
                joint_d[d[p]][d[q]] += m
            acc_c = Fraction(0)
            acc_d = Fraction(0)
            for c1 in range(s):
                for c2 in range(s):
                    if c1 != c2:
                        acc_c += abs(joint_c[c1][c2] - target)
                        acc_d += abs(joint_d[c1][c2] - target)
            c_best = max(c_best, Fraction(1, 2) * acc_c)
            d_best = max(d_best, Fraction(1, 2) * acc_d)
    return c_best, d_best


def scan_pass_counts(
    bounds: List[Fraction], eps: Fraction,
) -> Tuple[int, int]:
    """Certified riffle-pass exclusion strength of a decreasing bound sequence.

    ``bounds[t]`` is the certified TV lower bound for the ``t``-pass riffle
    law.  Returns ``(t_excluded, t_needed)``: ``t_excluded`` is the largest
    ``t`` with ``bounds[t] > eps`` (the last pass count certified INFEASIBLE)
    and ``t_needed = t_excluded + 1`` the smallest pass count the bound can no
    longer exclude.  Assumes ``bounds`` is decreasing in ``t`` (true for every
    marginal bound here: more riffles only mix further).
    """
    last = 0
    for t, b in enumerate(bounds):
        if b > eps:
            last = t
        else:
            return last, last + 1
    return last, last + 1


def kernel_order1_bounds(s: int, at: List[List[Fraction]]) -> Tuple[Fraction, Fraction]:
    """``(A_max, B_max)`` read off a kernel power ``at = A^t`` (exact).

    ``at`` is the ``t``-th power of the position kernel ``A`` of
    :func:`.projection.riffle_position_kernel` (indexed ``A[x, y]``).  Then
    ``at[x, y] = (K^t)[y, x]`` where ``K[old, new]`` is the old->new position
    kernel, so:

    * the **column** max ``max_y (1/2) sum_x |at[x, y] - 1/s|`` is observation
      A ("where does card ``y`` go");
    * the **row** max ``max_x (1/2) sum_y |at[x, y] - 1/s|`` is observation B
      ("what card sits at position ``x``"; the ``posMatrix`` convention that
      :func:`.projection.marginal_tv_lower_bound` computes).

    Reading both off the ``s x s`` kernel power avoids any ``s!`` enumeration,
    so the order-1 bound scales to headline deck sizes.
    """
    inv_s = Fraction(1, s)
    row_max = Fraction(0)
    col_acc = [Fraction(0)] * s
    for x in range(s):
        row_acc = Fraction(0)
        for y in range(s):
            dev = abs(at[x][y] - inv_s)
            row_acc += dev
            col_acc[y] += dev
        row_max = max(row_max, Fraction(1, 2) * row_acc)
    col_max = max((Fraction(1, 2) * col_acc[y] for y in range(s)), default=Fraction(0))
    return col_max, row_max  # (A, B)


def scaling_study(
    sizes: Tuple[int, ...] = (8, 16, 32, 64),
    eps: Fraction = Fraction(1, 1000),
    max_t: int = 16,
) -> None:
    """Order-1 projection pass count vs deck size, from the kernel alone.

    For each deck size ``s`` the strongest order-1 bound
    (``max(A_max, B_max)`` of the ``t``-pass riffle) is computed exactly from
    the ``s x s`` position-kernel powers, and the smallest pass count that
    brings it to ``<= eps`` is reported.  This is the deck-size trend behind
    the practical-impact conclusion: the marginal-only exclusion demands
    ``O(1)`` passes essentially independent of ``s``, while the full-deck
    certified lower bound (support/knapsack reachability) grows with the deck.
    """
    print(f"=== order-1 projection pass count vs deck size (kernel-only, exact, eps={eps}) ===")
    for s in sizes:
        m = riffle_position_kernel(s)
        at = [[Fraction(int(i == j)) for j in range(s)] for i in range(s)]
        bounds: List[Fraction] = []
        for t in range(0, max_t + 1):
            if t > 0:
                at = [[sum(at[i][k] * m[k][j] for k in range(s)) for j in range(s)]
                      for i in range(s)]
            a, b = kernel_order1_bounds(s, at)
            bounds.append(max(a, b))
        last = 0
        t_needed = max_t + 1
        for t, bv in enumerate(bounds):
            if bv > eps:
                last = t
            else:
                t_needed = t
                break
        print(f"  s={s:3d}: strongest order-1 bound <= eps after {t_needed} passes "
              f"(bound at t={t_needed}: {float(bounds[t_needed]):.6f}; "
              f"last excluded t={last}: {float(bounds[last]):.6f})")


def evaluate_small_decks(
    sizes: Tuple[int, ...] = (4, 5, 6),
    eps_list: Tuple[Fraction, ...] = (Fraction(1, 100), Fraction(1, 1000)),
    max_t: int = 16,
) -> None:
    """Print the small-deck consistency, order-1 vs order-2 strength, and
    certified-pass comparison; assert the data-processing chain and the
    kernel/observation-B cross-check at every step."""
    print("=== projection-impact evaluation: riffle law from identity ===")
    for s in sizes:
        print(f"\n  deck size s={s}:")
        print("    t | full TV | ord1 max(A,B) | A | B(=kernel) | ord2 max(C,D) | chain")
        laws = riffle_law_sequence(s, max_t)
        full_b: List[Fraction] = []
        ord1_b: List[Fraction] = []
        ord2_b: List[Fraction] = []
        for t in range(0, max_t + 1):
            law = laws[t]
            f = full_tv(law, s)
            a, b = single_card_bounds(law, s)
            c, d = two_card_bounds(law, s)
            kb = marginal_tv_lower_bound(s, t)
            # Kernel bound == observation B (the posMatrix convention).
            assert kb == b, f"kernel/B mismatch s={s},t={t}: {kb} vs {b}"
            ord1 = max(a, b)
            ord2 = max(c, d)
            # Data-processing chain: order-1 <= order-2 <= full-deck.
            assert ord1 <= ord2 <= f, f"chain violated s={s},t={t}"
            full_b.append(f)
            ord1_b.append(ord1)
            ord2_b.append(ord2)
            print(f"    {t:2d} | {float(f):.6f} | {float(ord1):.6f} | "
                  f"{float(a):.6f} | {float(b):.6f} | {float(ord2):.6f} | ok")
        print("    certified minimum riffle passes (bound <= eps):")
        for eps in eps_list:
            _, t_full = scan_pass_counts(full_b, eps)
            _, t_ord1 = scan_pass_counts(ord1_b, eps)
            _, t_ord2 = scan_pass_counts(ord2_b, eps)
            print(f"      eps={eps}: full-deck needs {t_full}; "
                  f"order-1 box demands {t_ord1}; order-2 box demands {t_ord2}")


def main() -> None:
    evaluate_small_decks()
    scaling_study()
    print("\n=== interpretation ===")
    print("Every order-1 and order-2 position marginal is a pushforward of the "
          "deck law, so its TV is <= the full-deck TV (data processing): the "
          "boxes can only certify EXCLUSION of a complete riffle protocol whose "
          "marginal already exceeds eps.  The pass counts above show the "
          "marginal-only exclusion is far weaker than the exact full-deck "
          "requirement — the position marginals mix in O(1) riffle passes while "
          "the full deck needs many more (the support/knapsack bound counts "
          "reachability, which the marginals do not see).  The two-card box is "
          "strictly stronger than the single-card box (it sees pair "
          "correlations), but still a necessary condition: no fixed-order "
          "marginal characterizes full-deck mixing (cyclic rotation has uniform "
          "marginals, TV 1 - 1/(N-1)!).  The projection machinery is therefore "
          "a riffle-family exclusion / lower-bound-relaxation device "
          "(ProjectedOptimization.projected_min_time_le_full_min_time), not a "
          "device that raises the binding full-deck certified lower bound.")


if __name__ == "__main__":
    main()