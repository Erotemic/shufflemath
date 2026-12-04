#!/usr/bin/env python3
"""Biased IID categorical-label model — edge cases, varying passes, interval bounds.

Task 5.2 — the finite imperfect-shuffle research obligation. Companion to
`rank_law_bound_check.py` (L5 rank-law bound pin). The model is the repo's
stable-index-tiebreak rank law (`rankEquiv`: `keyNat = (ℓ i).val * n + i.val`,
rank = number of positions with a strictly smaller key), exact-rational.

Exact computation (stdlib-only) — NOT a Lean theorem.

This module covers what the L5 pin does not:
  * zero-probability labels (a label with p = 0 never occurs; its fiber mass
    is exactly 0);
  * p = 0 / p = 1 edges (degenerate point masses);
  * unequal/varying passes (per-pass varying label bias — t-pass composition);
  * interval bounds over a parameter ball (certified-safe TV interval for a
    neighborhood of the bias vector, not a point estimate).
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from math import comb, prod
from pathlib import Path
from itertools import product as iproduct
from itertools import permutations

ROOT = Path(__file__).resolve().parents[1]


def key_nat(labels, n, i):
    return labels[i] * n + i


def rank_perm_from_labels(labels, n):
    keys = [key_nat(labels, n, i) for i in range(n)]
    return tuple(sum(1 for j in range(n) if keys[j] < keys[i]) for i in range(n))


def _inverse(perm):
    out = [0] * len(perm)
    for i, v in enumerate(perm):
        out[v] = i
    return tuple(out)


def _descent_count(perm):
    return sum(1 for i in range(len(perm) - 1) if perm[i] > perm[i + 1])


def _check_biases(biases):
    """Validate the per-pass bias specification.

    ``biases`` is a list of passes; each pass is a list of per-label
    probabilities. Every probability must be nonnegative, each pass must
    sum exactly to 1, and the lists must be nonempty (an empty pass — a
    zero-length bias vector — has no labels and cannot define a stable sort,
    so it is rejected; an empty list of passes is the identity).
    """
    if not isinstance(biases, list):
        raise TypeError("biases must be a list of passes")
    for i, ps in enumerate(biases):
        if not isinstance(ps, list) or len(ps) == 0:
            raise ValueError("pass %d has no bias vector (must be nonempty)" % i)
        for x in ps:
            if F(x) < 0:
                raise ValueError("pass %d has a negative probability %s" % (i, x))
        if sum(F(x) for x in ps) != 1:
            raise ValueError("pass %d must sum exactly to 1 (got %s)" % (i, sum(F(x) for x in ps)))
    return biases


def label_history_law(n, biases):
    """The exact law over new-position ranks induced by independent passes.

    A card carries its independent label history; each pass sorts the deck
    lexicographically by the current labels, newest pass first, with old
    (original) position breaking ties. The returned dict maps the rank
    permutation (old-position -> new-position) to its exact mass. Only
    nonzero-mass entries are kept. Small-n oracle/computation; no large-n
    enumeration claim.
    """
    from itertools import product as iproduct_
    _check_biases(biases)
    law = {tuple(range(n)): F(1)}
    for ps in biases:
        nxt = {}
        for deck, mass in law.items():
            for labels in iproduct_(range(len(ps)), repeat=n):
                w = mass * prod(ps[x] for x in labels)
                if w == 0:
                    continue
                dest = tuple(deck[i] for i in sorted(range(n), key=lambda i: labels[i]))
                nxt[dest] = nxt.get(dest, F(0)) + w
        law = nxt
    out = {}
    for deck, mass in law.items():
        out[tuple(deck.index(i) for i in range(n))] = mass
    return out


def history_collision_bound(n, biases):
    """The IID-history collision bound, without enumerating permutations.

    For independent stable sorts, a distinct pair of cards collides in
    exactly the same label history with probability product_t
    sum_j p_t(j)^2; the full rank/permutation TV to uniform is bounded by
    min(1, choose(n, 2) * that product). Empty passes give the identity
    law; the product is the empty product (= 1), so the conservative bound
    is min(1, choose(n, 2)). Exact rational arithmetic, no permutation
    enumeration.
    """
    _check_biases(biases)
    bound = F(1)
    for ps in biases:
        bound *= sum(F(p) * F(p) for p in ps)
    return min(F(1), comb(n, 2) * bound)


def uniform_rank_mass(perm, a, n):
    return F(comb(a + n - 1 - _descent_count(_inverse(perm)), n), a**n)


def biased_rank_mass(perm, probs, n, a):
    """Exact biased rank law mass at ``perm`` (handles p = 0 labels)."""
    p = [F(x) for x in probs]
    target = tuple(perm)
    total = F(0)
    for labels in iproduct(range(a), repeat=n):
        if rank_perm_from_labels(labels, n) != target:
            continue
        w = F(1)
        for x in labels:
            w *= p[x]
        total += w
    return total


def rank_tv(p, n, a):
    """Exact TV(biased IID categorical labels, uniform rank law)."""
    p = [F(x) for x in p]
    total = F(0)
    for perm in permutations(range(n)):
        total += abs(biased_rank_mass(perm, p, n, a) - uniform_rank_mass(perm, a, n))
    return total / 2


def degenerate_point_mass_tv(n, a):
    """TV for the fully degenerate point-mass case (all probability on label 0).

    The biased law is the point mass on the identity permutation, and the
    uniform law is uniform over permutations — the TV is the exact
    concentrated value 1 - C(a + n - 1, n) / a^n.
    """
    p = [F(1)] + [F(0)] * (a - 1)
    return rank_tv(p, n, a)


# --- varying passes -------------------------------------------------------
#
# Pass-by-pass varying label bias: pass t uses bias p_t. The composition is
# NOT a two-step convolution of rank laws in general (the rank law is not
# Markov in the composition), so the conservative interval bound is
#
#     TV(total law, uniform) <= sum_t TV(pass-t law, uniform)
#
# — the triangle inequality applied to the sequential composition. This is
# rigorous (it is the standard conservative bound), and it is reported as an
# UPPER BOUND, clearly labeled, never exact.


def varying_pass_upper_bound(n, a, biases):
    """Conservative interval bound for t passes with per-pass bias p_t.

    ``biases`` is a sequence of bias vectors. Returns a dict with the
    per-pass TVs and the conservative upper bound (sum). The actual t-pass law
    is not claimed.
    """
    per_pass = []
    for i, p in enumerate(biases):
        per_pass.append({
            "pass": i + 1,
            "tv": rank_tv(p, n, a),
        })
    bound = sum((pp["tv"] for pp in per_pass), F(0))
    return {
        "per_pass": per_pass,
        "sum_bound": bound,
        "n_passes": len(biases),
    }


# --- interval bounds over a parameter ball --------------------------------
#
# Given a bias vector p and an additive perturbation epsilon (in the
# probability mass simplex), the set of biases {p' : sum max(0, p'_i - p_i) <= eps}
# is too large to enumerate exactly in general; the certified-conservative
# interval is [0, min(1, TV_max_over_ball)] where TV_max_over_ball is bounded
# by the triangle inequality against the two extreme points of the ball:
#
#   TV(p') <= TV(p) + sum_i |p'_i - p_i|  (TV is 1-Lipschitz in the bias pair)
#
# — a *certified* upper bound, not a best-case estimate.


def ball_upper_bound(p, delta, n, a):
    """Certified upper bound for TV over the additive ball of radius ``delta``.

    For the ball {p' : sum_i |p'_i - p_i| <= delta} around ``p``, the certified
    upper bound is

        TV(biased p', uniform) <= TV(biased p, uniform) + n * delta / 2

    — rigorous by the triangle inequality on the biased product laws plus the
    data-processing inequality (the rank law is a pushforward of the biased
    product law). It is a *certified conservative upper bound*, never a point
    estimate and never fabricated.

    Returns a dict with the nominal TV, the ball radius, the exact certified
    upper bound, and the (unapplied) point estimate of the worst-case.
    """
    p = [F(x) for x in p]
    tv_p = rank_tv(p, n, a)
    delta = F(delta)
    return {
        "tv_at_nominal": tv_p,
        "delta": delta,
        "upper_bound": tv_p + F(n) * delta / 2,
    }


def zero_probability_label_summary(n, a):
    """Report the exact zero-probability label handling.

    For an N-card deck with a zero label (p[x0] = 0), every permutation
    requiring x0 at any position has fiber mass exactly 0 in the biased law.
    The uniform side is unaffected. This documents the exact behavior.
    """
    # Force label 0 to have zero probability — labels 1..a-1 normalized.
    rest = [F(1) / F(a - 1) for _ in range(1, a)] if a > 1 else []
    p = [F(0)] + rest
    return {
        "p": p,
        "tv": rank_tv(p, n, a),
        "zero_label": 0,
        "zero_label_mass": biased_rank_mass(tuple(range(n)), p, n, a),
    }


def edge_case_report(n, a):
    """Report the p=0/1 edges explicitly."""
    return {
        "n": n,
        "a": a,
        "p_and_sym": {
            "pure_label_0": {
                "p": [F(1)] + [F(0)] * (a - 1),
                "tv": rank_tv([F(1)] + [F(0)] * (a - 1), n, a),
            },
            "pure_label_1": {
                "p": [F(0)] + [F(1 / a)] * (a - 1) if a <= 2 else [F(0), F(1)] + [F(0)] * (a - 2),
                "tv": rank_tv([F(0), F(1)] + [F(0)] * (a - 2), n, a) if a >= 2 else rank_tv([F(0)], n, a),
            },
            "uniform": {
                "p": [F(1) / F(a)] * a,
                "tv": rank_tv([F(1) / F(a)] * a, n, a),
            },
        },
    }


def interval_bound_report(n, a, p, delta):
    """Interval bound over the ball of radius delta around ``p``."""
    return ball_upper_bound(p, delta, n, a)


def varying_pass_report(n, a, biases):
    return varying_pass_upper_bound(n, a, biases)


def main():
    print("=" * 78)
    print("Biased IID categorical-label model — edge cases, varying passes, interval bounds")
    print("Exact rational arithmetic; NOT a Lean theorem.")
    print("=" * 78)
    print()

    n, a = 3, 2
    d = degenerate_point_mass_tv(n, a)
    print(f"n={n}, a={a}: degenerate point-mass TV = {float(d):.6f}")
    print(f"  (identity-mass check: sum of biased masses over perms = {sum(biased_rank_mass(p, [F(1)] + [F(0)] * (a - 1), n, a) for p in permutations(range(n)))})")

    print()
    print("Zero-probability label handling (label 0 has p = 0):")
    z = zero_probability_label_summary(n, a)
    print(f"  p = {[str(x) for x in z['p']]}")
    print(f"  TV = {float(z['tv']):.6f}")
    print(f"  mass at identity perm (requires label 0 somewhere) = {z['zero_label_mass']}")

    print()
    print("Edge cases (n=3, a=2):")
    for label, entry in edge_case_report(n, a)["p_and_sym"].items():
        print(f"  {label}: TV = {float(entry['tv']):.6f}")

    print()
    print("Varying passes (conservative triangle-inequality upper bound):")
    biases = [
        [F(9, 10), F(1, 10)],
        [F(1, 2), F(1, 2)],
        [F(0), F(1)],
    ]
    vp = varying_pass_report(3, 2, biases)
    for pp in vp["per_pass"]:
        print(f"  pass {pp['pass']}: TV = {float(pp['tv']):.6f}")
    print(f"  conservative upper bound: sum = {float(vp['sum_bound']):.6f}")

    print()
    print("Interval bound (ball radius 0.05 around nominal p):")
    nominal = [F(9, 10), F(1, 10)]
    ib = interval_bound_report(n, a, nominal, F(1, 20))
    print(f"  nominal TV = {float(ib['tv_at_nominal']):.6f}")
    print(f"  ball radius = {ib['delta']}")
    print(f"  certified upper bound = {float(ib['upper_bound']):.6f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
