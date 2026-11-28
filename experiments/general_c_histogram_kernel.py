"""Independent exact-rational brute-force verification of the general-c
histogram-level exchange kernel (the semantics in `Shufflemath/FiniteDeck/
MultivariateVandermonde.lean`): row-sum 1, piK = pi, and total mass = 1.

The semantics are mirrored from the landed Lean definitions, not derived from
them:

- carrier `validHistSetC c m r`: X = (X_0..X_{c-1}) with ∑ X_j = m and X_j ≤ r_j
  (values are automatically ≤ m);
- `validHistPiC c m r X = (∏_j choose(r_j, X_j)) / choose(Σ r, m)`;
- `histogramTransitionC c m r k X Y = ∑ a with total k, ∑ b with total k,
    [if Y_j = X_j - a_j + b_j ∀j then
       (∏_j choose(X_j, a_j) * choose(r_j - X_j, b_j)) / D]`,
  D = choose(m, k) * choose(Σ r - m, k).
"""
from fractions import Fraction
from itertools import product
from math import comb


def valid_histograms(c, m, r):
    """All X with ∑ X_j = m and X_j ≤ r_j (each ≤ m automatically)."""
    results = []

    def rec(j, remaining, current):
        if j == c:
            if remaining == 0:
                results.append(tuple(current))
            return
        limit = min(remaining, r[j])
        for x in range(limit + 1):
            current.append(x)
            rec(j + 1, remaining - x, current)
            current.pop()

    rec(0, m, [])
    return results


def carriers_total_k(c, k):
    """All a : tuple of length c with ∑ a_j = k (each ≤ k automatically)."""
    results = []

    def rec(j, remaining, current):
        if j == c:
            if remaining == 0:
                results.append(tuple(current))
            return
        limit = min(remaining, k)
        for x in range(limit + 1):
            current.append(x)
            rec(j + 1, remaining - x, current)
            current.pop()

    rec(0, k, [])
    return results


def valid_pi(c, m, r, X):
    numerator = 1
    for j in range(c):
        numerator *= comb(r[j], X[j])
    total = sum(r)
    return Fraction(numerator, comb(total, m))


def D_universal(c, m, r, k):
    total = sum(r)
    return comb(m, k) * comb(total - m, k)


def kernel(c, m, r, k, X, Y):
    total = sum(r)
    D = D_universal(c, m, r, k)
    if D == 0:
        # Lean Rat division by zero is 0: every summand is 0.
        return Fraction(0)
    acc = Fraction(0)
    for a in carriers_total_k(c, k):
        for b in carriers_total_k(c, k):
            check = all(Y[j] == X[j] - a[j] + b[j] for j in range(c))
            if not check:
                continue
            numerator = 1
            for j in range(c):
                numerator *= comb(X[j], a[j]) * comb(r[j] - X[j], b[j])
            acc += Fraction(numerator, D)
    return acc


def verify(c, m, r, k, verbose=False):
    """Returns (maxima) of row-sum, piK - pi, mass-mass-1."""
    assert m <= sum(r)
    assert k <= m
    assert k <= sum(r) - m
    carrier = valid_histograms(c, m, r)
    # total mass
    total_mass = sum(valid_pi(c, m, r, X) for X in carrier)
    # row-sum (per source X)
    row_sums = [sum(kernel(c, m, r, k, X, Y) for Y in carrier) for X in carrier]
    row_sum_max = max(abs(s - 1) for s in row_sums)
    # piK = pi (per target Y)
    drift = 0
    for Y in carrier:
        piY = valid_pi(c, m, r, Y)
        lhs = sum(valid_pi(c, m, r, X) * kernel(c, m, r, k, X, Y) for X in carrier)
        drift = max(drift, abs(lhs - piY))
    # mass drift
    mass_drift = abs(total_mass - 1)
    if verbose:
        print(f"c={c} m={m} r={r} k={k}: carrier={len(carrier)} "
              f"row-sum-max-drift={row_sum_max} "
              f"piK-pi-max-drift={drift} mass-drift={mass_drift}")
    return {
        'row_sum_max_drift': row_sum_max,
        'piK_pi_max_drift': drift,
        'mass_drift': mass_drift,
        'carrier_size': len(carrier),
    }


def main():
    cases = [
        # (c, m, r, k) — every legal case
        (2, 2, [2, 2], 1),
        (2, 2, [2, 2], 2),
        (2, 3, [3, 3], 1),
        (2, 3, [3, 3], 2),
        (3, 2, [2, 1, 1], 1),
        (3, 2, [2, 1, 1], 2),
        (3, 3, [2, 1, 1], 1),  # right-pile regime (1 card, k=2 infeasible) — skip if illegal
        (3, 3, [2, 1, 1], 2),  # k=2 > right pile (1) — should be infeasible
        (4, 3, [2, 1, 1, 1], 2),
        (3, 2, [3, 3, 2], 1),
        (3, 2, [2, 2, 2], 1),
        (3, 4, [3, 3, 2], 2),
    ]
    for c, m, r, k in cases:
        total = sum(r)
        right_pile = total - m
        if k > m or k > right_pile:
            print(f"SKIP c={c} m={m} r={r} k={k} (k>right pile {right_pile})")
            continue
        verify(c, m, r, k, verbose=True)


if __name__ == '__main__':
    main()
