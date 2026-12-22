# Labeled-sector isotypic decomposition: the shape⊎fiber accounting law (2026-12-22)

**Status: data-backed structural law (k=4,5 at (p,s)=(3,6)); general-k proof is
the A2 research core (review priority 2).**

## The object the certificate needs

The TV bound needs an upper bound on the **labeled** W_k radius (the
degree-k membership chain on ordered pile k-tuples, p^k states), not the
shape-chain rate. The shape chain is an exact lumping (pushforward), so
spec(shape M_k) ⊆ spec(labeled M_k) as multisets (shape multiplicity ≤
labeled multiplicity, eigenvalue by eigenvalue). The gap between them —
the **fiber** — was previously unaccounted. This note pins the accounting at
two instances and states the law.

## Verified accounting, (p,s) = (3,6), m = 2

Labeled spectra from the ledger's complete rational-root enumeration
(k≤5, all split over ℚ, exact):

- **k=4, rank 14:** {1¹, λ₂⁶, r₃⁴, (1/25)¹, (λ₂²/2)²}, λ₂ = −2/15, r₃ = 1/45.
- **k=5, rank 41:** {1¹, λ₂¹⁰, r₃¹⁰, (λ₂²/2)¹⁰, (1/25)⁵, (−1/225)⁴, (−2/75)¹},
  zeros 202.

Shape spectra computed exactly this session (`membership_chain_shapes` +
Faddeev–LeVerrier, exact rationals):

- **Shape M₄:** χ₄ = (x−1)(x−λ₂)(x−r₃)·x·(x−1/25) — spectrum
  {1, λ₂¹, r₃¹, (1/25)¹, 0¹}. (The universal-factor division FAILS if the
  divisor orientation is wrong — `_char_poly` returns DESCENDING coefficients,
  the (x−r) divisor is [1, −r]; recorded because the first probe walk got this
  wrong and the assert caught it.)
- **Shape M₅:** χ₅ = (x−1)(x−λ₂)(x−r₃)·x²·(x−1/25)·(x+2/75) — spectrum
  {1, λ₂¹, r₃¹, 0², (1/25)¹, (−2/75)¹}. (Q₅ = x²(x² − x/75 − 2/1875),
  discriminant 1/225, roots (1/75 ± 1/15)/2 = {1/25, −2/75}.)

**Fiber = labeled − shape (exact multiset subtraction):**

| rate | k=4 labeled | k=4 shape | k=4 fiber | k=5 labeled | k=5 shape | k=5 fiber |
|---|---|---|---|---|---|---|
| 1 | 1 | 1 | 0 | 1 | 1 | 0 |
| λ₂ | 6 | 1 | **5 = C(4,2)−1** | 10 | 1 | **9 = C(5,2)−1** |
| r₃ | 4 | 1 | **3 = C(4,3)−1** | 10 | 1 | **9 = C(5,3)−1** |
| λ₂²/2 | 2 | 0 | 2 | 10 | 0 | 10 |
| 1/25 | 1 | 1 | 0 | 5 | 1 | 4 |
| −1/225 | 0 | 0 | 0 | 4 | 0 | 4 |
| −2/75 | 0 | 0 | 0 | 1 | 1 | 0 |
| 0 | 67 | 1 | 66 | 202 | 2 | 200 |

Rank check: k=4: 1 + 6 + 4 + 1 + 2 = 14 ✓; fiber 5+3+2+66 = 76 = 81−1−4 ✓.
k=5: 1+10+10+10+5+4+1 = 41 ✓; fiber 9+9+10+4+4+200 = 236 = 243−1−6 ✓.

## The law (conjecture, data at k=4,5)

1. **j-collision rates split as C(k,j) = 1 (shape) + (C(k,j)−1) (fiber).**
   λ₂ fiber multiplicity C(k,2)−1 and r₃ fiber multiplicity C(k,3)−1 hold at
   both instances. The shape contribution is exactly 1 by the universal
   factorization χ_k = (x−1)(x−λ₂)(x−r₃)·Q_k (verified k=2..12 at the
   headline, k=2..5 at (3,6) this session).
2. **The extras (λ₂²/2, 1/25, −1/225, −2/75, 14/1815, ...) have NO general
   formula** (ledger, still true) — but their shape/fiber SPLIT is now pinned
   at (3,6): λ₂²/2 is PURE fiber (0 shape at k=4,5); 1/25 and −2/75 are
   pure-shape-plus-fiber-mixed; −1/225 pure fiber.
3. **Consequence for the certificate:** the labeled W_k radius bottleneck is
   λ₂ at every verified degree (rate dominance, ledger), and its multiplicity
   C(k,2) is now DECOMPOSED: one shape mode + C(k,2)−1 fiber modes. The
   fiber modes are the S_k-isotypic content invisible to the shape quotient;
   a general-k proof must construct them (candidate mechanism: pair-collision
   modes, one per card pair, from the 2-card marginal chain — the ledger's
   degree-2 sector theorem is the k=2 case).

## Why this matters for the research core

Review priority 2 demands the labeled-sector quotient BOUND. The accounting
law above is the STRUCTURAL skeleton it must prove:

- **Step 1 (shape side, DONE up to k=12):** χ_k = (x−1)(x−λ₂)(x−r₃)Q_k,
  ladder Q_{k−1}|Q_k with the proved removal-kernel mechanism (e987d03),
  ρ_k = top root of R_k = Q_k/Q_{k−1} certified to k=12 (fast path, 38 s).
- **Step 2 (fiber side, NEW target):** construct the C(k,2)−1 fiber λ₂ modes
  and bound the remaining fiber spectrum. The degree-2 sector theorem
  (antisymmetric kernel, rank 2, hand proof) is the template; the general
  construction should ride the removal-kernel exchangeability argument.
- **Step 3 (assembly):** C(k,2)-fold λ₂ multiplicity vs the (n−1) constant —
  resolved in order via TV ≤ √χ²; exact constant tracking still open.

## Feasibility boundary (recorded so it is not re-walked)

Brute-force labeled chains at the headline p=10 are INFEASIBLE: p^k states,
O((p^k)^4) Fraction char-poly ops (k=3 ≈ 10^12 ops; three probes killed at
20–35 min). All labeled-sector results are small-p (p=2..6) plus structural
arguments. The general-k theorem is the only route.

## Reproduction

```
python3 -c "  # shape M_4, M_5 at (3,6) — exact
from l2_overlap_chain import membership_chain_shapes, _char_poly
sizes=(6,)*3; table=[[2]*3 for _ in range(3)]
for k in (4,5):
    shapes, mat = membership_chain_shapes(sizes, table, k)
    print(k, _char_poly(mat))   # DESCENDING coefficients
"
```
(Labeled spectra: ledger entries 2026-12-21, "complete spectra" section;
rank sequences and rate formulas therein.)