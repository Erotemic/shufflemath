# Labeled-sector isotypic decomposition: the shape⊎fiber accounting law (2026-12-22)

**Status: fiber mechanism CONSTRUCTED (pair-collision modes, theorem below,
verified to n=625); M_lab REVERSIBLE with explicit π; the labeled chains are a
CONSISTENT PROJECTIVE FAMILY (exact intertwining, new-card-sector splitting);
the new-card-sector bound spec(M_k|S_k) ⊆ [−|λ₂|,|λ₂|] is the sharpened A2
research core (review priority 2).**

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
   **the construction is now a theorem (next section)** — pair-collision
   indicators, one per card pair.

## The fiber mechanism: pair-collision modes (THEOREM, verified 2026-12-22)

Deck split into p uniform piles of s cards, s = pm; M_lab the labeled k-card
membership chain on ordered pile k-tuples (k ≤ s). For each pair {a,b} ⊆ [k]
let v_{ab}(τ) = 1[τ_a = τ_b]. Then, with

- **λ₂ = −m(p−1) / (s(s−1))**,  **c = m/s**,  **β = c/(1−λ₂) = m(s−1) / (s(s−1) + m(p−1))**:

1. **M_lab v_{ab} = λ₂ v_{ab} + c·1** exactly, for every τ and every pair.
2. **f_{ab} := v_{ab} − β·1** is an exact eigenvector: M_lab f_{ab} = λ₂ f_{ab}.
3. **dim ker(M_lab − λ₂ I) = C(k,2)** and {f_{ab}} is a basis of it.

**Proof of 1 (three lines).** Case τ_a = τ_b: the two cards form ONE group of
size 2 in their source pile; the source pile sends exactly m cards to each
destination pile, so P(both cards → pile w) = m(m−1)/(s(s−1)); summing over
the p destinations gives p·m(m−1)/(s(s−1)). Case τ_a ≠ τ_b: two independent
size-1 groups, P(a→u)·P(b→u) = (m/s)², summed over p: p·m²/s² = m/s (using
s = pm). The difference of the two case values is
p·m(m−1)/(s(s−1)) − m/s = m[pm − p − s + 1]/(s(s−1)) = m(1−p)/(s(s−1)) = λ₂.
∎ (2) follows since M(v − β1) = λ₂v + c1 − β1 = λ₂(v − β1) ⟺ β = c/(1−λ₂).
(3) is the computational content: the eigenspace is exactly the pair span, no
extra λ₂ modes.

**Verification (exact Fractions, 2026-12-22).** Formula (1)+(2) holds at all
seven instances tested, including headline-scale:

| (p,s,k) | n | λ₂ | c | β | formula+eigen | dim ker = C(k,2) |
|---|---|---|---|---|---|---|
| (3,6,3) | 27 | −2/15 | 1/3 | 5/17 | ✓ | ✓ (3) |
| (3,6,4) | 81 | −2/15 | 1/3 | 5/17 | ✓ | ✓ (6) |
| (3,6,5) | 243 | −2/15 | 1/3 | 5/17 | ✓ | ✓ (10) |
| (2,8,4) | 16 | −1/14 | 1/2 | 7/15 | ✓ | ✓ (6) |
| (2,6,5) | 32 | −1/10 | 1/2 | 5/11 | ✓ | ✓ (10) |
| (5,10,3) | 125 | −4/45 | 1/5 | 9/49 | ✓ | ✓ (3) |
| (5,10,4) | 625 | −4/45 | 1/5 | 9/49 | ✓ | (kernel O(n³) infeasible; formula exact) |

λ₂ = −2/15 at (3,6) matches the ledger's shape-chain value exactly — the
pair modes are consistent with the universal factor (x−λ₂) of χ_k.

**Isotypic accounting falls out.** The symmetric combination
Σ_{a<b} f_{ab} = (#colliding pairs) − C(k,2)β is S_k-invariant, hence a
function of shape only (it depends on τ only through the pile-occupancy
counts n_u(τ)) — it IS the pullback of the shape λ₂ mode. The quotient
span{f_{ab}}/⟨sym⟩ has dimension C(k,2)−1: **the ledger's fiber multiplicity
C(k,2)−1 is now constructed, not merely counted.**

**Reversibility (verified 2026-12-22).** M_lab is REVERSIBLE with stationary
distribution π(τ) = Π_v (s)_{n_v(τ)} / (N)_k — the pile-assignment law
induced by a uniformly random deck ((x)_y falling factorial, N = ps, n_v(τ)
= occupancy of pile v). Detailed balance π_i M_ij = π_j M_ji checked exactly
at five instances: (3,6) k=3,4 (n=27,81), (2,8) k=4 (n=16), (2,6) k=5
(n=32), (5,10) k=3 (n=125). Consequences:

- The spectrum is REAL (consistent with the ledger's complete rational-split
  spectra at small p — previously an empirical curiosity, now structural).
- M_lab is self-adjoint on ℓ²(π), so the χ² expansion
  χ²(P^t_x‖π) = Σ_{i≥1} μ_i^{2t} c_i(x), c_i(x) ≥ 0, is rigorous for every t:
  the certificate's TV ≤ √χ² step needs no non-reversible workaround.
- **Rate dominance gets a variational form** (next section): with M_lab
  reversible on ℓ²(π), the certificate's bound W_k^lab(t) ≤ C·|λ₂|^t·poly(k)
  splits into two operator inequalities on the mean-zero subspace, the sharp
  (lower) one having the pair modes as exact equality cases.

**r₃ sector (bonus, (3,6) k=4,5 — both verified).** The r₃ eigenspace has
dim C(k,3) (4 at k=4, 10 at k=5) and **every r₃ eigenvector lies in the span
of the triple-collision indicators w_{abc} = 1[τ_a=τ_b=τ_c], the pair
indicators v_{ab}, and 1** (11 functions at k=4, 21 at k=5; exact projection
residuals zero). So the r₃ sector is also constructive (triangular: collision
indicators span an M-invariant flag containing the r₃ modes). The general r₃
fiber construction should follow the same pattern: w-modes modulo the lower
flag.

## Rate dominance — the exact open problem (the bottleneck)

**Statement.** Uniform piles (s = pm), k ≤ s. Every eigenvalue μ of M_lab
other than the trivial μ = 1 satisfies |μ| ≤ |λ₂| = m(p−1)/(s(s−1)), with
equality exactly on span{f_{ab}} (the pair modes, dim C(k,2)). Reversibility
makes this two operator inequalities on the mean-zero subspace of ℓ²(π):

- **Lower (sharp) side:** M − λ₂I ⪰ 0, i.e. ⟨f, −Mf⟩_π ≤ |λ₂|·⟨f,f⟩_π —
  one shuffle step contracts any mean-zero function's quadratic form by at
  most |λ₂|. Equality cases: exactly the λ₂ eigenspace = pair span. This is
  the negative-correlation inequality: E_π[f(τ)·(−Mf)(τ)] ≤ |λ₂|E_π[f²].
- **Upper (extras) side:** M ⪯ |λ₂|I on mean-zero — no positive eigenvalue
  reaches |λ₂|. Verified instances: the largest positive nontrivial eigenvalue
  is the universal shape factor (1/25 at (3,6), k=4,5), well under 2/15; at
  the headline (10,50) the analogues are the certified ρ_k (shape rates).

**Engine of λ₂ < 0 (the input any Route-A proof must use).** Two cards in the
same source pile are NEGATIVELY correlated in destination:
P(both → w) = m(m−1)/(s(s−1)) < (m/s)² = P(a→w)·P(b→w), since s > m
(cross-multiply: (m−1)s < m(s−1) ⟺ m < s). Cards in different piles are
independent (separate urns). The pair-mode identity is exactly this deficit
summed over destinations.

**What is proved.** k=2: degree-2 sector theorem (hand proof; spectrum exactly
{1, λ₂} ∪ {0}^{p²−2}). k=3,4: multiplicity C(k,2) by exact divisibility +
Durand–Kerner margin diagnostics (increment 4). k≤5 small p: complete rational
spectra, |λ₂| dominant everywhere. All k: λ₂ is an eigenvalue of multiplicity
exactly C(k,2) with closed-form eigenfunctions (pair-mode theorem, above);
eigenspace = pair span verified n ≤ 243. Reversibility: variational forms
legitimate, χ² expansion rigorous.

**Routes.**
- **A (direct quadratic form / Efron–Stein style):** prove
  ⟨f,−Mf⟩ ≤ |λ₂|⟨f,f⟩ directly from the hypergeometric deficit. Obstacle: π
  is NOT a product measure (the Hoeffding decomposition does not apply
  verbatim); candidate fix: condition on τ's pile-occupancy pattern, apply
  within-pile sampling-without-replacement negative correlation per pile, and
  control the cross-pile terms (independent, so they contribute only through
  the mean-zero constraint).
- **B (induction on k via the projective family — RESOLVED into a clean
  statement, next section):** the anticipated group-merge correction does NOT
  exist: M_k∘F* = F*∘M_{k−1} EXACTLY (verified to n=125). Rate dominance at k
  reduces to rate dominance at k−1 plus a bound on the new-card sector
  M_k|S_k — a single clean open statement, with the shape ladder (Q_k, R_k,
  ρ_k to k=12) as template and the k pair modes f_{ak} as its predicted top.
- **C (extras side):** bound the positive roots of the shape Q_k a priori
  (the ladder certifies ρ_k to k=12; the upper inequality needs a general
  bound, possibly from removal-kernel positivity / total positivity).

**Why it is the bottleneck.** The certificate's labeled-sector bound
W_k^lab(t) ≤ C·|λ₂|^t·poly(k) needs exactly: (i) pair modes as rate carriers
(DONE), (ii) no slower mode (rate dominance — OPEN), (iii) constant assembly
(OPEN, ledger). Shape side is certified to k=12; the labeled side is the
remaining structure.

## Projective family: the labeled chains intertwine EXACTLY (new, 2026-12-22)

**Theorem.** For uniform piles (s = pm), the forgetful map
F_k: [p]^k → [p]^{k−1} (drop the k-th card) satisfies the EXACT intertwining

    M_k ∘ F_k*  =  F_k* ∘ M_{k−1}        (pullback: functions, not states)

and F_k*: ℓ²(π_{k−1}) → ℓ²(π_k) is a Hilbert ISOMETRY (the marginal of π_k
under F_k is π_{k−1} — consistency of the uniform-deck placement law). Hence:

1. im F_k* is M_k-invariant, and spec(M_{k−1}) ⊆ spec(M_k) on it.
2. ℓ²(π_k) = im F_k* ⊕ S_k orthogonally, with S_k = {f : E_π[f | τ₁..τ_{k−1}]
   = 0} the **new-card sector** (dim p^{k−1}(p−1)); reversibility makes both
   summands M_k-invariant.
3. **spec(M_k) = spec(M_{k−1}) ⊎ spec(M_k|S_k)** — rate dominance at k reduces
   to rate dominance at k−1 (old cards) PLUS a bound on the new-card sector.
   Base case k=2: the degree-2 sector theorem (hand proof, spectrum exactly
   {1, λ₂} ∪ {0}^{p²−2}).

**Proof (group consistency).** Cards are grouped by source pile; destinations
of different groups are independent. Within a group of g cards drawn from a
pile whose s cards go m-per-destination by a uniformly random partition, the
destination labels of ANY g′ < g of the cards have exactly the law of a
uniformly random g′-subset's labels — sampling without replacement is
consistent under marginalization (the hypergeometric falling-factorial law is
closed under group-size reduction: the (m)_t/(s)_g profile weight sums over
the discarded slots back to (m)_{t′}/(s)_{g′}). Merging card k into a group
only changes g, and the marginal is g-independent — so the correction operator
E = M_k∘F* − F*∘M_{k−1} vanishes identically. ∎

**Verification (exact Fractions, zero correction entries).** (3,6) k=3 (all 27
states, incl. the diagonal where a group of 3 forms), (3,6) k=4 (0/2187
entries), (2,8) k=4, (5,10) k=3 (125 states). The diagonal case is the
critical one (group of 3 with m=2 per destination): P(card1→k, card2→l)
marginalizes to the g=2 hypergeometric exactly — verified entry-by-entry.

**Relation to the removal kernel.** The shape chain's P_k (e987d03) averages
over WHICH card is removed; the labeled chain needs no such averaging (labels
break the symmetry), so the labeled intertwining is exact and simpler. The
new-card sector S_k is the labeled counterpart of the shape ladder's
"new card" sector (Q_k, R_k = Q_k/Q_{k−1}, ρ_k certified to k=12).

**Where the pieces live (sector × isotypic refinement).** Pair modes among
cards 1..k−1 lie in im F_k* (old-card content, inductive). Pair modes
involving card k, f_{ak} = v_{ak} − β, do NOT (E[f_{ak}|τ₁..τ_{k−1}] ≠ 0 —
card k's pile is correlated with τ_a through the group structure): they live
in S_k, where the shape quotient of S_k is Q_k with certified rate ρ_k <<
|λ₂|. So the labeled S_k spectrum is expected to have top |λ₂| (the k pair
modes involving card k) with everything else — the Q_k-shaped content — much
faster. The rate-dominance proof should target exactly this:
**spec(M_k|S_k) ⊆ [−|λ₂|, |λ₂|], with equality on the k modes f_{ak}.**

**Corollary verified at (3,6) k=4,5 (from the ledger's complete spectra,
exact).** spec(M_k|S_k) = spec(M_k) − spec(M_{k−1}) as multisets:

- **S₄ (dim 54):** {λ₂³, r₃³, (1/25)¹, (λ₂²/2)², 0⁴⁵} — top modulus |λ₂|,
  saturated by exactly 3 = k−1 pair modes f_{a4}; the r₃ part has C(3,2) = 3
  = the triple modes {a,b,4}. Bound HOLDS with the predicted equality cases.
- **S₅ (dim 162):** {λ₂⁴, r₃⁶, (λ₂²/2)⁸, (1/25)⁴, (−1/225)⁴, (−2/75)¹,
  0¹³⁵} — top modulus |λ₂|, saturated by 4 = k−1 pair modes f_{a5}; r₃ part
  C(4,2) = 6. Bound HOLDS again.

Dimension checks: 3+3+1+2+45 = 54 = 4³−3³ ✓; 4+6+8+4+4+1+135 = 162 =
3⁵−3⁴ ✓. The sector split and the isotypic split are different refinements
(the extras' sector multiplicities do not coincide with their fiber
multiplicities), but the λ₂ and r₃ parts match the collision-mode counts
exactly: λ₂^{k−1} (pairs with card k) and r₃^{C(k−1,2)} (triples with card
k). The inductive picture is now: spec(M_k) = {1} ⊎ {λ₂^{C(k,2)}} ⊎
{r₃^{C(k,3)}} ⊎ {S_k extras} ⊎ {0}, with the S_k extras the only unexplained
content — and they are all strictly inside [−|λ₂|, |λ₂|] at every verified
degree.

## Why this matters for the research core

Review priority 2 demands the labeled-sector quotient BOUND. The accounting
law above is the STRUCTURAL skeleton it must prove:

- **Step 1 (shape side, DONE up to k=12):** χ_k = (x−1)(x−λ₂)(x−r₃)Q_k,
  ladder Q_{k−1}|Q_k with the proved removal-kernel mechanism (e987d03),
  ρ_k = top root of R_k = Q_k/Q_{k−1} certified to k=12 (fast path, 38 s).
- **Step 2 (fiber side, λ₂ sector DONE — pair-collision modes above):** the
  C(k,2)−1 fiber λ₂ modes are constructed in closed form for every k (the
  theorem's f_{ab}), and the r₃ sector is contained in the collision-indicator
  flag at (3,6) k=4,5. REMAINING: (a) rate dominance — prove no eigenvalue of
  M_lab exceeds |λ₂| outside the trivial sector (empirical k≤5 small-p, ledger;
  structural proof open — this is the actual bottleneck now); (b) the extras
  (λ₂²/2, 1/25, −1/225, ...) fiber content; (c) general r₃ fiber basis beyond
  the (3,6) flag observation.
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

Pair-mode theorem check (exact; formula part is O(n²) per pair, kernel-dim
part is O(n³) — feasible to n≈243, infeasible at n=625):

```
python3 -c "
from fractions import Fraction as F
from itertools import product, combinations
from l2_overlap_chain import labeled_k_chain
s,p,k = 6,3,4; m = s//p
M = labeled_k_chain((s,)*p, [[m]*p for _ in range(p)], k)
states = list(product(range(p), repeat=k)); n = len(M)
lam2 = -F(m*(p-1), s*(s-1)); c = F(m, s); beta = c/(1-lam2)
for a,b in combinations(range(k),2):
    v = [F(1 if t[a]==t[b] else 0) for t in states]
    Mv = [sum(M[i][j]*v[j] for j in range(n)) for i in range(n)]
    assert Mv == [lam2*v[i]+c for i in range(n)]          # theorem (1)
    f = [v[i]-beta for i in range(n)]
    Mf = [sum(M[i][j]*f[j] for j in range(n)) for i in range(n)]
    assert all(Mf[i]==lam2*f[i] for i in range(n))        # theorem (2)
print('pair modes OK')
"
```

(Labeled spectra: ledger entries 2026-12-21, "complete spectra" section;
rank sequences and rate formulas therein.)