# A2 general rate theorem — statement, reduction structure, and attack plan

**Date:** 2026-12-22. **Status: NOT COMPLETE.** This document responds to
review priority 2 (`reviews/2026-12-21-progress-review.md`): state the target
theorem with explicit constants, record the data that tests it, give the
cluster-regime proof program, and isolate the k > K regime as the genuine
research core. Fragments live in the ledger addenda (Q1/Q2, corrected c_k
series), `2026-12-22-labeled-isotypic-decomposition.md`, and
`2026-12-22-rate-dominance-E-decomposition.md`; this note consolidates the
statement and the reductions.

## 1. Setup

Headline instance: dense balanced table `(50,)*10` (s = 50, p = 10, m = 5),
N = 500. Ideal round `P`: split into piles, r-pass a-shuffle (finite GSR) per
pile, recombine. `gamma = |lambda_2| = 9/490` — the degree-2 sector theorem
(RIGOROUS: rank 2, hand proof + exact verification at the headline table).

Shape ladder: `Q_k = chi_k / ((x-1)(x-lambda_2)(x-r_3))`,
`R_k = Q_k / Q_{k-1}`, `rho_k` = top-modulus root of `R_k` (the new-card
quotient rate; the ladder mechanism is proved informally — ledger addendum 8:
`chi_{k-1} | chi_k` over Q, `spec(M_k) = spec(M_{k-1}) n- roots(R_k)`,
quotient nondegenerate of degree `p(k) - p(k-1)` at every level).

## 2. The theorems

**Theorem G (shape-side decay — the review's target theorem).** There is an
explicit `c` with `rho_k <= (c/sqrt(s))^k` for all `k >= 2`. Candidate:
**c = 1.25** (covers the certified sup `c_12 = 1.169745` with margin; Q14 is
the discriminator — does the even subsequence creep toward `c_inf` or reverse).
All roots of `R_4..R_13` are real (exact Sturm); `rho_4..rho_13` certified to
12+ digits.

**Theorem RD (labeled-side rate dominance).** Every eigenvalue `mu != 1` of
the labeled chain `M_lab` satisfies `|mu| <= |lambda_2|`, equality exactly on
`span{f_ab}`. Status: pinned exactly at every instance with a rational
spectrum; Sturm-certified at `(3,6) k=6` and `(3,12) k=6` (in flight — closes
the degree-32-leftover gap enumeration could not handle). Proof open; see the
E-decomposition note (Route A) and the isotypic note (Routes B/C).

**Theorem T (residual telescope).** `R_{j+1} <= gamma R_j + delta`,
`delta = d_s(r)`. Status: CONJECTURAL. **Reduction observed 2026-12-22:** the
contraction factor `gamma` is a *deck-level spectral* claim — the within-pile
bias is a mean-zero deck deviation, and contracting it at the pair rate gamma
is exactly the deck-level rate dominance. So T does not stand apart from RD/G:
it inherits their open status. The flat assembly `R p d_s(r)` (no decay)
remains the safe fallback; it mirrors the Lean-proved 99-card structure
`q_X + (X+1)(d_50(r) + d_49(r))`.

**Theorem A (constant assembly).** `TV <= C gamma^R` with explicit `C`
(audit: `C ~ (n-1) ~ sqrt(dim degree-2)`). Status: OPEN (increment-4 item
(a)); the multiplicity laws (C(k,2) pair modes, k-1 sector lambda_2's per
level — pinned by `TestNewCardSectorDecomposition`) are the input data.

## 3. Reduction structure — what the certificate consumes

The chi-square assembly `TV <= sum_k sqrt(dim W_k) * (rate_k)^R + residual`
needs, per degree:

- **Degree 2 (pair modes):** rate `gamma` (rigorous), multiplicity/dimension
  -> Theorem A. This is the sole term needing many rounds; the review's
  "~143 rounds for a uniform gamma bound over the 10^489-point state space"
  is avoided by the sector decomposition.
- **Degree k >= 3, shape side:** rate `rho_k` -> Theorem G. With
  `rho_k <= (c/sqrt(s))^k`, the summand `C(N,k) p^k (c/sqrt(s))^{2kR}` is
  summable for any R >= 2 at the headline (checked: at R = 4, c = 1.25 the
  k = 100 term is ~10^-296).
- **Degree k >= 3, fiber extras:** the ladder's `R_k` strips only
  `{1, lambda_2, r_3}`, so pure-fiber extras (`lambda_2^2/2`, `-2/75`,
  `-1/225`, ...) are NOT bounded by Theorem G — they need Theorem RD plus
  multiplicity control. RD alone (extras <= lambda_2) is NOT sufficient for
  the sum (a lambda_2-rate extra with growing multiplicity diverges); the
  certificate needs extras strictly faster than lambda_2, decaying in k. In
  practice extras are far faster (at the headline `lambda_2^2/2 = 1.69e-4`
  vs `gamma = 0.0184`), but a general bound is open — this is the sector-extras
  piece of Route A/B.
- **Residual:** Theorem T (or the flat fallback).
- **High-degree tail (k > K):** see section 5.

## 4. Cluster-regime proof program (k <= K)

The review's mechanism, made precise against the verified engines:

1. **Singletons die.** A card alone in its source pile moves independently and
   uniformly (the group law's single-card marginal is `m/s = 1/p` for any
   group size — verified), so it contributes nothing new to degree-k modes;
   `W_1` is killed exactly.
2. **Pairs give the engine.** Same-source-group cards collide with excess
   exactly `lambda_2 = q_same - q_diff` (E-decomposition note section 2 —
   verified: the pair-mode eigenvalue IS the collision excess; `c = q_diff =
   m/s`). A cluster of size `a` contributes a sampling-without-replacement
   cumulant of order `s^{-(a-1)}`; pairs dominate.
3. **Target:** `rho_k <= C_k (1/sqrt(s))^k` with `C_k^{1/k}` bounded — via a
   cumulant expansion of the group laws on the new-card quotient
   `Q^{p(k)}/im P_k` (now known nondegenerate at every level — addendum 8),
   plus a Schur-test norm bound on the quotient operator. The corrected data
   (gentle decelerating c_k, NOT the float "explosive growth") is what the
   argument must reproduce; the ledger's "(ii) C_k bound: cumulant/Schur
   argument targeting the quotient M_k/im P_k" is the program.

## 5. The k > K regime — the genuine research core (isolated, per review)

For `k > K` (k a substantial fraction of s, or k ~ N), the cluster heuristic
breaks down: clusters overlap, the pair-dominance approximation fails, and the
combinatorial factors `C(N,k) p^k` blow up against whatever `C_k` growth the
cumulant argument allows. **This regime is the true research core of A2; it is
not tested by any existing computation** (the ladder stops at k = 13 with
s = 50; the labeled chain is infeasible beyond k = 6 at p = 3).

Attack plan:

1. **Extend the shape ladder** as far as feasible (Q14 in flight; Q15 queued)
   — each level tests Theorem G at one more degree and feeds `C_k` growth data
   to the cumulant argument. Sturm certification (the method validated this
   date) makes each level enumeration-free.
2. **Structural bound for large k:** the removal-kernel positivity / Route C
   total-positivity program, plus the projective-family induction (Route B:
   `spec(M_k) = spec(M_{k-1}) n- spec(M_k|S_k)`, intertwining proved, sector
   lambda_2 multiplicity k-1 pinned). Route B reduces the labeled side to the
   single sector bound `spec(M_k|S_k) subset [-|lambda_2|, |lambda_2|]`.
3. **State the wall honestly** if the regime resists: the certificate needs
   `C(N,k) p^k (c/sqrt(s))^{2kR}` summable, which at the headline holds for
   any bounded `c` — so the *certificate* may survive a k > K gap in the sharp
   constant even if Theorem G's sharpness is unresolved. Quantify exactly
   where the summability margin dies (it does not, at R >= 4, c <= 7 by the
   ledger's Q2 analysis) and prove that.

## 6. Data (rigorous, headline 10x50, s = 50)

| k | rho_k (certified) | c_k |   k | rho_k (certified) | c_k |
|---|---|---|---|---|---|
| 4 | 4.10359405178e-4 | 1.006413 | 9  | 2.26648944859e-8 | 1.000184 |
| 5 | 1.84216972271e-5 | 0.799008 | 10 | 1.10739237984e-8 | 1.132179 |
| 6 | 1.07806554401e-5 | 1.050975 | 11 | 9.09618759946e-10 | 1.065524 |
| 7 | 6.16321861155e-7 | 0.916885 | 12 | 4.20023262281e-10 | **1.169745** |
|   |                   |     | 13 | 3.963897343e-11  | 1.120316 |

Even k: 1.006413 -> 1.050975 -> 1.092721 -> 1.132179 -> 1.169745 (increments
decelerating). Odd k: 0.799008 -> 0.916885 -> 1.000184 -> 1.065524 ->
(1.120316 at 13). Parity oscillation, both subsequences rising, even-odd gap
shrinking (0.207 -> 0.049 at k=12,13). Fixed c <= 1.1 refuted (c_12 by 6.3%).
Q2 (TV summability) secure for any c_k bounded below ~7. **Q14 pending**
(in flight): records c_14 — the discriminator.

## 7. Status and next steps

**NOT COMPLETE.** Certified intervals unchanged: N=500 eps=1/1000 [330,
230496] s (~698x); eps=1/100 [330, 190476] s (~577x); N=1000 [1260, 1705276]
/ [1260, 1417156]; N=503 cap=47 [6713/10, 425616.48] / [6713/10, 514248.813];
N=99 [33, 482] / [33, 296]; N=52 [15, 269] / [15, 434]; N=100 [33, 305] /
[33, 482]; N=6 [9, 24] / [9, 33]; N<=4 OPTIMAL.

Next: (1) Q14 -> record c_14 (Theorem G discriminator); (2) Sturm k=6
certifications land -> pin (closes the leftover gap; first enumeration-free
eigenvalue BOUNDS at degree 32); (3) cluster-regime cumulant/Schur argument
(section 4); (4) k > K isolation (section 5); (5) Theorem A constant assembly;
(6) Theorem T after RD/G (reduction observed); (7) Lean formalization of the
ladder mechanism + intertwining.