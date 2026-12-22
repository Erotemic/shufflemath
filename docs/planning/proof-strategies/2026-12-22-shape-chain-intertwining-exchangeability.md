# Shape-chain intertwining M_k P_k = P_k M_{k−1}: the exchangeability proof

**Date:** 2026-12-22. **Status:** PROVED informally (complete coupling
argument); exact over ℚ numerically at k = 4..7 (headline 10×50 table) and
k = 4..6 on the p=5/s=50 and p=4/s=20 tables. Advances open item (2) of the
ladder mechanism (`dev/human_shuffle_planner/shape_chain_int_ladder.py`) from
"proof sketch" to a complete informal proof. The Lean formalization (the
intertwining identity from the multivariate-hypergeometric marginal property)
remains the named follow-up.

## Setup: the uniform-component shape chain

Fix p piles of s cards each, a balanced routing table with identical rows
`cnts = (m,)*p` (`p·m = s`). The shape chain `M_k`
(`l2_overlap_chain.membership_chain_shapes`) is exact under the batch's
**uniform component** (within-pile positions uniform); its residual mass
(1−α ≈ 1.85% at s=50, r=16) is the separate telescope term and is not part of
this statement.

A state is a **shape** λ = (g_1 ≥ ⋯ ≥ g_r), a partition of k: the k batch
cards' pile memberships, where each part is a maximal same-pile group and
groups sit in DISTINCT source piles. One routing round:

- each group i of g_i cards draws a destination-count vector
  `c_i ~ MH(s; cnts; g_i)` — the multivariate hypergeometric
  `P(c) = Π_j C(cnts[j], c_j) / C(s, g_i)` (`_group_dest_dist`);
- the draws are **independent across groups** (distinct source piles,
  independent noise);
- the new shape is the sorted positive part-sum of `ν = Σ_i c_i`.

The removal kernel (`shape_chain_int_ladder.removal_kernel`) is
"remove one uniformly random card of the k":

    P_k[λ][μ] = Σ_{a : sort(λ − e_a) = μ} λ_a / k,

i.e. (#cards whose removal yields μ)/k, row-stochastic.

## Theorem (intertwining)

For every k ≥ 1, as matrices on shapes,

    M_k · P_k = P_k · M_{k−1},

equivalently, for all k-shapes λ and (k−1)-shapes μ,

    Σ_ν M_k[λ][ν] · P_k[ν][μ]  =  Σ_ν P_k[λ][ν] · M_{k−1}[ν][μ].

The left side is the law of **"route the k cards, then remove one"**; the
right side is the law of **"remove one, then route the remaining k−1"**. The
two have the same law on the final (k−1)-shape.

## Leave-one-out lemma (hypergeometric consistency)

Let `c ~ MH(s; cnts; g)` and let J be the destination of a uniformly random
card among the g drawn cards, so `P(J = j) = c_j / g`. Then

    c − e_J  ~  MH(s; cnts; g−1),

and this holds jointly with any independent draws of the other groups.

**Proof.** Represent the g drawn cards as a uniformly random g-subset S of the
source pile (s cards, cnts[j] of destination j); then c = c(S), the destination
count vector of S, and `P(c = ·) = MH(s; cnts; g)`. Let X be a uniformly
random element of S; its destination has law `P(dest(X) = j) = c_j(S)/g`. The
remaining set `S ∖ {X}` is a uniformly random (g−1)-subset: for any
(g−1)-subset T,

    P(S ∖ {X} = T) = Σ_{x ∉ T} P(S = T ∪ {x}) · P(X = x | S = T ∪ {x})
                   = (s − g + 1) · (1/C(s,g)) · (1/g) = 1/C(s, g−1),

using `C(s,g−1) = C(s,g)·g/(s−g+1)`. Its destination count vector is
`c(S ∖ {X}) = c(S) − e_{dest(X)} = c − e_J`, and since `S ∖ {X}` is a uniform
(g−1)-subset, `c − e_J ~ MH(s; cnts; g−1)`. The case g = 1 is included (the
empty vector ~ MH(s; cnts; 0)). ∎

(Sanity check, s=3, cnts=(2,1), g=2: `MH` gives c=(2,0) w.p. 1/3, (1,1) w.p.
2/3; removing a uniform card gives (1,0) w.p. 1/3 + 2/3·1/2 = 2/3 and (0,1)
w.p. 1/3 — exactly `MH(3; (2,1); 1)`.)

## Proof of the intertwining (coupling)

Both experiments remove one uniformly random card of the k; they differ only in
whether the removal happens before or after the routing. Write the removal as
a two-stage choice: pick the losing group i with probability g_i/k (the card's
source group), then pick a uniformly random card of that group.

**Experiment A (route, then remove).** Each group draws `c_i ~ MH(s; cnts; g_i)`
independently; the routed occupancy is `ν = Σ_i c_i`; a uniform card is
removed, landing in group i (prob. g_i/k) and destination
`J_i ~ c_{i,·}/g_i`. The final occupancy is

    ν − e_{J_i} = (c_i − e_{J_i}) + Σ_{l ≠ i} c_l.

**Experiment B (remove, then route).** A uniform card is removed; it is in
group i (prob. g_i/k), so group i drops to g_i − 1 cards. The k−1 cards are
routed: group i draws `c_i′ ~ MH(s; cnts; g_i − 1)`, the other groups draw
`c_l ~ MH(s; cnts; g_l)`, independently. The final occupancy is

    c_i′ + Σ_{l ≠ i} c_l.

**Conditional on the losing group i**, Experiment A's final occupancy is
`(c_i − e_{J_i}) + Σ_{l≠i} c_l` with `c_i − e_{J_i} ~ MH(s; cnts; g_i − 1)`
(leave-one-out lemma) and the `c_l`, `l ≠ i`, unchanged and independent of
`c_i`; Experiment B's is `c_i′ + Σ_{l≠i} c_l` with `c_i′ ~ MH(s; cnts; g_i − 1)`
independent of the `c_l`. The two conditional laws are **identical** (same
independent components, same marginals). Mixing over i with weights g_i/k —
the same weights in both experiments — gives identical unconditional laws on
the final occupancy vector, hence on its sorted positive part-sums, i.e. on
the final (k−1)-shape. Therefore for all λ, μ the two kernel compositions
agree: `M_k P_k = P_k M_{k−1}`. ∎

The groups' independence (distinct source piles) is exactly what makes the
leave-one-out apply to one group while the others are untouched; the balanced
identical-row table is what makes every group's law the same `MH(s; cnts; ·)`
family, so the lemma applies uniformly.

## Consequence (ladder theorem, both legs)

With the injectivity leg already proved
(`2026-12-22-removal-kernel-full-rank.md`: rank P_k = p(k−1) for all k), the
intertwining gives `(M_k − λ)^n P_k = P_k (M_{k−1} − λ)^n` with P_k injective,
so every eigenvalue of M_{k−1} is an eigenvalue of M_k with at least its
multiplicity: χ_{k−1} | χ_k over ℚ, `spec(M_k) = spec(M_{k−1}) ⊎ roots(R_k)`
with `R_k = Q_k/Q_{k−1}`, and ρ_k the top-modulus root of R_k. The ladder
theorem is now proved informally on both legs; the remaining work is the Lean
formalization.

## Caveats and scope

- **Uniform component only.** `M_k` is the uniform-component shape chain; the
  residual (1−α) mass is the telescope term (increment 3 / A2 residual leg) and
  is not covered. The intertwining is a statement about `M_k` as defined.
- **Balanced identical-row tables.** The proof uses `cnts = (m,)*p` (every
  group's law in the same MH family) and groups in distinct source piles
  (independence). The numerically verified tables (10×50, 5×50, 4×20) satisfy
  these.
- **k ≥ 2.** The k=1 case is trivial (P₁ = [1]).

## Verification evidence

- Exact over ℚ: `M_k P_k = P_k M_{k−1}` at k = 4..7 (headline 10×50 table) and
  k = 4..6 at p=5/s=50/m=10 and p=4/s=20/m=5
  (`tests/test_shape_chain_int_ladder.py::TestRemovalKernel`).
- Leave-one-out lemma spot-checked by hand at s=3, cnts=(2,1), g=2 (above).
- Injectivity leg (rank P_k = p(k−1)): proved and pinned k=2..13
  (`2026-12-22-removal-kernel-full-rank.md`).

## Remaining open items

- (2, Lean) formal proof of the intertwining from the multivariate-
  hypergeometric marginal property.
- (3) the C_k growth law for ρ_k on the new-card quotient ℚ^{p(k)}/im P_k
  (cumulant/Schur argument); "the growth law needs a proof, not more points."