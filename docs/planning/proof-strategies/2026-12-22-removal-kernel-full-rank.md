# Removal-kernel full-column rank: rank P_k = p(k−1) for ALL k

**Date:** 2026-12-22. **Status:** PROVED (complete informal proof; exact
numerical verification extended to match). Closes open item (1) of the ladder
mechanism in `dev/human_shuffle_planner/shape_chain_int_ladder.py` — the
injectivity leg of the ladder theorem.

## Setup

Fix k ≥ 1. The removal kernel `P_k` (production code: `removal_kernel` in
`shape_chain_int_ladder.py`) has rows indexed by the partitions λ of k
(p(k) of them) and columns by the partitions μ of k−1 (p(k−1) of them):

    P_k[λ][μ] = (1/k) · Σ_{a : λ_a ≥ 1, sort(λ − e_a) = μ} λ_a,

where `sort(λ − e_a)` decreases row a by one and re-sorts descending, dropping
zero rows. Physical reading: remove one uniformly random card from the k-card
block configuration of shape λ; the card's block of size λ_a contains λ_a
cards, and every such removal lands on the shape `sort(λ − e_a)`. `P_k` is
row-stochastic (Σ_a λ_a = k), and its support is exactly the Young-lattice
"remove one box" relation:

    P_k[λ][μ] > 0  ⟺  μ = sort(λ − e_a) for some a with λ_a ≥ 1.

Young dominance: μ ⪰ ν iff S_j(μ) ≥ S_j(ν) for all j ≥ 1, where S_j is the sum
of the j largest parts (shorter partitions padded with zeros). This is a
partial order on partitions of a fixed n (reflexive; antisymmetric since a
partition is recovered from its partial sums; transitive).

## Theorem

For every k ≥ 1, rank_ℚ P_k = p(k−1); equivalently, the map
P_k : ℚ^{p(k−1)} → ℚ^{p(k)} is injective.

## Proof

Suppose for contradiction that x ≠ 0 with P_k x = 0, i.e.

    (∗)   Σ_μ P_k[λ][μ] · x_μ = 0    for every partition λ of k.

Let S = supp(x) = {μ : x_μ ≠ 0} ≠ ∅. Since S is a finite nonempty subset of a
partial order, it has a ⪰-maximal element μ*. Consider the k-shape

    λ* = μ* + e₁   (one box added to the first row of μ*),

a valid partition of k since μ*₁ + 1 > μ*₂ ≥ μ*₃ ≥ ⋯. Split the sum (∗) at λ*
into two parts.

**Part 1 — the row-1 removal returns μ*.** Removing the row-1 box of λ* gives
`sort(λ* − e₁) = μ*`, so P_k[λ*][μ*] ≥ λ*₁/k = (μ*₁ + 1)/k > 0.

**Part 2 — every other removal strictly dominates μ*.** Every other shape in
the support of row λ* is μ′ = sort(λ* − e_a) for some a ≥ 2 with
λ*_a = μ*_a ≥ 1. By the dominance lemma below, S₁(μ′) = S₁(μ*) + 1 and
S_j(μ′) ≥ S_j(μ*) for all j, so μ′ ⪰ μ* and μ′ ≠ μ*: μ′ strictly dominates
μ*. By maximality of μ* in S, no element of S strictly dominates μ*, hence
μ′ ∉ S and x_{μ′} = 0 for every such μ′.

Substituting both facts into (∗) at λ*:

    0 = P_k[λ*][μ*] · x_{μ*} + Σ_{μ′ ≻ μ*} P_k[λ*][μ′] · x_{μ′}
      = P_k[λ*][μ*] · x_{μ*},

and since P_k[λ*][μ*] > 0 we get x_{μ*} = 0 — contradicting μ* ∈ S.
Hence x = 0: the columns of P_k are linearly independent and
rank P_k = p(k−1). ∎

(The case k = 1 is trivial: P₁ = [1], rank 1 = p(0). Note the argument uses
only the support and positivity of P_k, never its normalization or any
table dependence.)

## Dominance lemma

Let μ = (μ₁ ≥ μ₂ ≥ ⋯ ≥ μ_r) be a partition, λ = μ + e₁, and a ≥ 2 with
μ_a ≥ 1. Then μ′ := sort(λ − e_a) satisfies

  (i)  S₁(μ′) = μ₁ + 1 = S₁(μ) + 1;
  (ii) S_j(μ′) ≥ S_j(μ) for every j ≥ 2.

In particular μ′ ⪰ μ and μ′ ≠ μ, i.e. μ′ strictly dominates μ.

**Proof.** Write T = (μ₂, …, μ_r) for the non-first rows of μ and T′ for T
with its (a−1)-th entry decreased by 1 (dropped if it becomes 0). The parts of
μ are {μ₁} ∪ T re-sorted; the parts of μ′ are {μ₁ + 1} ∪ T′ re-sorted.

Every part of T′ is ≤ the corresponding part of T ≤ μ₁ < μ₁ + 1, so μ₁ + 1 is
the unique largest part of μ′ and (i) holds. Also, the j largest parts of μ
are μ₁ together with the j−1 largest of T, i.e. S_j(μ) = μ₁ + top_{j−1}(T),
where top_m denotes the sum of the m largest entries (sum of all, if m exceeds
the length). Likewise S_j(μ′) = (μ₁ + 1) + top_{j−1}(T′) for j ≥ 2.

Compare top_{j−1}(T′) with top_{j−1}(T). Two cases:

- **μ_a − 1 ≥ 1 (entry kept, reduced by 1).** Let S be a set of j−1 entries of
  T achieving top_{j−1}(T). In T′ the same entries sum to top_{j−1}(T) − δ
  with δ ∈ {0, 1} (δ = 1 exactly when the reduced entry lies in S), and the
  top j−1 of T′ sum to at least any j−1 of its entries:
  top_{j−1}(T′) ≥ top_{j−1}(T) − δ ≥ top_{j−1}(T) − 1.

- **μ_a = 1 (entry dropped).** T′ = T minus one entry equal to 1. If that
  entry is not among the top j−1 of T, top_{j−1}(T′) = top_{j−1}(T). If it is,
  either a further entry t ≥ 1 moves into the top j−1 (top_{j−1}(T′) =
  top_{j−1}(T) − 1 + t ≥ top_{j−1}(T)), or no such entry exists and
  j−1 = |T′|, giving top_{j−1}(T′) = sum(T′) = sum(T) − 1 = top_{j−1}(T) − 1
  (the dropped 1 was the minimum of T). Either way
  top_{j−1}(T′) ≥ top_{j−1}(T) − 1.

Hence in all cases top_{j−1}(T′) ≥ top_{j−1}(T) − 1, and

    S_j(μ′) ≥ (μ₁ + 1) + top_{j−1}(T) − 1 = μ₁ + top_{j−1}(T) = S_j(μ).  ∎

## Consequences

1. **Ladder theorem — injectivity leg closed.** Combined with the intertwining
   `M_k P_k = P_k M_{k−1}` (proof sketch in `shape_chain_int_ladder.py`; exact
   over ℚ at k = 4..7 headline and k = 4..6 on the p=5 and p=4 tables),
   `P_k` embeds the generalized λ-eigenspace of `M_{k−1}` into that of `M_k`:
   `(M_k − λ)^n P_k = P_k (M_{k−1} − λ)^n` with `P_k` injective, so every
   eigenvalue of `M_{k−1}` is an eigenvalue of `M_k` with at least its
   multiplicity. Hence χ_{k−1} | χ_k over ℚ,
   `spec(M_k) = spec(M_{k−1}) ⊎ roots(R_k)` with `R_k = Q_k/Q_{k−1}`, and ρ_k
   is the top-modulus root of R_k. Previously conditional on the numerically
   verified rank at k = 4..7; the rank leg is now a theorem for ALL k, and the
   only remaining gap in the ladder theorem is the formal proof of the
   intertwining itself (open item 2, Lean target).

2. **The new-card quotient is nondegenerate at every level.** `im P_k` has
   dimension exactly p(k−1) for every k, so the quotient ℚ^{p(k)}/im P_k —
   the stage on which open item (3) (the growth law for ρ_k, the
   cumulant/Schur argument) must operate — has dimension exactly
   p(k) − p(k−1) at every level.

3. **The divisibility ladder and factor degrees are exact at every level.**
   Given the intertwining, χ_3 | χ_4 | ⋯ holds unconditionally in k, and the
   genuinely-new factor R_k has degree exactly p(k) − p(k−1)
   (2, 2, 4, 4, 7, 8, 12, 14, … for k = 4, 5, 6, 7, 8, 9, 10, 11).

## Verification evidence (all exact, 2026-12-22)

- **Dominance lemma:** all (μ*, a) pairs for all partitions with n ≤ 14 —
  **2040 pairs** — pass, including the strengthened statements
  S₁(μ′) = S₁(μ*) + 1 and S_j(μ′) ≥ S_j(μ*). Pinned in
  `tests/test_shape_chain_int_ladder.py` (previous pin: 399 pairs to n = 10).
- **Pure-combinatorial rank:** `rank P_k = p(k−1)` for k = 2..13 using the
  production `removal_kernel` over ALL partitions of k and k−1 —
  table-independent. Pinned in `tests/test_shape_chain_int_ladder.py`
  (previous pin: k = 4..7 via the table-dependent kernel).
- **Row-support maximality property** (the λ* = μ + e₁ ingredient verified
  per (k, μ)): k = 2..10.
- **Intertwining** `M_k P_k = P_k M_{k−1}`: unchanged, k = 4..7 headline +
  k = 4..6 alt tables (formal-proof target, open item 2).

## Remaining open items (unchanged)

- (2) Formal (Lean) proof of the intertwining from the multivariate-
  hypergeometric marginal property.
- (3) Growth law for ρ_k on the new-card quotient ℚ^{p(k)}/im P_k (the
  cumulant/Schur argument). The ledger's standing instruction applies: "the
  growth law needs a proof, not more points."