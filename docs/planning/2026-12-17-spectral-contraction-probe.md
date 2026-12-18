# Spectral contraction probe — small exact results (2026-12-17)

Research increment for the operator direction of 2026-12-17 (multi-macro
contraction via subgroup projections; lower bounds via entropy/information
accounting). Tool: `dev/human_shuffle_planner/spectral_probe.py` (pure
Python, exact rational matrices; cross-checked against the committed
`calibrate_pair_coupling.exact_tv_trajectory`). No Lean yet, by design:
candidate theorems are tested on small exact examples first.

## Setup

Deck states are permutations `sigma` of `S_N` (position -> card). For a pile
partition `A` (contiguous blocks):

* the **ideal within-pile shuffle** is the pushforward density operator
  `P_A[z][x] = (1/|H_A|) |{h : z = x o h}|`, an orthogonal projection onto
  the right-`H_A`-invariant subspace;
* the **fixed-table route** with position map `T[old] = new`
  (`routing.route_perm` convention) is the permutation operator
  `R_T[y][x] = [y = x o T^{-1}]`;
* the **protocol macro is two rounds** (riffle-each-pile + route, twice) —
  the semantics pinned by `measure_overlap_tv.exact_tv_trajectory` and
  `protocol_exact_tv`; the ideal round operator is `K0 = R_T P_A`, the ideal
  macro `K0^2`;
* the **finite-r macro** replaces `P_A` by the independent per-pile `r`-pass
  GSR batch law (`calibrate_pair_coupling.batch_law`).

All matrix actions were verified against brute-force law propagation, and
the finite-r exact TV trajectory matches the committed calibration tool
**exactly** for r = 2, 3, 4 at N = 4, sizes (2,2), dense balanced table
(`T = [0,2,1,3]`, a transposition).

## Results (N = 4, (2,2), dense table; exact)

1. **Alternating-projection decay is exactly the Friedrichs-angle law.**
   With `B = T(A)` the routed partition and `c` the Friedrichs cosine of
   `(V_A, V_B)` (largest singular value of `P_B P_A` below the trivial
   eigenvalue; `V_A ∩ V_B` = constants here), the probe measured
   `||(P_B P_A)^t - P_U||_2 = c^(2t-1)` **exactly** for t = 1..4 with
   `c = 0.5` (singular values of `P_A P_B P_A`: `1, 0.25, 0.25, 0`).
2. **Ideal macro rate = c^2 per macro.** `||K0^t - P_U||_2 = 0.5^t` per
   round (t = 1: 1, then 0.5, 0.25, ...), so the two-round macro decays at
   `c^2 = 0.25` per macro; the measured exact TV trajectory
   `0.9583, 1/3, 0.0833, 0.0208, 0.0052, 0.0013, 0.00033` approaches
   quarter-per-macro decay, consistent.
3. **Single-riffle entropy formula verified exactly.**
   `h_s = s - (s+1) log2(s+1)/2^s` matches the exact forward-GSR noise
   entropy for s = 1..8 to machine precision (diff <= 4.4e-16). This is the
   first rigorous input to the entropy-knapsack lower-bound direction.
4. **Finite-vs-ideal perturbation: the naive telescoping bound is vacuous,
   the decay itself tracks the ideal.** `eta = ||K_r - K_0||_2 = 1` for
   r = 2, 3, 4 (the laws are mutually singular for distinct starts), so
   `||K_r^m - P_U||_2 <= ||K0^m - P_U||_2 + m*eta` gives useless bounds.
   But the measured finite-macro norms approach the ideal ones as r grows
   (m = 4: 0.0191 at r=2, 0.0102 at r=3, 0.0084 at r=4, vs ideal 0.0078),
   and exact TV ratios approach `c^2` (r=4: ~0.26/macro vs ideal 0.25).
   A usable perturbation theory must exploit the *contracting* difference
   `K_r^m - K_0^m`, not the one-step `eta`.
5. **The point-mass -> TV assembly pays a sqrt(N!) prefactor — quantified.**
   From the point mass, the valid chain is
   `TV(delta K^t, U) <= (sqrt(N!)/2) ||K^t - P_U||_2` (equivalently the
   chi-square route `TV <= (1/2) sqrt(chi2)`, `chi2(delta K^t || U) <=
   N! ||K^t - P_U||_2^2`). The naive `0.5 ||K^t - P_U||_2` is NOT a bound:
   at N = 4, m = 1, r = 2 it gives 0.2529 against exact TV 0.3901. At
   N = 500 the sqrt(N!) factor (~10^570) makes the raw spectral route
   useless as a TV certificate — exactly the operator's warned-about
   chi-squared prefactor. **The spectral machinery supplies rates and
   mechanism; a certificate still needs a factorized assembly** (word-level
   chi-square like the randomized-count certificate, or a coupling).

## What this does and does not establish

*Verified at calibration scale (exact arithmetic):* items 1-5 above, plus
the finite-r TV cross-check against the committed tool.
*Conjectural / next:* whether `c` for the 500-card table families is small
enough to matter, and whether any factorized assembly converts a spectral
rate into a certificate that beats the chained `(n-1)(1-q)^t` or the
DP-verified all-pairs `(1-q)^t` incumbent (121476 s at eps = 1/1000).

## Next steps (in order)

1. **Double-coset / coset-intersection spectrum.** `P_A P_B P_A` is a
   bi-invariant convolution operator for `(H_A, H_B)`; its spectrum should
   be computable from the double-coset structure of `(H_A, H_B)` in `S_N`
   (the "normalized coset-intersection matrix"), which for pile partitions
   is indexed by transportation-pattern matrices, not by `N!`. Verify the
   reduction at N = 5 (120-state brute force is feasible), then attempt the
   p = 10, n = 50 table families. Do not assume the single-card spectral
   mode controls the nonconstant subspace (operator caution).
2. **Sharper perturbation analysis** for `K_r^m` vs `K_0^m` exploiting the
   contracting difference (item 4), possibly via the uniform-component
   decomposition `Q = alpha H + (1-alpha) R` already used by the calibration
   tool — but check the decomposition's validity assumptions at scale first.
3. **Factorized chi-square assembly** for the deterministic routing macro:
   the randomized certificate proves `4 TV^2 <= chi2` via abstract destination
   words; the deterministic fixed-table law may admit an analogous word-level
   chi-square that avoids both the `(n-1)` chain factor and the sqrt(N!)
   prefactor. This is the highest-value open bridge.
4. **Direction 2 start:** the entropy formula (item 3) is verified; the
   entropy-knapsack relaxation and the redistribution-information accounting
   (assignment entropy `log2(n_i!/prod c_ij!)` per route) are the next
   lower-bound increments, with the caveat that the single-riffle entropy
   deficit at s = 50 is negligible (as the operator predicted).

All numbers in this note are synthetic-model computations on the ideal/finite
GSR models; none is a human-time claim or a Lean-certified theorem.