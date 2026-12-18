# Chi-square probe: randomized-certificate soundness, fixed-table trajectories, and the closure of the word-level bridge (2026-12-17)

Research increment following the spectral contraction probe of the same date.
Tool: `dev/human_shuffle_planner/chi2_probe.py` (pure Python, exact rational
arithmetic; runs in ~4 s). Three questions, one per section of the probe:

* **(A)** Is the committed `routing.routing_chi2` really the chi-square of
  the 2p-batch noise product, and is the randomized-counts certificate valid?
* **(B)** Does the fixed-table (deterministic-model) protocol macro satisfy
  `chi2(delta K^m) <= routing_chi2` for `m >= 2`, as the N=4 (2,2) data
  first suggested?
* **(C)** Is a word-level chi-square certificate for the deterministic model
  viable at N=500 (the spectral probe's "highest-value open bridge",
  next step 3)?

## (A) The committed randomized certificate is SOUND (verified exactly)

At N=4, sizes (2,2), r=2, by exact enumeration of the table law
`Pr(T=t) = (prod n_i! prod m_j!)/(N! prod t_ij!)` against all GSR noises:

* `chi2(noise product over the 2p source+destination batches) = 0.274429`
  **equals** `routing_chi2((2,2), 2)` exactly (normalization `S = prod_i
  (s_i!)^2`, the full product-space size, with missing-atom TV mass);
* the uniform-noise pushforward of (table law x uniform within-pile
  shuffles) is **exactly uniform on all 24 states** — the scaffold's ideal
  fiber-count theorem, verified;
* the table-sampled plan law has `TV = 0.148275`, `chi2 = 0.185562 <=
  routing_chi2`, and `TV <= (1/2) sqrt(routing_chi2) = 0.26193` — the
  data-processing chain through the plan map holds.

The certificate is valid **for the declared table-sampled model**. The
fixed-table *realized* law is a different object (its 2-round macro at N=4,
r=2 has TV = 0.3901 at m=1, per the spectral probe note) — the two
certificate mechanisms remain strictly separate, as the module headers of
`experiments/human_shuffle/routing.py` and `actions.py` state.

## (B) The "m >= 2 pattern" is REFUTED as a certificate route

The N=4 (2,2) observation (`chi2 <= routing_chi2` for m >= 2) does not
generalize. Exact trajectories of the fixed-table 2-round protocol macro
(from the point mass, `balanced_overlap` table), m = 1..4:

| sizes | r | routing_chi2 | chi2(m=1..4) | marks (<= rc) |
|-------|---|--------------|--------------|----------------|
| (2,2)   | 1 | 1.441  | 2.662, 0.5959, 0.1494, 0.03828  | X... |
| (2,2)   | 2 | 0.2744 | 0.9116, 0.08255, 0.008018, 0.0008183 | X... |
| (2,2)   | 3 | 0.0640 | 0.5960, 0.03885, 0.002801, 0.0002068 | X... |
| (3,3)   | 1 | 11.36  | 9.729, 1.250, 0.3154, 0.1016   | .... |
| (3,3)   | 2 | 1.041  | 2.256, 0.1802, 0.02285, 0.003183 | X... |
| (3,3)   | 3 | 0.2033 | 1.442, 0.05896, 0.003311, 0.0002048 | X... |
| (2,2,2) | 1 | 2.815  | 41.92, 9.972, 3.522, 1.427     | XXX. |
| (2,2,2) | 2 | 0.4387 | 15.19, 2.494, 0.5144, 0.1157   | XXX. |
| (2,2,2) | 3 | 0.0975 | 11.35, 1.199, 0.1520, 0.02063  | XXX. |

* (2,2) violates at m=1 for **every** r; (3,3) r=1 is the only family below
  `routing_chi2` from the start; (2,2,2) violates for m=1..3 at every r.
* There is **no uniform m-threshold**: the m=1 constant is family dependent,
  so no statement of the form "after m macros the fixed-table law is
  chi2-certified" can hold across families with a single m.

**Universal decay observation.** On all 27 trajectories the chi2 decays
geometrically per macro with ratio `rho in [0.041, 0.41]` (mildly drifting
within each trajectory). This is much faster than the pair-coupling factor
`1-q = 0.924` (q = 0.0756) of the 500-card table would suggest, consistent
with the ledger's structural reading that the event-analysis q is NOT a
uniform per-macro coalescence floor. This is *evidence motivating* the
multi-macro mechanism of the operator's direction 1 (double-coset spectrum,
alternating projections) — it is measured on N <= 6 stochastic models and is
not a certificate, and it says nothing about the 500-card families.

## (C) The word-level chi2 bridge is CLOSED as a certificate route

Scale argument (dominance, exact): for any law,
`chi2(mu || U) = N! sum mu^2 - 1 >= N!/|supp(mu)| - 1` (Cauchy-Schwarz).
Any law supported on the word-reachable decks of the deterministic macro
(support <= 2^(2rp) per macro) therefore starts at

* n=500, p=10, r=16: chi2 floor ~ 10^1037;
* n=500, p=10, r=18: chi2 floor ~ 10^1025;
* n=1000, p=20, r=18: chi2 floor ~ 10^2350.

Even granting the **fastest** decay ratio measured in (B) (rho = 0.041/macro)
and applying it to that floor, reaching `chi2 <= 4 eps^2 = 4e-6`
(eps = 1/1000) takes ~744-752 macros at n=500 (r=16/18) — 240640-267840
riffles, >= 7.2e5-8.0e5 s of riffle time — still **~6x worse** than the
q-coupling all-pairs incumbent (121476 s at n=500, eps=1/1000). At the
representative rho = 0.08/macro: ~941-951 macros, ~9.1e5-1.0e6 s (~8x).

The `sqrt(N!)` assembly obstacle of the spectral probe (item 5 there)
reappears here as a **support floor**: the deterministic fixed-table law is
a point mass (chi2 = N! - 1), and any word-level relaxation pays at least
N!/2^(2rp). Spectral probe next step 3 ("factorized chi-square assembly for
the deterministic routing macro") is therefore **closed**: deterministic
certificates must come from a coupling/pair mechanism — the all-pairs
(1-q)^t frontier — not from chi-square.

*Status:* this is a dominance heuristic, not a theorem — the rho decay is
measured on the small stochastic trajectories of (B) and applied here to the
floor of the best-case small-support law. The margin (~6x even at the
fastest measured rate, and the floor argument itself is exact) is wide
enough that closing the route is safe for planning purposes. A proof would
need to rule out decay faster than any measured rate; none is in sight, and
the exact support floor alone already forces >= ~744 macros under any
geometric decay with rho >= 0.041/macro.

## What this does and does not establish

*Verified (exact rational arithmetic):* the committed randomized-counts
certificate is sound at N=4 (2,2) r=2 — noise-product chi2 identity, uniform
fiber-count pushforward, and the data-processing chain all hold exactly.
*Refuted:* the candidate uniform "m >= 2" chi2 bound for the fixed-table
macro; the word-level chi2 certificate route for the deterministic model
(closed by dominance; the support-floor half is exact).
*Evidence, not proof:* universal geometric chi2 decay rho in [0.041, 0.41]
per macro on N <= 6 models — motivating, not certifying, for the
multi-macro direction.
*Unchanged:* every incumbent and bound in the H2/H3 ledger rows; the
deterministic all-pairs 121476 s incumbent remains the leading
DP-verified conjectural certificate (the proven certified upper bound is the
chained 230496 s; see the ledger's epistemic-status entry) mechanism. No Lean changes in this increment.

## Next steps

1. **Double-coset / coset-intersection spectrum** (spectral probe next step
   1, now the leading route): verify the `eig(P_A P_B P_A)` reduction from
   double-coset structure at N=5 (120-state brute force), then attempt the
   p=10, n=50 table families. The (B) decay observation is consistent with
   a much smaller true rate than event-analysis q.
2. **Direction 2 (lower bounds):** entropy-knapsack relaxation (single-riffle
   entropy formula already verified exactly) and redistribution-information
   accounting (assignment entropy `log2(n_i!/prod c_ij!)` per route;
   conditional entropy / support-accounting theorem for legal cut-and-route
   schedules).

All numbers in this note are synthetic-model computations on the
ideal/finite-GSR models; none is a human-time claim or a Lean-certified
theorem.