# Hint guide: close the N = 500 chain bound with a trace formula, not a rate ladder

Author: Claude Opus 5.6, 2026-12-22. For the agent continuing the campaign.
Companion review: [`../reviews/2026-12-22-progress-review.md`](../reviews/2026-12-22-progress-review.md).
Project status: **NOT COMPLETE**.

**Bound moved: U.** Executable now:
`python3 dev/human_shuffle_planner/plancherel_routing_bound.py --n 500` (about 15 s).
Validation: `python3 -m unittest tests.test_plancherel_routing_bound`.

| Row | U in ledger | U from this bound | Plan |
|---|---|---|---|
| N=500, eps=1/100 | 190476 s | **3576 s** | p=10, 3 routes, r=18 |
| N=500, eps=1/1000 | 230496 s | **5176 s** | p=10, 4 routes, r=22 |
| N=200, eps=1/100 | 18956 s | **1020 s** | p=4, 3 routes, r=17 |
| N=200, eps=1/1000 | 23564 s | **1212 s** | p=4, 3 routes, r=21 |
| N=503 cap 47, eps=1/100 | 425616 s | **10760.9 s** | p=11, 5 routes, r=18 |
| N=503 cap 47, eps=1/1000 | 514249 s | **12232.1 s** | p=11, 5 routes, r=22 |
| N=1000 | 1417156 / 1705276 s | not yet certified | see section 5 |

N=503 uses `size_dependent_example`; the others use the reference profile.
Costs come from the production `interpret`. TV arithmetic is rational or
rounded up. The status is *paper proof plus exact Python certificate*. It is
not Lean, so do not record it as machine-checked.

## 1. The idea

You have been bounding the *largest eigenvalue* at each degree k, then looking
for a separate argument for the constant, the fiber extras and k > K. Bound the
*Hilbert–Schmidt norm* at each degree instead. It is an explicit finite sum, it
includes every eigenvalue with its multiplicity, and it needs no spectrum.

Let X be the set of assignments of N named cards to piles of sizes n_i, and P
one ideal round: make each pile uniform, then deal by the fixed table (m_ij).
P commutes with relabelling cards, and relabelling is transitive on X. So for
**every** start x:

    chi2(delta_x P^R, U) = ||P^R||_HS^2 - 1.

Split L2(X) by degree. V_k is spanned by functions of the piles of k named
cards, and W_k = V_k minus V_{k-1}. P preserves each W_k. In representation
terms W_k collects lam = (N-k, mu), P acts there as a small matrix M_lam, and
S^lam has dimension d_lam.

## 2. The trace formula

Let T_j be the squared HS norm of P on functions of j labelled cards:

    T_j = j! * sum over tables a with |a| = j of
          prod_ij C(m_ij,a_ij)^2 a_ij!  /  ( prod_i (n_i)_{row_i(a)} * prod_j (n_j)_{col_j(a)} ).

Define h_k = sum_{|mu|=k} f^mu ||M_(N-k,mu)||_HS^2 over the shapes (N-k,mu). For j <= N/2, T_j = sum_k C(j,k) h_k, so
that h_0, ..., h_(N/2) follow from the T_j by binomial inversion. **Not beyond** (correction 2026-12-24, found by a referee): the
multiplicity of (N-k,mu) in the j-tuples is C(j,k) f^mu only if mu_1 <= N - j. For piles (2,2) with all cells 1, T = 1, 1, 5/4, 3/2,
and inversion would give h_3 = -1/4, while no shape of degree 3 exists. The code inverts up to N/2 only. Two facts:

- ||M_lam||_op^2 <= h_k, and
- ||P on W_k||_HS^2 <= C(N,k) h_k.

Submultiplicativity then gives, with no rate dominance and no reversibility:

    chi2(R) <= sum_{k>=1} C(N,k) h_k^R.          (*)

At 10x50, h_1 = 0, h_2 = (9/490)^2 and h_3 = (3/4900)^2 exactly. These are your
lambda_2 and r_3. h_4 = 3.489e-7 already includes the "extras". For R = 3 the
degree-2 term is 4.8e-6, degree 4 is 1.1e-10, and later computed terms are
negligible. **Theorems G, RD and A of the A2 note are not needed for the
certificate.**

For a constant table, `h_exact_constant` computes h_k exactly as a sum over
partitions of k (log-generating-function trick).

## 3. Middle degrees: no cancellation, any table

For k <= J <= N/2, the multiplicity of W_k inside J labelled cards gives

    h_k <= (T_J - 1) / C(J,k).

Choose the best J for each k. T_J itself is bounded by Cauchy–Schwarz between
the row and column factors:

    T_J <= sqrt(A_J B_J),
    A_J = J! [z^J] prod_i sum_r z^r ( sum_{|a|=r} prod_j C(m_ij,a_j)^2 a_j! ) / ((n_i)_r)^2,

with B_J the same for columns. This is a product of one-variable polynomials,
so uneven tables are no harder than even ones.

## 4. High degrees: the "k > K research core" is three lines

From x, P is uniform on prod n_i!/prod m_ij! states. So

    sum_lam d_lam ||M_lam||_HS^2 = ||P||_HS^2 = 1/pi(m) = N! prod m_ij! / (prod n_i!)^2.

Hence ||M_lam||_HS^2 <= 1/(d_lam pi(m)), and

    sum_{k>K} d_lam ||M_lam||_HS^{2R}  <=  sum_{k>K} pi(m)^{-R} d_lam^{1-R}.

At 10x50, 1/pi(m) = 2.2e52, while high-degree d_lam is far larger. The checker
uses d_lam >= N!/prod(lam_i+p-i)! maximised over a relaxed polytope, and scans
for the best K.

## 5. Finite GSR, and what remains on this route

Use the **flat** residual, which is valid:

    TV <= sqrt(chi2(R))/2 + (R+1) * sum_i d_{n_i}(r).

**Do not use the single-injection residual.** It is false; see the review, section 2.

Next steps, in order:

1. **Planner.** Add this family as a candidate in `routing.py`/`planner.py`.
   Protocol: (riffle all, route) x R, riffle all, stack. The existing
   `_build_overlap_plan` ends with a route *after* the last riffle. That route
   is a deterministic bijection, cannot lower TV, and costs 460 s at N=500.
2. **Cheap tightening.** Let r vary by pile and round. At N=500 this gives
   5032 s (4 routes, r=21 with two pile-actions at 22) and 3531 s (3 routes,
   r=17 with 25 pile-actions at 18). Then search p, sparse tables, and
   different tables in successive rounds: (*) becomes a product of the h_k.
3. **eps=1/1000 with 3 routes.** This misses only because the chi-square bound
   on the degree-2 term gives 1.09e-3. A direct L1 bound on degree 2, with
   everything else in chi-square, could make it work. It would save a route
   and a riffle round, about 1000 s.
4. **N=1000.** Low and middle degrees are already fine (at R=6, terms up to
   k=200 are below e^-12). Only the dimension bound is too weak:
   ln(1/pi) = 470, and the relaxed bound gives ln d >= 139 at k > 300 where
   about 580 is needed. Use the hook formula
   d_(N-k,mu) = C(N,k) f^mu prod_j (N-k-j+1)/(N-k-j+1+mu'_j). This is a
   contained combinatorial task.
5. **Lean.** The low/middle part needs no representation theory:
   - P commutes with S_N, and so does averaging over permutations fixing a
     k-set S. So if f in W_k is an eigenvector of P*P, some E[f|S] is a nonzero
     eigenvector on the k-card space with the same eigenvalue. That gives the
     operator bound by h_k.
   - f -> (E[f|S])_S is injective on W_k. That gives the C(N,k) multiplicity.
   - Section 2 is then finite sums. Section 3 needs only that the multiplicity
     of W_k in V_J is at least C(J,k) times that in V_k.
   - The one fact needing irreducible dimensions is the tail in section 4.
     State it as "every nonzero S_N-invariant subspace of W_k has dimension at
     least D_k" and look for an elementary proof before importing Specht theory.
   - Feed the flat residual from the existing `PileTelescope` row bounds.

**Stop:** the Q15+/c_k ladder, new Sturm certificates and labelled spectra.
They no longer feed any certificate.
