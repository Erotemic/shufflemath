# Rate dominance — E-decomposition and the collision-excess engine

**Date:** 2026-12-22. **Status: OPEN BOTTLENECK.** This note records verified
reformulations and exact algebraic identities; it does **not** prove rate
dominance. Companion to
`2026-12-22-labeled-isotypic-decomposition.md` (isotypic accounting, Routes
A/B/C) and `docs/planning/human-time-planner-ledger.md` (certified gaps).

## 1. The object

Uniform piles `s = pm`, `p` piles, labeled chain `M` on ordered pile k-tuples
`[p]^k`, `k <= s` (`l2_overlap_chain.labeled_k_chain`). The transition law
(group structure from the code, `l2_overlap_chain.py:633-652`):

- Cards of one source pile form a group of size `g`; the group's destination
  assignment is drawn **sequentially without replacement** from `s` cards with
  `m` per destination:
  `P(assignment) = prod_j (m)_{t_j} / (s)_g`, `t_j` = #group cards to
  destination `j`, `(x)_r` = falling factorial. Groups are independent.
- Stationary law `pi(tau) = prod_v (s)_{n_v(tau)} / (ps)_k` depends only on
  the occupancy counts `n(tau)`.
- Entrywise detailed balance `pi_i M_ij = pi_j M_ji` holds exactly (re-checked
  at `(3,6) k=3`, all 729 ordered pairs); hence real spectrum, self-adjoint on
  `l2(pi)`.

## 2. The collision-excess engine (why lambda_2 is the rate)

Pair marginals of the group law (size-independent within a group — the pair
marginal of sequential sampling without replacement):

- **Same source group** (any `g`): `P(tau'_a = tau'_b) = p m(m-1)/(s(s-1))
  =: q_same`. Verified at `(3,6) k=4`: `1/5` for `g = 2, 3, 4` alike.
- **Different groups**: `P(tau'_a = tau'_b) = p m^2/s^2 =: q_diff`. Verified:
  `1/3`.

Two exact algebraic consequences (both verified):

1. **Collision excess = lambda_2.**
   `q_same - q_diff = pm(m-s)/(s^2(s-1)) = -(s-m)/(s(s-1)) = lambda_2`
   (using `s = pm`). Same-pile cards are *negatively correlated*; the pair-mode
   eigenvalue **is** this excess.
2. **`c = q_diff = m/s`** — the additive constant in the pair-mode identity is
   the independent-routing collision probability (matches the pinned
   `c = m/s`).

Therefore, with `v_ab = 1[tau_a = tau_b]`:

```
M v_ab = lambda_2 v_ab + c * 1        (exact, all instances)
f_ab = v_ab - beta * 1,  beta = m(s-1)/(s(s-1) + m(p-1)) = E_pi[v_ab]
M f_ab = lambda_2 f_ab,   f_ab _|_pi 1
```

(`beta = 5/17` verified at `(3,6) k=3`; `f_ab _|_pi 1` verified there and
implied by the pinned eigenvector tests at `k = 3..6`.)

**Collision-field law (derived from the pair marginals; verified exactly at
all 81 states of `(3,6) k=4`):** with `C(tau) = #{a<b : tau_a = tau_b}` and
`G(tau) = sum_v C(n_v(tau), 2)` (within-group pair count — a *shape*
statistic),

```
E[C(tau') | tau] = c * C(k,2) + lambda_2 * G(tau).
```

The collision field couples to the shape chain through `G`: lambda_2 is the
coefficient by which within-pile pairing drives collisions.

## 3. E-decomposition and the symmetric deficit kernel

Let `Pi_pi` be the projection onto constants in `l2(pi)` (`Pi_pi f =
E_pi[f] * 1`) and `E := M - Pi_pi`. Then:

- On `L0(pi) = {f : E_pi[f] = 0}`: `M = E`, and `E f_ab = lambda_2 f_ab`
  (verified exactly).
- **Symmetric deficit kernel** (verified symmetric at `(3,6) k=3`):

```
S(tau, tau') := pi(tau) M(tau, tau') - (pi(tau) + pi(tau')) / (2 p^k).
```

- Exact quadratic-form identities (verified at `(3,6) k=3`, random rational
  `f`):
  - general `f`:  `<f, Mf>_pi = E_pi[f] * E_unif[f] + sum S f f`;
  - `f _|_pi 1`:  `<f, Mf>_pi = sum S f f`.
- **Pair modes attain the bound**: `sum S f_ab f_ab = lambda_2
  <f_ab, f_ab>_pi` (verified: `-8/289` both sides at `(3,6) k=3`).

**Reformulation (the open problem, sharply).** Rate dominance
`spec(M|L0) subset [-|lambda_2|, |lambda_2|]` is equivalent to

```
| sum_{tau,tau'} S(tau,tau') f(tau) f(tau') |  <=  |lambda_2| <f,f>_pi
        for all f _|_pi 1.
```

The `>=` direction is automatic (pair modes). The open half is the upper
bound on the deficit quadratic form.

## 4. Cluster expansion of the deficit

Exact telescoping algebra (valid per source configuration, groups
`G_1..G_r` of `tau`, `H_G` = group law, `P_G = p^{-|G|}` product law):

```
M(tau,tau') - p^{-k}
  = sum_{empty != U subset {1..r}}  prod_{G in U} Delta_G(tau'_G)
                                     prod_{G not in U} p^{-|G|},
Delta_G := H_G - p^{-|G|}.
```

- First order (`|U| = 1`): contains exactly the pair-collision excess
  `lambda_2` on pair modes (section 2).
- Error terms: (i) within-group higher-order structure of `Delta_G` for
  `g >= 3` (a `g = 2` group's deficit *is* its pair term); (ii) multi-group
  products `|U| >= 2`.
- Open sub-problem: bound the total quadratic form by `|lambda_2| <f,f>`.
  Candidate tools: the collision-field law (section 2) projects the deficit
  onto the shape statistic `G`; occupancy conditioning is *not* sufficient
  alone (`pi` depends only on `n(tau)` but the transition depends on the full
  group structure, not just counts).

## 5. Route map (status)

- **Route A** (quadratic form / deficit bound): this note. The S-formulation
  is exact; the bound itself is open. The collision-excess identity gives the
  sharp constant: any proof must reproduce `lambda_2 = q_same - q_diff`
  exactly, with equality on `span{f_ab}`.
- **Route B** (projective family): `spec(M_k) = spec(M_{k-1}) n- spec(M_k|S_k)`;
  intertwining `M_k F_k* = F_k* M_{k-1}` proved (ledger addendum, leg 3);
  sector lambda_2 multiplicity exactly `k-1` pinned by
  `tests/test_labeled_spectrum.py::TestNewCardSectorDecomposition`. Open: the
  sector bound `spec(M_k|S_k) subset [-|lambda_2|, |lambda_2|]`.
- **Route C** (shape-side a priori bounds): removal-kernel positivity / total
  positivity. The ladder certifies `rho_k < |lambda_2|` for `k <= 12` (k=13
  in flight); labeled extras (`r_3`, `lambda_2^2/2`, `-2/75`, `-1/225`,
  `1/25`) have **no general formula**. Hand-checkable: `|r_3| <= |lambda_2|`
  for all valid `(p,s)` with `s >= 3`, since `r_3/|lambda_2| =
  2(p-2)/(p(s-2)) <= 1` (and `r_3 = 0` at `p=2`).

## 6. Evidence chain (current)

- Rate dominance pinned **exactly** (rational spectra, tests): `(2,8) k<=6`,
  `(3,6) k<=5`, `(3,12) k<=4`.
- **Sturm certification** (exact, no enumeration): strip `(x-1)`, divide out
  law factors to max multiplicity, squarefree part `sf = q/gcd(q,q')`, exact
  Sturm counts of real roots outside `[-|lambda_2|, |lambda_2|]` (must be 0),
  cross-check `sf` splits over R (realness independent of detailed balance).
  - Pipeline validated end-to-end at `(3,6) k=5` (known answer): squarefree
    degree 6, all roots real, `lambda_2` found on the boundary `-c`,
    **outside = 0**, fully split.
  - `(3,6) k=6` and `(3,12) k=6` runs in flight (degree-32 leftovers that
    rational-root enumeration could not handle — the recorded gap in
    `/tmp/k6_leftover.log`). Results will be pinned in the next ledger
    addendum.
- Machinery sanity: 4 hand polynomials (root counts, interval counts, gcd /
  squarefree, complex-pair invisibility) all correct.

## 7. Status

**NOT COMPLETE.** Rate dominance is certified at every exactly-pinned
instance and (pending the in-flight Sturm runs) at both `k=6` leftovers, but
the structural proof — Route A's deficit bound, Route B's sector bound, or
Route C's general extras bound — remains open. The certified gaps at headline
sizes are unchanged: see `docs/planning/human-time-planner-ledger.md`.

## 8. Reproduction

- Pinned facts: `python3 -m unittest tests.test_labeled_spectrum`
  (`TestK2`..`TestK6Spectrum`, `TestStructuralLaws`,
  `TestNewCardSectorDecomposition`).
- Section 2 pair marginals and collision-field law, section 3 S-kernel
  identities: verified inline at `(3,6) k=3` (27 states) and `(3,6) k=4`
  (81 states) with exact `Fraction` arithmetic this date; the checks are
  one-liners from `labeled_k_chain` + the occupancy `pi` formula.
- Sturm method: `/tmp/sturm_rate_dom.py` (probe; char-poly via
  `labeled_spectrum.labeled_chain_nonzero_charpoly`, exact rational Sturm
  sequences). Saved char polys: `/tmp/labeled_chi_k6_p3s6.py`,
  `/tmp/labeled_chi_k6_p3s12.py` (written by the in-flight runs).