# Exact findings and proof scope

Updated December 2026. This records stable exact values and their
interpretation, **not** the active proof queue. The binding contract for the
current run-to-done campaign is the
[final repository acceptance ledger](planning/final-repository-acceptance.md)
and [docs/agent_handoff.md](agent_handoff.md); the historical L0–L6 closure matrix
is kept for provenance. [lean_plan.md](lean_plan.md) retains historical roadmap
context from the October era.

The L0–L6 campaign has since landed the L1/L3c operational certificates (the
22+21 and 16+16 schedules, direct full-deck baseline), the L2 fiber/disintegration
layer, the L3 exact TV bridges, the L4 optimizer, the L5 projection/structural
layer, the G6 physical per-pile protocol and the G7 toy schedule — many of the
"open" claims below refer to the October baseline, superseded by that work.


This file distinguishes exact finite results already reproduced by the repository from theorem targets that remain symbolic/formalization work.

## 99 cards split 50/49: first Bernoulli--Laplace mode

For the unequal two-urn exchange model, the first nonconstant mode has factor

```
lambda_1(N,m,k) = 1 - N*k / (m*(N-m)).
```

For `N=99`, `m=50`, the real zero is

```
50*49/99 = 24.747474...
```

The nearest integer exchange is therefore 25. Exact values around the optimum are

```
k=24: lambda_1 =  37/1225 ~=  0.03020408
k=25: lambda_1 =  -1/98   ~= -0.01020408
k=26: lambda_1 = -62/1225 ~= -0.05061224
```

`Shufflemath/BernoulliLaplace.lean` proves that `k=25` minimizes the
absolute value of this first-mode factor over exchanges 1 through 49.
**The once-open symbolic first-eigenfunction target is complete:**
`BernoulliLaplaceGeneral.lean` proves the centered eigenfunction relation,
including non-vacuousness, and `BernoulliLaplaceCommanderBridge.lean`
identifies its Commander specialization on the actual exchange kernel.
That work should not be resumed from the October 4-12 autonomous handoff.

## Exact finite 50-state exchange model

The macrostate is

```
X = number of originally-left cards currently in the 50-card left pile.
```

For the 99-card / 50+49 case, the feasible values are 1 through 50, represented in Lean by `Fin 50` with decoded value `x.val + 1`.

Both the Python reference implementation and the Lean source use the same hypergeometric counting formula:

- choose `a` original-left cards among the `k` cards leaving the left pile;
- choose the remainder from original-right cards in the left pile;
- choose `b` original-left cards among the `k` cards entering from the right pile;
- require `x - a + b = y`;
- divide by `choose(50,k) * choose(49,k)`.

For `k=25`, the Lean source defines the exact rational 50x50 transition matrix and contains finite certificates that:

1. every entry is nonnegative and every row sums to one;
2. the hypergeometric stationary vector normalizes;
3. applying the transition matrix to that stationary vector returns the same vector.

These certificates use `native_decide` over a finite exact-rational computation. The symbolic proofs using binomial identities now exist in the general theory (`BernoulliLaplaceGeneral.lean`: `blRowStochastic` and the stationary distribution, with the detailed-balance fiber counting in `BernoulliLaplaceFiber.lean`), and `BernoulliLaplaceCommanderBridge.lean` proves the general and concrete theories agree at the Commander parameters.

## Exact TV distances from complete segregation

Starting with all 50 original-left cards in the left pile and repeatedly exchanging 25 cards from each side gives:

| exchanges | total-variation distance of the pile-membership statistic |
|---:|---:|
| 1 | 0.841615338839 |
| 2 | 0.00248417758708 |
| 3 | 0.0000257596683780 |
| 4 | 0.000000262719118303 |

The exact values currently certified in Lean are:

```
steps=2:
12255318415559330995522631403472464258192877
------------------------------------------------
4933350368865509640837610315994582805439728012

steps=3:
172379525755689183991816396516567920780192827919620440221147749
--------------------------------------------------------------------
6691837923759692633601708022649918108038775216019298375918637677488
```

The Python test suite also checks the exact four-step rational value, row normalization, stationarity, and the two-exchange search result.

## Two-exchange search

The exact-rational Python model searches all `49^2` two-exchange schedules using floating point only to rank candidates, then reevaluates the winner exactly. It finds

```
(25, 25)
```

with TV distance `0.00248417758708` for the projected chain.

**Status:** the independent exact Python enumeration checks all 49 squared
pairs and identifies `(25,25)` as the unique macrostate optimum. An opt-in
Lean theorem with that exact row-wise objective has been written in
`dev/BernoulliLaplacePairOptimality.lean`, but the conversation contains no
confirmed successful run of `./dev/verify_next_phase.sh --pair`. It is not
part of the normal library build. The first-mode minimization theorem is
a separate, already established result; neither supplies a finite-GSR
physical protocol optimum.

## What these numbers do not yet mean

They do **not** say that two physical cuts randomize a Commander deck. The 50-state projection describes only pile-membership memory. Nestoridi--White's idealized reduction assumes the local piles are perfectly randomized internally.

The main research problem remains to replace that oracle local randomization with repeated finite-cost local riffle/mash kernels, combine their error with cross-pile exchange, and optimize the physical-time cost of the whole schedule.

**Status update (December 2026, tasks 5-6 landed):** the finite imperfect/robust model research and the G9 spectral/first-mode/lower-bound diagnostics are now substantially landed as exact-rational companions + Lean first-mode identity:

- **First-mode lower bounds for arbitrary pile configs (task 6.1):** `experiments/spectral_first_mode.py` — the closed-form first-mode factor `λ_1 = 1 - N·k/(m·(N-m))` verified exactly for arbitrary `(N, m, k)`; the exact minimizing exchange count `k` for each pile config (the Commander pin k=25 reproduced; even splits give k = N/4 with λ_1 = 0 exactly); `tests/test_spectral_first_mode.py`.
- **Higher-mode/spectral and coupling comparisons (task 6.2):** `experiments/spectral_higher_mode.py` — the exact first-mode eigenfunction identity verified at every admissible state (small `N=6, m=3, r=3, k=2` and `N=9, m=4, r=5, k=2`, plus the Commander specialization `N=99, m=50, r=49, k=25`, λ_1 = -1/98); the synchronous-coupling comparison showing the marginal TV between two chains converging geometrically at the first-mode rate; `tests/test_spectral_higher_mode.py`.
- **Established-vs-open attribution (task 6.3):** the second/later eigenmode identification, the full spectral-gap theorem, and mixing-time lower bounds are GENUINELY OPEN research items — see `docs/planning/research-questions-g9.md` — not placeholders.
- **Finite imperfect/robust models (task 5):** biased IID categorical-label model (zero-probability labels, p=0/1, varying passes, interval bounds — `experiments/biased_labels.py`); general cut-size law (normalized finite word law, exact Fubini/TV identity, pushforward comparison — `experiments/cut_size_law.py`); clumpy/dealer/correlated source-word model (history-conditional generator, order-preserving interleaving, finite discrepancy bound, conservative perturbation guarantee — `experiments/clumped_sources.py`); robust finite protocol bounds (parameter sets/mixtures, cost intervals, certified/failure/unknown status, sensitivity grid — `experiments/robust_bounds.py`). All exact-rational; not Lean theorems.

See [the ledger](planning/final-repository-acceptance.md) for the full obligation-by-obligation status.

## Full-deck proof boundary as of October 21

The named-card permutation projection and one explicit witness for each
macrostate are authored in Lean. The generic uniform disintegration algebra
exists; the exact two-/three-step **oracle** uniform-TV theorems were
conditional on `HasCommanderFiberCounts` — that hypothesis is since discharged
in canonical source (see the L1/L3c operational certificates in the acceptance
matrix). The December-era L3/L4/L5 landings cover the remaining obligations
described below; see
[agent_handoff.md](agent_handoff.md) and
[the acceptance matrix](planning/2026-11-29-closure-acceptance-matrix.md)
for the current status rather than this document's historical scoping.
