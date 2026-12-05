# R1 finish: reuse q3 at bd5a29e4d07f

This is a proof handoff, not a new scope, deferral, acceptance standard, or goal.
The operator has reconstructed the incremental archive and reviewed the target
revision `bd5a29e4d07f448d84f8c7bb086bc1cfbc9276d4`. Do not admit the residual.
The exact mathematical identity below suffices. **LANDED 2026-12-05**: the
source-targeted candidate compiled and was merged into
`Shufflemath/FiniteDeck/DeterministicCutCertificate.lean` — see
`deterministic99IdealList_apply_eq_run`, `deterministic99IdealList_tv_le_q3`
and `deterministic99MinimalList_cost_and_tv` in `Shufflemath/FiniteDeck/DeterministicCutCertificate.lean`.
The scratch candidate file was deleted after the merge. The rest of this document
is historical planning context; the landing notes above supersede its open
status.

## Fast path

From the repo root:

```sh
lake build Shufflemath.FiniteDeck.DeterministicCutCertificate
lake env lean dev/inkling-hints/2026-12-04-ideal-residual/DeterministicCutFinish.lean
```

The candidate has the actual final public theorem, not just a sketch of the
last inequality. Work through it in source order. Use `lean_goal` on a failing
subgoal, `lean_diagnostic_messages`, and targeted lemma probes. The small
helper definitions avoid repeatedly pretty-printing enormous dependent terms.
Use the existing checker rather than creating more numerical work:

```sh
python3 dev/inkling-hints/2026-12-04-deterministic-cut/check_reset_cut.py
```

If the candidate compiles, merge its helpers and the three public theorem
exports into the downstream leaf `DeterministicCutCertificate.lean`, inside
`namespace Shufflemath` / `namespace FiniteDeck`. In particular, do not import
that leaf from `DeterministicFixedCut.lean` (it already imports the latter).
Do not keep a second production implementation. The aggregator already
imports `DeterministicCutCertificate`; add the leaf to the explicit module
list in `dev/verify_next_phase.sh` as well. Then check the unmodified consumer:

```sh
lake build Shufflemath
lake env lean dev/operator_acceptance/DeterministicContract.lean
bash dev/operator_acceptance/run.sh
```

Audit the actual exported statements and axioms. No `sorry`, `axiom`, new
admissions, or conditional substitute for the required cost-and-TV theorem.
The existing full repository completion goal remains active afterward.

## Exact proof, using the newly landed lemmas

Write composition in execution order (`FiniteKernel.comp`). Set:

- `O` = allocation observation of `twoPilePartition 99 50`;
- `M` = `CommanderMembershipKernels.membership`;
- `f` = `allocationForgetMembership`;
- `H` = source ideal reset for this partition;
- `D` = `deterministicFixedCutKernel99 25`;
- `Q` = the existing fixed-pair allocation kernel at size 25;
- `E` = `CommanderPhysicalExchange.rawExchangeMembership`;
- `U` = `CommanderMembershipKernels.localLift`;
- `L` = `TerminalReset.L`.

Here `O` and `M` are also used for their deterministic kernels. The landed
facts are:

1. `forget_obsAlloc`: `f(O(d)) = M(d)`.
2. `allocationForgetMembership_injective`: `f` is injective.
3. `deterministicFixedCutKernel99_25_afterReset_obs_square`: `H;D;O = O;Q`.
4. `physicalCut_forget_pushforward`: the `f`-pushforward of `Q(O(d))`
   is `E(d)` for every deck d.
5. `localLift_preserves_membership`: `U;M = I`.
6. `TerminalReset.L_eq_idealFullRound`: `L = E;U`.
7. `pileIdealProtocol_eq_reset`: the ideal phase is exactly the source
   fiber reset for its capacity partition.

### A. Identify the resets by their fibers

For every e,d, `O(e) = O(d)` iff `M(e) = M(d)`, by 1 and 2. Thus the two
`FiberDisintegration.fiberSet` values are equal as finite sets of decks.
Their uniform conditional distributions are equal, by
`FiberDisintegration.fiberLaw_mass` and `localLift_mass`. In particular
`H = M;U = idealLocalReset`. No deck enumeration or cardinality computation
is needed. Also identify `twoPileCap99` with the partition's capacity
function by `funext` and `fin_cases`. The candidate uses a small congruence
lemma to avoid dependent rewriting of the capacity-sum proof.

### B. Push the contiguous square through the membership map

Postcompose 3 with `f` (equivalently, map the two equal laws in its row at
an arbitrary d). Use 1 on the left and 4 on the right. This gives

```
H;D;M = E.
```

The candidate uses `GSR.comp_deterministic_left` to turn the RHS `O;Q` into
`fun d => Q(O(d))`, followed by `congrFun`, `GSR.apply_deterministic`,
`congrArg` of distribution map, `Convexity.StdSimplex.map_map`, and the
landed pushforward theorem. If elaboration fails, explicitly state each
intermediate distribution equality and use `change` with the aliases;
there is no new probability identity to prove here.

### C. Lift the equality back to complete ordered decks

Using A and B:

```
H;D;H = H;D;M;U = E;U = L.
L;H   = E;U;M;U = E;U = L.
```

The latter absorption direction is important. The existing
`TerminalReset.comp_H_L_eq_L` proves the OTHER direction (`H;L=L`), not
`L;H=L`. Prove the required direction immediately using
`localLift_preserves_membership` and associativity. These are equalities of
production kernels, not claims only about uniform starting distributions.

### D. Three exchanges, four resets, three ideal rounds

```
H;D;H;D;H;D;H
= L;D;H;D;H
= L;H;D;H;D;H       -- insert a reset by L;H = L
= L;L;D;H
= L;L;H;D;H
= L;L;L.
```

The candidate proves the list equality in application form, for *any* initial
law. It then applies `TerminalReset.ideal3_anyDeck_tv_le_q3 d`. Do not prove a
fresh q4, compute 99! states, or redo the Bernoulli-Laplace proof.

### E. Final operational certificate

Use `deterministic99MinimalList_physical_vs_ideal_tv_le` from f247aea,
`Dist.tv_triangle`, the ideal-list bound from D, and
`deterministic99MinimalList_cost`. The scalar budget uses the actual phase
counts. Reuse `phaseCollisionBudget_24_23_eq_telescope`; the final (23,23)
phase follows by the same scalar simplification. `norm_num` on the existing
`q3` rational is sufficient. Exact independently checked results:

- q3 = 0.0000257596683780471
- four-phase collision sum = 0.000925838947296143
- combined sufficient bound = 0.000951598615674190
- slack below 1/1000 = 0.0000484013843258103

The public `deterministic99MinimalList_cost_and_tv` must state cost and TV
of `ProtocolCertificate.kernelOfCosted (deterministic99MinimalList ...)`
for every deterministic start and nonnegative costs, matching the immutable
operator consumer exactly.

## Verification evidence from the operator environment

The source-patch application verified the base archive hash and target Git
HEAD. The existing independent Python acceptance suite passed 11/11; the
previous literal oracle passed 772 observation rows, 540 full-deck H-D-H /
S-H rows, 772 three-round laws, and the exact q3 and budget checks. The
operator did not compile the new Lean candidate. Passing the independent
Python suite does not establish the final Lean theorem or repository completion.
