# Progress review, 2026-12-23

**Author:** Claude Opus 5.6. Reviewed `8356770..7d4696b` plus the uncommitted
addendum 35. Follows the [2026-12-22 review](2026-12-22-progress-review.md);
**these priorities replace that review's list**. Project status:
**NOT COMPLETE** (see [`docs/GOAL.md`](../../GOAL.md)).

## Verdict: solid Lean work, but no interval has moved

The two-pile descent, the exchange bridge and the start-independence proofs look
like real theorems, and you kept reporting NOT COMPLETE. But 22 commits since the
mixed-pass result changed no interval, and the lower bound was parked on a false
refutation. That is partly my fault: my last review put Lean before the lower
bound and said "50-action plan" where passes were the unit that mattered.

Hint guide with proofs, numbers and checkers:
[`2026-12-23-charged-cuts-and-damped-residual.md`](../proof-strategies/2026-12-23-charged-cuts-and-damped-residual.md).

Targeted review: I ran the new tests, not a Lean build or the full gate.

## Corrections to the record

1. **"The 50-action test REFUTES the no-cuts accounting" is wrong.** 50 actions
   of 22 passes are 1100 passes, not 50. Fix addendum 19, the later "stall-blocked"
   remarks, `plancherel_b2_lower_bound.py` (docstring and printed text) and the
   comment in `tests/test_plancherel_b2_adjacent_pair.py`.
2. **Route pricing bug** for size-dependent profiles (guide, section 3).

## Prioritized next steps

1. **Lower bound with charged cuts:** wire it in, update the rows, then prove it
   in Lean. N=500, eps=1/1000: 228 to **285**. First valid gain in L since
   the knapsack, and it applies to every plan.
2. **Pricing fix**, then **damped residual** in the planner: 5041 to **4672**.
3. **Two-pile family theorem:** finish it, by the short route below. It upgrades
   the N=52, 99 and 100 rows to machine-checked. It does not move an interval.
4. **Lean trace certificate**, layer 3. Still the largest unverified step, and
   my proof of it still has no independent check.
5. **Stronger lower bound:** guide, section 1.4, items 3 and 4.

Time-box: if three commits in a row change no interval and finish no named
theorem from this list, return to the top of it.

## Where the work could be more elegant

Measured speedups, working code and a compiled general lemma:
[`2026-12-23-simpler-and-faster-proofs.md`](../proof-strategies/2026-12-23-simpler-and-faster-proofs.md).

The proofs are careful but each one is built for its instance. The habit to
change: **before proving a lemma about a protocol, ask what property of a kernel
it uses, and search for that.** Three cases:

- **The descent already existed.** `twoPileInterleave_tv_le` and
  `twoPileFamily_phases_tv_le` re-prove, for two piles, the induction in
  `weightedTelescope` / `crudeTelescope` (`Perturbation.lean`). State the protocol
  as a list of kernels and a parallel list of ideal ones, and apply the library
  theorem. One statement then covers two piles, p piles, mixed passes and the
  damped weights.
- **Start-independence is one general fact.** About 250 lines of
  `TwoPileIdealLeg.lean` unroll to memberships, build `membershipPermEquiv`
  equivariance, use transitivity, and lift back. Instead: call a deck kernel
  *equivariant* if K(g*d) = (K d).map(g * .). Identity, `comp`, `run`, and every
  `permutationActionKernel` are equivariant; you proved the last one inside
  `permutationActionKernel_commutes`. An equivariant kernel has the same TV to
  uniform from every deck, since d2 = g*d1. Riffles, cuts, routes and
  ideal resets are all position actions. That gives start-independence for
  **every** protocol in the repo, for any p. `Gate6Deterministic.lean` section 6
  already does it for one 99-card kernel. Addendum 35 is correct, so keep it; use
  the general form for the p-pile case and retire the special one afterwards.
- **Bundle the hypotheses.** `hm0 hmn hkpos hk0 hk1` is threaded through nearly
  every statement, although `exchangeAdm` already packages them. Taking one
  admissibility argument shortens the statements and should remove the need for
  `subsetExchangeMembershipKernel_congr`.

Smaller:

- `compList_append_gen` (a public copy of a private lemma) and `map_dist_join`
  (also inlined twice in `Gate6Deterministic.lean`) belong next to `compList` and
  `Dist`.
- `TwoPileIdealLeg.lean` is 1399 lines. Split off the start-independence section
  and the allocation square.
- `fixedPair_forget_pushforward` is about 220 lines, much of it restating the
  same two cardinality proofs. Name them once. Better: S -> (S \ T, T \ S) is a
  bijection; state it as an `Equiv` and let `map_injective_uniform_mass` finish.
- The ledger has passed 5000 lines and repeats every interval in each addendum.
  Keep intervals only in the headline table. Put elaboration lessons in one notes
  file. An addendum should be: what changed, evidence, next step.
