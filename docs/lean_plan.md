# Lean formalization roadmap (historical gate and proof record)

Historical status date: **2026-11-17**, with later session notes below. This is a reference for original theorem gates and previous proof attempts, not the active execution queue. Use [agent_handoff.md](agent_handoff.md) and the [final repository acceptance ledger](planning/final-repository-acceptance.md) for remaining work (the 2026-11-29 closure matrix is historical). Do not resume a completed old task based on this record. Read `AGENTS.md` before modifying code.

> **Gate 6 status (this session):** batch 1 (`Gate6BadLabels`: bad-label union
> bound + `badLabels_uniform_bound`), batch 2 (a)-(e) (`Gate6TieRank`: `tieRank`
> law = uniform, Key fact B, `tv_maps_le_mismatch`) and **batch 2 (f)** are all
> LANDED. The (f) headline is now the canonical module **`Shufflemath/Gate6F`**
> (in the verified build): `TV(ν_{n,a}, U_{S_n}) ≤ #badLabels/a^n` and
> `≤ choose(n,2)/a`. **Batch 3 (in progress, 2026-02-10):** the three reusable
> TV lemmas for the one-round local-error bound are now all landed — (1)
> `tv_eq_tvFinsupp` (Fintype↔Finsupp TV bridge, `TotalVariation`); (2)
> `tv_map_contraction` (a deterministic pushforward is a TV non-expansion,
> `TotalVariation`); (3) `twoPilePermutationTV_bound` (the two within-pile GSR
> permutation laws' product is within `choose(m,2)/a_L + choose(N-m,2)/a_R` of
> the uniform product, `Gate6F`); (4) `oneRoundTwoPileTV_le_delta1` (that bound
> instantiated at `N=99, m=50, a=2^23`, RHS evaluated to `2401/8388608 = δ1`,
> `Gate6F`). **G6.1 deck-level transport (also this session)** — new module
> `Shufflemath/GSRDeckRound.lean`: `roundEmbedMap N m (pl,pr) = embed_m N m hm pl pr`
> (the deterministic map embedding a within-pile permutation pair into a full-deck
> permutation — note this is `embed_m`, *not* the deck-conjugation `act_d`); 
> `rhoRoundFinite`/`rhoRoundIdeal` push the two-pile product laws (GSR / uniform)
> through it; and `rhoRoundTransport_le_twoPile` + `oneRoundDeckTV_le_delta1` show
> the **deck-level** (full-deck-permutation) one-round finite-vs-ideal TV is within
> the same per-pile collision budget `choose(m,2)/a + choose(N-m,2)/a` (concretely
> `2401/8388608 = δ1`), via `tv_map_contraction` composed with `twoPilePermutationTV_bound`
> — a one-line `le_trans` of the two batch-3 lemmas. **Honest scope note:** 
> `rhoRound` uses `embed_m` + the within-pile `gsrPermutationLaw`; whether it exactly
> equals the *physical* one-round finite-GSR deck law (which may additionally involve a
> left-right `swapPerm` or a different finite-GSR rank model) is a separate modeling
> question — the transport **bound** holds regardless. **Batch 4 building block (also this
> session):** the parameterized telescope in `TelescopeF5.lean` —
> `telescopeBound_le_n_times_d` (generalizes `telescopeBound_le_length` with `1` → a
> parameter `δ`) and `compList_telescope_nstep_le_n_times_d` (two equal-length
> `FiniteKernel` protocols from the same start are within `n·δ` TV when every per-step
> discrepancy is `≤ δ`). **Remaining (batch 4 headline):** instantiate that with the
> per-round discrepancy `δ1` (the GSR round expressed as a `FiniteKernel`, via
> `oneRoundDeckTV_le_delta1`) to get `TV(K³ d0, L³ d0) ≤ 3δ1`, add the ideal 3-round
> chain's residual `q3 = TV(L³ d0, U)` via the triangle inequality, and show
> `3δ1 + q3 < 1/1000` (`gate6_headline_lt_thousandth`). **Landed this batch:** sub-part (a) —
> `gsrRound99_discrepancy_le_δ1` (per-round discrepancy as `kernelDiscrepancy ≤ δ1`) and
> `gate6_headline_telescope` (`TV(K³ d0, U) ≤ q3 + 3·δ1`, conditional on
> `hq3 : TV(L³ d0, U) ≤ q3`), both in `GSRGate6Telescope.lean`. **Batch-3 step-4 CRUX LANDED (this session, `Shufflemath/Gate6Crux.lean` in the verified build):** `TV(fullRoundFinite, fullRoundIdeal) ≤ δ1 = 2401/8388608` for the full-round laws `conv rho99· swapLaw` (common literal-swap factor). Accepted architecture (no `maxHeartbeats 0`, builds in ~6 s): `convAsApply` (convolution with `W` = application of the *same* `permutationActionKernel W`, via `convMapEqApplyMap` at the identity deck) + `convContraction` (one application of the Fintype-free `kernel_apply_lipschitz`) + the committed G6.1 `oneRoundDeckTV_le_delta1` — a 3-step calc, no new collision counting, every lemma generic in `N` except the final specialization. **Sole remaining open
> sub-part: (b) / `hq3`** — FALSE for the state-independent within-pile ideal
> (`gsrRound99Ideal`, TV ≈ 1 ≫ q3; its 3-round chain is one within-pile round, essentially
> singular with uniform); the fulfillable mixing ideal is the state-dependent full-round
> kernel, which is now **Finsupp-representable**: repeated physical rounds are
> `FiniteKernel.run (permutationActionKernel W) t (pointMass d) =
> (powConv W t).map (·.trans d)` (`FiniteDeck.powConvRunEq`, already proved) — no
> constant-output kernel, no `ofFun` joint. The old 10^316 wall (ce0ba37) bound the
> `ofFun` Fintype carrier; the Finsupp `join`/`map` carrier (used by `gate6_crux`)
> stays symbolic in `N`. The on-mission `TV < 1/1000` headline is met
> independently by
> `DobrushinDecay99` (41 perfect exchanges, any macrostate, fiber-uniform start).
> See [agent_handoff.md](agent_handoff.md) and the 2026-11-21 Gate 6 hint doc §5/§6.

> **Gate 6 batch-4 K1 bookkeeping (2026-12-16 session):** the K1 normal-form
> lemmas now BUILD in `Shufflemath/_ProbeGate6K1.lean` (the 3-lemma chain's
> K1 step): (1) `convPush_eq_pointMassComp` — *generic in `N`*:
> `(conv μ W).map (·.act·d) = apply (pointMass d) (comp (PAK μ) (PAK W))`,
> proved by term-level composition of the committed `convMapEqApplyMap` / `←
> apply_comp` / `apply_pointMass` / `permutationActionKernel_eq_map` (no
> rewrite search — the wall-free core); (2) `k1_lhs_bookkeeping` — the 99-card
> instance (`fullRoundIdeal.map (·.act·d)` = point-mass through the composed
> `rho99Ideal`-then-`swapLaw` action kernels); (3) `k1_rhs_bookkeeping` —
> `apply (pointMass d) (exchangeThenLocalReset …) = apply (rawExchangeMembership
> d) localLift` (apply_comp / apply_pointMass / associativity /
> `localLift_preserves_membership` → identity). The **K1 statement**
> assembles with both bookkeeping rewrites; its single remaining `sorry` is
> the known **per-deck orbit-fiber uniformity wall**: at each deck `d`, the
> two-step action kernel `comp (PAK rho99Ideal) (PAK swapLaw)` must equal the
> oracle-exchange + fiber-resample kernel `rawExchangeMembership d |>.map
> localLift` (candidate route: the batch-5b headline machinery adapted to
> kernel equality, or fiber-cardinality equinumerosities F3-style). Key
> proof-engineering lessons (cost a failed build each, recorded in
> `.pi-glla/gate6k1_status.md`): concrete 99!-laden law references must never
> enter an `rw` pattern-search goal (prove generic in N, instantiate by
> `exact`); `act` and `Equiv.trans` are two whnf forms — keep one form per
> proof, bridge by `congrArg + funext + rfl`; fold trailing rewrites into one
> `rw […` list (a separate later tactic errors when an earlier `rw`
> auto-closed the goal). **UPDATE (2026-12-30, 77th session):** this batch-4 K1 was the
> **opposite (local-then-swap) order** — `conv rho99Ideal swapLaw` applies the riffle
> first. The goal's physical round is **swap-then-local** = `conv swapLaw rho99Ideal`,
> whose ideal capstone **`k1_capstone_correct` now builds** in
> `Shufflemath/_ProbeK1correctOrder.lean` (no 99! wall, no K1b counting) — see
> `docs/planning/proof-strategies/2026-12-30-k1-correct-order-crack.md`. The orbit-fiber
> wall / K1b `k1b_count_split` (2b) are symptoms of the wrong order and are moot. Next:
> the finite version, the one-round TV bound, and promotion to a committed module.

> **Toolchain note (2026-02-10):** the library now uses Lean 4.34's `module`
> system (`module` header + `public import` + `@[expose] public section`). See
> `agent_handoff.md` §"Lean 4 module-system migration" for the exact recipe
> (dual `public import`/`public meta import` for `native_decide`, no `private`
> in `@[expose]` sections, EOF scope auto-close). The math and proof content is
> unchanged by this migration.

> **54th session (2026-11-18) — A3 kernel, the double-count's missing lemma found.**
> The active build is the **A3 kernel** (the `hMembershipExchange` capstone, per the
> handoff; G1–G4 and F1/F2 are done). Point-mass (`rawExchangeMembership_pointMass`) and
> part-(i) normalization (`uniformPushforward_pointMass`) are committed. The last blocker
> to `rawExchange_membershipCount_mass` is the general fiber-sum / double-count
> identity `∑ m ∈ S, #{x : f x = m} = #{x : f x ∈ S}`. The 54th session found the
> missing tool: **`Fintype.card_sigma`** (`Data/Fintype/Defs.lean:161`, a `@[simp]`
> lemma `Fintype.card (Σ i, α i) = ∑ i, Fintype.card (α i)`), which the 53rd session's
> grep missed (it only searched `Basic.lean`). The fiber-product-`Equiv` route now works
> except its `right_inv` second component, which is an **`HEq`** over two
> *propositionally*-equal fiber types (`Subtype.ext rfl` is an `Eq`, so it does not
> typecheck). Next: fix that `HEq` (transport into a common fiber type first), or
> avoid the sigma entirely with **`Finset.card_biUnion`** (exists — `Slice.lean:152`).
> Full detail + last-compiling probe: `.pi-glla/53_fiberSum_wip.lean` (54th section);
> resume point: [`agent_handoff.md`](agent_handoff.md).

> **Disintegration session (2026-11-19+) — G3 `bernoulliLaplace_disintegration`
> (LHS + RHS) PROVEN in a WIP probe.** The G3 fiber-disintegration /
> measure-factorization headline — the `bernoulliLaplace` distribution on `Deck N`
> factors as `Dist.uniform (Membership N m) → FibDist (FibType N m) → Deck N`, with
> the pushforward recovering the uniform distribution on `Deck N` — is now **fully
> proved** in a first-class module (`Shufflemath/FiniteDeck/BLDisintegration.lean`,
> target `Shufflemath.FiniteDeck.BLDisintegration`, committed `2c64e78` then renamed), no `sorry`/`admit`. The LHS
> (`Dist.mass (blUniform N m r hm hr) A = 1 / #Membership`) reduces via
> `countFiber_blStationary` + `countFiber_eq_countFiberMemb` + the singleton fiber-sum
> simplification to `#cfMemb · #cfMemb⁻¹ / #choose`, closed by `field_simp` once
> `#cfMemb > 0` is established via the **choose-product form**
> `#cfMemb = choose r c · choose (N-r) (m-c)` with `c = (countInPile A).val` (both
> binomials positive by the `countInPile_admissible` bounds — `Nat.choose_pos` +
> `omega`). The RHS (`Dist.mass (FiberDisintegration.marginalLaw membership) A = 1 / #Membership`)
> follows from `deckCard_eq_membershipFiber` + `field_simp`. This required new
> A3KernelLaw counting-core lemmas (committed `30d49e3`): `countFiber`,
> `countFiberMemb`, `countInPileVal`, `countFiber_blStationary`, `membershipCount`,
> `deckCard_eq_membershipFiber`, and the `blLo`/`blHi` bounds.
> **Next (session 92, 2026-12-16) — G2.9/G2.13 deck-uniform-target DONE (generic).**
> `bernoulliLaplace_disintegration` is promoted to the first-class module
> `Shufflemath/FiniteDeck/BLDisintegration` (`52fbdc9`). On top of it, the **bridge**
> `apply_blStationary_ucfm_locallift_eq_uniformDeck` (`5fd84ac`) proves
> `apply (blStationaryDist p) (comp (UCFM p) localLift) = GSR.uniformDist (Deck p.N)`
> (by `← apply_comp` + the LHS `blStationary_ucfm_eq_marginalMembership` + the
> `FiberDisintegration.marginal_comp_fiber_eq_uniform` recovery — the membership-based
> route that avoids the `project_surjective` wall). And the **generic G2.9/G2.13
> headline** `two_physical_perfect_exchanges_uniform_deck` (`de7638a`) proves, for any
> `n`, `TV(run (physical 2..n-exchange, lifted) n (lifted x0), GSR.uniformDist (Deck N)) =
> TV(run (blExchangeKernel) n (x0), blStationaryDist)` — the 99-card G2.9 (n=2) / G2.13
> (n=3) instantiations. (Session 92's "remaining 99-card-only" pointer here is superseded:
> see session 93 below — both the 99-card two- and three-exchange *unconditional* headlines
> are discharged and in the tree.)
> **Next (session 93, 2026-12-16) — 99-card three-exchange DONE (G2.13 / G3.6).**
> Added `three_physical_perfect_exchanges_uniform_of_counts` +
> `three_physical_perfect_exchanges_uniform_unconditional` to
> `Shufflemath/CommanderFullDeckDisintegration` — the 99-card three-physical-perfect-exchange
> exact-rational headline (TV = `172379525755689183991816396516567920780192827919620440221147749 /
> 6691837923759692633601708022649918108038775216019298375918637677488`), a direct parallel of the
> two-exchange pair (n=2 → n=3: `run … 3`, the 3-step `FiberLifting.run_tv_eq_macro`,
> `commander_tv_after_three_semantic`; the same A3 `hMembershipExchange_kernel` discharges the
> per-shuffle premise — no new exchange hypothesis). Completes G2.9/13 in **both** the generic
> (session 92) and 99-card exact-rational forms, and G3.6. **F4.2 permutation-law wall RESOLVED (this session):** the GSR's law is now a genuine
> `Dist (Equiv.Perm (Fin n))` — `GSRPermutationLaw.gsrPermutationLaw` (the `ν_{n,a}` of the
> `2026-11-20` Section 3 "transport") plus `idealShuffle_canonical_eq_permPushforward` /
> `idealShuffle_canonical_eq_permLaw`, and the pointwise capstone
> `GSRF42KeyOrder.stableBuckets_eq_orderByNewPosition` (the `List (Fin n) →
> Equiv.Perm (Fin n)` transport). **Next deep item:** the F5 `perDeckBridge` →
> `uniformFiber_intertwines` (WIP `_Probe47u.lean`). **Gate 8's Dobrushin half DONE (this
> audit):** the non-degenerate full-deck Dobrushin coefficient now has a concrete rational
> bound — see the F5 section (`DobrushinDecay99.blExchange_dobrushinCoeff_le`:
> `dobrushinCoeff (blExchangeKernel commanderBLParams) ≤ 1 − w50 25 25 ≈ 0.8424`, and the
> headline `physicalExchange_decay_41_lt_thousand`: 41 exchanges → TV < `1/1000`). Gate 8's
> bounded-optimization half stays deferred (competitor lower bounds). per the `2026-11-24`
> review follow-up check-off.
> **G1 edge cases DONE (`f3fc08f`):** new module `Shufflemath/FiniteDeck/G1EdgeCases`
> (imports only the generic G1 modules `TwoPile`/`TwoPileFiber` + Mathlib — no
> `Commander*`) records that the boundary parameter values are well-formed and
> non-degenerate: `#(Deck 0) = 1`, `#(Membership N 0) = 1`, `#(Membership N N) = 1`,
> `#(Membership 0 0) = 1` — the goal's G1 edge-case acceptance item. **Remaining
> item 4:** T2 (generic `Membership N m` histogram-fiber = `choose r marked · choose
> (N-r) unmarked`) and T3-to-BL (`count ∘ subsetExchange = blExchange N m r k`).

## Objective and model boundary

Produce a theorem for a *specified finite physical protocol* on 99 individually
identified cards: an explicit upper bound on total variation from uniform,
with an explicit physical-action cost. Eventually certify a minimum-cost
protocol in a declared finite action class. Do not confuse these statements:

1. **50-state Bernoulli--Laplace (BL) count chain:** remembers only how many
   of the original 50 left cards are in the 50-card left pile.
2. **Canonical oracle:** projects a full permutation to the count, takes a BL
   step, then resamples an arbitrary deck uniformly from the new count fiber.
3. **Physical perfect-local operation:** exchanges *selected positions* across
   piles and subsequently randomizes order *within each existing pile*.
4. **Finite-GSR physical operation:** the previous operation with finite
   independent-label riffles instead of uniform within-pile permutations.

The canonical oracle is not pointwise equal to the physical perfect-local
kernel on arbitrary ordered decks. The relevant physical theorem is an
**intertwining after a fiber-uniform input**, mediated by named-card pile
membership. See [full_deck_oracle_bridge.md](full_deck_oracle_bridge.md) and
[commander_fiber_disintegration.md](commander_fiber_disintegration.md).

## Implemented foundations (do not reimplement)

| Area | File(s) | Actual result and scope |
|---|---|---|
| Finite exact probability | `Finite`, `Matrix`, `TotalVariation` | `StdSimplex Rat`, kernels, stochastic-matrix bridge, exact TV |
| Kernel error/composition | `Perturbation`, `Dobrushin`, `ProtocolCertificate`, `Cost` | Weighted TV telescope, contraction and generic cost/error interfaces |
| BL macro chain | `BernoulliLaplace`, `BernoulliLaplaceGeneral`, `BernoulliLaplaceFiber`, `BernoulliLaplaceCommanderBridge` | General normalization, stationarity, reversibility, first centered eigenfunction and Commander specialization; exact 2-/3-step TV values |
| Array/semantic bridge | `BernoulliLaplaceSemantic` | Exact array runs and semantic `FiniteKernel` runs agree |
| Inverse GSR | `GSR` | **Complete.** `productLabelShuffle a b (uniform) (uniform) = idealShuffle n (a*b)` is proved (`productLabelShuffle_uniform_eq_ideal`), from the joint-distribution bridge, the `labelReparam` pushforward, and sorting compatibility |
| Generic macro/micro TV | `FiberLifting`, `OracleRefinement` | Recoverable-lift TV isometry and canonical oracle intertwining, including schedule results |
| Physical refinement interface | `PhysicalRefinement` | Conditional full-deck physical TV bound using a perfect-local reference and weighted row error |
| Actual 99-card deck | `CommanderPermutation`, `CommanderFiberWitness` | `Equiv.Perm (Fin 99)`, count projection, explicit witness for each of the 50 fibers |
| Uniform fiber algebra | `FiberDisintegration` | Fiber law, marginal law, recovery, and generic unequal-fiber disintegration |
| Physical exchange reduction | `PhysicalExchangeReduction` | Conditional membership-level exchange implies macro-to-full intertwining |
| Commander full-deck consequences | `CommanderFullDeckDisintegration` | Exact 2-/3-step oracle-to-*uniform* theorems **assuming `HasCommanderFiberCounts`**; physical theorem has further explicit membership premises |

**Verification status, not mathematical scope:** The October 21
fiber/disintegration tranche, including the final `FiberDisintegration.lean`
v3 correction, is **compiled and verified by the user's established local
workflow**. Moving to the documentation handoff confirms completion: the
user reports build errors explicitly, rather than pasting every successful
build. Do not reopen this compilation question without concrete contrary
evidence. The 35 passing Python regression tests supplement the Lean work;
they do not establish the separate, still-open F1-F5 theorems.

`Shufflemath.lean` does **not** import every optional target, so a plain
`lake build` alone is insufficient to check the full-deck modules. The costly
`dev/BernoulliLaplacePairOptimality.lean` proof is also intentionally opt-in.

## Current entry point

> **G7 current thread (2026-11-26, session 99):** (session 101, 2026-11-27 update): the known-vs-unknown identity extension is **COMPLETE**. Session 100 landed the ordered-`m`-tuple machinery (`handTuple`, `tupleEmb`/`tupleEquiv`, `tupleBlocks` partition, `tupleTransitive`, `tupleFiber`, `handTuple_trans`, `tuple_trans_image`/`tuple_fiber_card`, `tuple_fiber_empty_of_not_injective`); session 101 lands the two remaining pieces: (1) **`tupleExtensionEquiv`** — the extension bijection `{q : Fin (k+1) -> Fin N // Injective q} ≃ Σ (q : {q' : Fin k -> Fin N // Injective q'}), {c : Fin N // c not in image q.1 univ}` (`Fin.lastCases` extension via `Equiv.ofBijective`); (2) **`card_injective`** — the injective-`m`-tuple count `Fintype.card {q : Fin m -> Fin N // Injective q} = N.descFactorial m` (the falling-factorial count, by induction via the extension equiv + complement count `N - k`); and (3) **`tuple_uniform_law`** — the headline: every injective ordered `m`-tuple carries mass `1 / (N.descFactorial m)` under the uniform deck law (the ordered-tuple analog of `handSet_uniform_law`; `sum_fiber_card` + `card_injective` + `tuple_fiber_card` + `uniformMap_mass_card`). The `m = 0` and `m = N` cases are degenerate but sound. The only remaining parked G7 item is the run composed with the deal/draw/discard actions (new carrier architecture — `Allocation N p n` vs `CapacityState N` — not a tactic fix). The set-level secrecy laws (hand secrecy, joint hand + next-block law), the 2-position ordered law, and the ordered-tuple law are the current G7 state. The general k-step heterogeneous run remains parked (dependent-inductive wall, recorded in UniformTransport.lean). The G5capstone below is at the landed two-pile/two-color scope.

> **A2 current thread (2026-11-27, session 103):** the A2 terminal-only 99-card protocol landed in the new canonical module `Shufflemath/FiniteDeck/TerminalReset.lean` (added to the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`; full build green — 37/37 tests, 0 sorry/admit). Target: `terminal23_anyDeck` — three independent 25-position exchanges between piles of sizes 50 and 49 (no local riffles between exchanges) followed by one final corrected finite kernel, from **any** deterministic deck, lands within total variation `< 1/1000` of the uniform 99! deck. Assembly (the evening guide's A2): `S` = `PAK swapLaw`, `H` = `PAK rho99Ideal`, `F` = `PAK correctedFiniteLaw99`, `L := comp S H` (all small defs); `H = idealLocalReset` (`k1_idealKernel_eq_membershipLift`); `L = idealFullRound` and `L = g6ThreeRoundFiniteKernel` (K1 swap-first; `g6_3round_idealKernel_eq_fullRound`); `comp H L = L` by `idealLocalReset_absorption`; the deletion identity `apply (run S 3 mu) H = run L 3 mu` (`lastReset_run S H _ mu 2`); the ideal leg `≤ q3` from segDeck (`ideal3_point_tv_le_q3` — the `hbridge` block from `corrected_threeRound_headline` re-isolated); extension to **every** deterministic start via `action_comp_eq_conv` + `action_run_tv_noise` (at `d` and `segDeck`, same `powConv … 3` law); a single perturbation of the final kernel (`rowTV_le_delta1`: every row of `F` within `δ1` of the same row of `H` via `permutationActionKernel_eq_map` + `tv_map_contraction`, with `correctedFiniteLaw99_tv_eq_rho99Finite` + `oneRoundDeckTV_le_delta1` + `δ1_eq_2401_over_8388608`); triangle inequality against `apply nu H` + `apply_tv_of_row_bound` (NOT a three-step `3·δ1` budget); `q3 + δ1 < 1/1000` by `norm_num`. The concrete budgets `q3`/`δ1` were already landed in `Gate6FiniteGSR.lean`. Remaining A2 follow-ups: the binary-riffle specialization (22+22/22+21 over `rhoRoundFiniteCorrected`, as B describes) — not in scope of this landing. (Session 110, 2026-11-27 update — **the `22+22/22+21` specialization is now landed**, closing the remaining A3 follow-up: in `Gate6Corrected.lean` — `rhoRoundIdeal_a_independent` (the ideal law is alphabet-independent, `rfl`), `rhoRoundFiniteCorrected_tv_eq_rhoRoundFinite` (the corrected law's TV equals the uncorrected law's, generic — `permInverseEquiv` bijection), `rhoRoundFiniteCorrected_tv_eq_rhoRoundFiniteIdeal` (the direct corrected-vs-plain-ideal comparison), `rhoRoundFiniteCorrectedU` (the unequal-alphabets corrected law — the product of the two within-pile pullback laws pushed through `roundEmbedMap` — with `rhoRoundFiniteCorrectedU_eq_rhoRoundFiniteCorrected` collapsing it to the corrected law at equal alphabets) and `rhoRoundFiniteCorrectedU_tv_le` (the generic unequal-alphabets transport bound `choose(m,2)/aL + choose(N-m,2)/aR`, via map-contraction + the common `(symm,symm)` product pushforward + `twoPilePermutationTV_bound`); in `TerminalReset.lean` — `rowTV_22_22` (the `a=2^22` row bound, `2401/2^22`), `rowTV_22_21` (the `(2^22)`-left / `(2^21)`-right row bound, `1225/2^22 + 1176/2^21`), `terminal_anyDeck_of_row_bound` (the single general interface — any final kernel `F` with rows within `δ` of the ideal reset lands `< 1/1000` provided `q3 + δ < 1/1000`) and the two concrete certificates `terminal_22_22_anyDeck` and `terminal_22_21_anyDeck` (three literal exchanges + one final corrected finite kernel, 44/43 binary riffles respectively, from any deterministic deck, `< 1/1000`). The `22+22` certificate uses `rhoRoundFiniteCorrected` at `a=2^22`; the `22+21` certificate uses the unequal-alphabets law. The ideal law is independent of `a` throughout (`rhoRoundIdeal_a_independent`, `rfl`), so `H` is unchanged. Full build green — the aggregator `Shufflemath` builds, 0 sorry/admit.)


> **Binary-riffle bridge (2026-11-27, session 107):** the `a`-label GSR ↔ deck-action identification is now landed as its own canonical module `Shufflemath/FiniteDeck/BinaryStableSort.lean` (added to the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`; full build green — 37/37 tests, 0 sorry/admit). Contents: (1) the **deck-as-list encoding** `encodeDeck` + `encodeDeck_injective` and `encodeInv`/`encodeInv_leftInverse` (a left inverse via `Classical.choose`, used only to cancel the common `map encodeDeck`); (2) the **commuting square** `permutationActionKernel_pullLaw_map_encode` — pushing the pullback-noise deck kernel `PAK pullLaw_a` at an arbitrary deck through `encodeDeck` yields exactly the list-side `idealShuffle` law at the encoded deck (the hLHS/hRHS/hinv chain, then `stableBuckets_eq_orderByNewPosition`); (3) the **kernel-level commuting square** `kernel_commuting_square` — `PAK pullLaw_a ; det encode = det encode ; idealShuffle` — via `FiniteKernel.apply_deterministic` + `apply_pointMass`; (4) the `a = 1` degenerate case — `rankEquiv_a1` (`rankEquiv n 1 ℓ = refl`, via the `rankVal_a1` identity), `gsrPermutationLaw_a1` and `pullLaw_a1` (both are `pointMass refl`, via `map_const` and `map_single`); (5) the **kernel composition law** `comp_pullLaw` — `PAK pullLaw_a ; PAK pullLaw_b = PAK pullLaw_(a*b)` — proved by pulling both sides through `encodeDeck` and cancelling by `cancel_map_leftInverse`, the LHS reducing via `apply_observation` to the list-side `idealShuffle a ; idealShuffle b` = product-label shuffle = `idealShuffle (a*b)` (`idealShuffle_comp` + `productLabelShuffle_uniform_eq_ideal`); and (6) the **binary-riffle bridge** `compPow_pullLaw` — `compPow (PAK pullLaw_2) t = PAK pullLaw_(2^t)` — by induction on `t` (base case `identity_eq_pak_pullLaw_one`, step `comp_pullLaw` at `(2^t, 2)`), the genuine `t`-fold binary stable-sort ↔ single `2^t`-label stable-sort identification. **Step 6 (2026-11-27, same session) landed the two-pile embedding half too:** `embed_m_mul` (componentwise within-pile multiplication becomes deck multiplication — `embed_m N m hm (pl₁ * pl₂) (pr₁ * pr₂) = embed_m N m hm pl₁ pr₁ * embed_m N m hm pl₂ pr₂` — pointwise on left/right positions via `embed_m_left`/`embed_m_right` + `perm_mul_eq_trans_flip`/`Equiv.trans_apply`), `roundEmbedMap_mul` (the map-version corollary — `roundEmbedMap (p.1 * p'.1, p.2 * p'.2) = roundEmbedMap p * roundEmbedMap p'`), `embed_m_pow` (the `t`-fold homomorphism — `embed_m pl^t pr^t = (embed_m pl pr)^t` — by induction via `embed_m_mul` + `pow_succ`), and two law-level pins: `compPow_pullLaw_apply_pointMass` (the `t`-fold binary kernel applied to a deterministic start `d` equals the `2^t`-label kernel at `d`) and `binary23_eq_compPow_pullLaw_23` (the concrete 23-riffle/`2^23`-label specialization the `rhoRoundFiniteCorrected` law uses). The concrete `rhoRoundFiniteCorrected`-as-product-pullback-law identity is now **landed** (session 108, 2026-11-27, in `Shufflemath/FiniteDeck/Gate6Corrected.lean`): `rhoRoundFiniteCorrected_eq_productPullLaw` — `rhoRoundFiniteCorrected N m hm hLpos hRpos a ha = (distProduct (pullLaw m a ha hLpos) (pullLaw (N−m) a ha hRpos)).map roundEmbedMap` — the map-composition chain `distProduct_map_comp` (the product-pushforward identity added to `Shufflemath/Finite.lean`, proved by `ext` + fiber-sum bookkeeping on both sides) + `Convexity.StdSimplex.map_map` + the per-pile-`symm` `roundEmbedMap_symm`, together with the concrete 99-card specialization `correctedFiniteLaw99_eq_productPullLaw`. The **paired two-pile `t_L/t_R` composition** (the `23`-binary-riffle-per-pile ↔ `2^23`-label full-deck kernel identification — needs the list-side two-pile law identification, not a tactic fix) remains the A2 follow-up. This is the general `2^t`-label content the A2 follow-up (`22+22/22+21` binary riffles) stands on; the concrete `2^23`-label specialization is in place.
> **Binary-riffle bridge (2026-11-27, session 109):** the kernel-level and law-level two-pile composition laws are LANDED in `Shufflemath/FiniteDeck/BinaryStableSort.lean` (full build green — 37/37 tests, 0 sorry/admit). Contents: (1) **`comp_pak_eq_pak_conv`** — the one-step `*`-composition of action kernels: `PAK W ; PAK W' = PAK (conv W W')` — the composition of two action kernels is the action kernel of the `*`-convolution of the noise laws (proved by `funext d` + the `convMapEqApplyMap` bridge in `Shufflemath/Finite.lean`); (2) **`compPow_pak_eq_pak_powConv`** — the `t`-fold composition of an action kernel is the action kernel of the `t`-fold convolution power (induction on `t`; base `compPow 0 = identity` = the point mass at the identity deck, `compPow_zero` + `map_single` + `refl_trans`; step `compPow_succ` + `comp_pak_eq_pak_conv` + definitional reduction of `powConv`); (3) **`compPow_rhoRoundFinite` / `compPow_rhoRoundFinite_apply_pointMass`** — the two-pile binary-riffle bridge at kernel level (`compPow (PAK (rhoRoundFinite N m hm hLpos hRpos 2)) t = PAK (powConv (rhoRoundFinite N m hm hLpos hRpos 2) t)`) and per-deck level (the `t`-fold kernel applied to `pointMass d`); (4) **`permutationActionKernel_injective`** — the action kernel is injective at the identity deck (`PAK S = PAK T → S = T`; the `p.trans (refl) = id` pushforward cancellation + `map_id`); (5) **`conv_pullLaw`** — the law-level composition of the pullback laws is the pullback law of the product (`conv (pullLaw n a ha hn) (pullLaw n b hb hn) = pullLaw n (a*b)`), proved via `permutationActionKernel_injective` + kernel-level `comp_pullLaw`; (6) **`powConv_pullLaw`** — the law-level binary-riffle bridge: `powConv (pullLaw n 2) t = pullLaw n (2^t)` (induction on `t`; base `pullLaw_a1` + `powConv 0 = pointMass refl`; step `conv_pullLaw` at (2^t, 2) + `2^t * 2 = 2^(t+1)` by definitional reduction) — the law-level form of the `2^t`-label identification, independent of the kernel-level `compPow_pullLaw`. The kernel-level `t`-fold bridge is now complete and the law-level form is landed; the remaining A2 follow-up is unchanged: the `2^t`-label ↔ per-pile `t_L/t_R` binary-riffle identification (list-side two-pile law identification), not a tactic fix.

> **A4 current thread (2026-11-27, session 105):** the A4 exchange-count lower bound landed in the new canonical module `Shufflemath/FiniteDeck/TerminalResetLower.lean` (added to the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`; full build green — 37/37 tests, 0 sorry/admit). Target from the evening guide (section A4): any schedule using **at most two** uniform 25-position exchanges between the same fixed piles, with any intervening membership-preserving shuffles, fails the worst-case `1/1000` target. Assembly: (1) the **stationarity** of the uniform deck under `PAK noise` (`uniform_stationary_pak`, via the singleton-fiber identity `mass_map_trans_single` and the weight-reindexing bijection `reindexWeights`), hence under the full-round kernel `L = comp S H` (`uniform_stationary_L`) and the terminal reset `H` (`uniform_stationary_H`); (2) **exact 2-exchange TV** — the ideal 2-exchange run from any deterministic start is at TV exactly `q2` (`ideal2_segDeck_tv_eq_q2` — the `two_physical_perfect_exchanges_uniform_unconditional` once-over, re-isolated via the same `ideal_reset_run_eq_point`/`apply_segDeck_idealKernel_eq` one-step bridge used for A2's q3 — then deck-relabeling transport via `action_run_tv_noise`); (3) **numeric close** — `q2 > 1/1000` (`q2_gt_thousandth`, `norm_num`); (4) **fewer-than-two** — TV contraction along `L` with stationarity (`Dist.kernel_contraction`): the 1-exchange (`ideal1_anyDeck_tv_ge_q2`) and 0-exchange (`ideal0_anyDeck_tv_ge_q2`) protocols have TV at least `q2`. (5) **The general-schedule form (NEW, session 105)** — arbitrary interspersed membership-preserving kernels `J_i` with **at most two exchanges and at least one** exchange, from any deterministic start, fails the worst-case `1/1000` target (`general_schedule_tv_gt_thousandth`): the observation-level deletion at the deck level is landed in the new canonical module `Shufflemath/FiniteDeck/GeneralSchedule.lean` (`MembershipPreserving`, `ScheduleStep`, `countExchanges`, `buildSchedule`, `membership_readback_apply_J`, `membership_readback_apply_exchange`, `comp_S_det_membership`, `comp_L_det_membership`, `comp_compPow_eq_compPow_succ`, `membership_readback_schedule`, `run_L_readback`, `schedule_then_H`, `run_L_succ`, `general_schedule_H_erased`) — the membership read-back after an arbitrary schedule is exactly `Q^t` independent of the within-pile order and the identity/order of the shuffles; applying the terminal reset `H` to an arbitrary schedule output erases only within-pile order and leaves `run L t mu` (`schedule_then_H` + `run_L_succ` + `general_schedule_H_erased`) — then kernel contraction under `H` (`uniform_stationary_H` + `general_schedule_tv_ge_ideal`) gives `TV(run L t mu, uniform) ≤ TV(apply mu (buildSchedule sch), uniform)`, and the t = 1 (≥ q2) and t = 2 (= q2) bounds compose into the full bound. **Zero-exchange case (NEW, session 106, 2026-11-27):** the *general* zero-exchange case is now landed in `TerminalResetLower.lean` (`zero_exchange_schedule_tv_gt_thousandth`) — an arbitrary schedule of membership-preserving shuffles with **no exchanges**, from any deterministic start, fails the worst-case `1/1000` target. The chain: the membership read-back of the output is the initial membership read-back (`membership_readback_schedule` with `countExchanges = 0` reduces to the identity — the same `compPow idealMembershipKernel 0` identity used elsewhere); the uniform deck's membership law is uniform over the valid memberships (`uniform_membership_mass` — the fixed `Nat.choose 99 50` fiber count, bridged through the `leftCards`/`handSet` identity — `leftCards_eq_handSet` — and `handSet_uniform_law`, plus the fiber-count bijection `hcount`); TV contraction under the membership pushforward (`tv_map_contraction`) lower-bounds the output's TV by the membership-level TV; the membership-level TV of the start point mass is `1 - 1/choose 99 50` (`Dist.tv_pointMass` — a generic `TotalVariation.lean` addition — + `uniform_membership_mass`, numeric close `Nat.choose 99 50 ≥ 2`). The 0-intersperse terminal-only case remains covered by `ideal0_anyDeck_tv_ge_q2`. With this, the A4 assembly is complete: at most two exchanges, with any intervening membership-preserving shuffles, fails the target in all cases.

> **G5 / Gate-6-A thread (session 85, commit `10d9bef`):** the operator-supplied qwen1125
> candidate building blocks are now integrated — `Shufflemath/FiniteDeck/Partition.lean`
> (B1 partition/Sigma/gluing) and `Shufflemath/Gate6K1Bridges.lean` (A0–A4 Gate-6 generic
> bridges) — both in the aggregator and `./dev/verify_next_phase.sh` (green, 37 tests).
> **Next on that thread:** write the A1–A4 / B1–B4 theorems on top of those blocks, per
> `docs/planning/proof-strategies/2026-11-25-gate6-and-multipile-executable-handoff.md`
> (B1 is now largely satisfied by `Partition.lean`; B2 fiber bijection → `twoPile_equivFiber`+
> `glueBlocks`; B3 histogram counting; B4 multi-pile TV). The parallel session-83/84 Gate-6
> three-round thread below is unchanged.
>
> **G5 resume point (2026-12-31/32 update):** the two structural walls from the 2026-12-31
> follow-up are now **resolved and landed**.  A further increment landed 2026-11-26 (session 99):
> **the G5 capstone (two-pile/two-color scope) is landed** — `histogramExchange_stochastic_stationary`
> in `Shufflemath/FiniteDeck/HistogramFiber.lean` — the three landed pillars assembled as one
> named headline: the histogram-level two-pile exchange kernel is a stochastic kernel (row-sum 1
> over the valid histogram state space), the lumped π law is stationary under the kernel (πK = π
> at every valid target), and the π law is a probability (`∑ π(X) = 1`). The many-pile
> `∏_c Sym(color^{-1}(c))` orbit-class theorem remains parked (documented as the open extension
> in the G5 strategy note). (1) `Histograms.lean` (B3 lumping core) builds
> green (import-exposure fix) and is integrated. (2) The general-`k` product-factorial fiber
> count is **landed and green**: `multiPile_equivFiber` (fiber ≃ per-pile equiv family) +
> `multiPile_card : Fintype.card (MultiFiber N k P C) = ∏_i (|C i|)!` in
> `Shufflemath/FiniteDeck/MultiPileFiber.lean`, via `Equiv.ofBijective` + `Fintype.card_congr`
> + `Fintype.card_pi` + `Fintype.card_perm` — the route the `letI`-on-`∀`-subtype wall
> strategy doc prescribed. The 3-pile, 2-category example (`ThreePileTwoColor.lean`) is green.
> **Session 112 (2026-11-27):** the two-pile `fixed-pair` exchange kernel landed in a new canonical
> module `Shufflemath/FiniteDeck/FixedPairExchange.lean` — the allocation-independent `Pick s k` choice type
> (k-subsets of `Fin s`), the pile-specific card-set bijection `mapPick A i k`, the raw exchanged-owner
> `fixedPairOwner` (picked `U` → pile `j`, picked `V` → pile `i`, other cards unchanged), the three pile-set
> identities (`fixedPairOwner_filter_i/j/other` — old pile minus picked cards plus the incoming picked set),
> per-pile capacity preservation (`fixedPairOwner_card_i/j/other`, `fixedPairOwner_card`), the well-defined
> exchanged allocation `fixedPairAlloc`, and the **crux** `fixedPairAlloc_injective` — the exchanged allocation
> determines both picked card sets (via the pile-`i` equality with the `sdiff`-intersection trick: the incoming
> picked sets are disjoint from the exchanged pile (`pileCard_disjoint` + `Finset.disjoint_right.mp`), so the
> sdiff-intersection cancels the incoming set and recovers the outgoing set; then the `mapPick` image-injection
> recovers the index finsets via `Finset.image_inj`). On top: `fixedPairKernel` — the normalized two-pile `k`-subset
> swap as a pushforward of the uniform law over the (allocation-independent) noise `Pick (n i) k × Pick (n j) k` —
> and `fixedPairKernel_mass` (`1 / card Noise` at the points in the range, `0` elsewhere, via
> `GSR.map_injective_uniform_mass` + injectivity), `fixedPairKernel_rowSum` (total mass exactly `1`).
> Wired into the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`. Full build green
> (9044 jobs), 37/37 tests pass, 0 sorry/admit.
> **Session 112 (2026-11-27, final + kernel symmetry):** `fixedPairOwner_swap` /
`fixedPairAlloc_swap` / `fixedPairKernel_swap` landed — the fixed-pair kernel is symmetric in the two
piles: the owner function is symmetric (the two condition branches swap, disjointness kills the
cross-branch test), the exchanged allocation is symmetric, and the kernel is symmetric as a distribution —
the same allocations (via `fixedPairAlloc_swap`) with the same mass (the binomial denominator symmetric in
the two piles' factors). The fixed-pair analog of `exchangeTargets_symmetric` / `lumpedTransition_swap`.
0 sorries, build green (3194 jobs), 37/37 tests.

> **Session 112 (2026-11-27, final + uniform-range identity):** `uniformOverRange` +
`fixedPairKernel_eq_uniformOverRange` landed — the semantic capstone of the fixed-pair
exchange arc: the kernel is literally the uniform law over its range, pushed forward through the
subtype's coercion (Dist-level equality, not just the mass-level corollaries). Route: `ext` + `change`
(weights→mass) + `fixedPairKernel_mass_choose` on the LHS + `unfold uniformOverRange` +
`GSR.map_injective_uniform_mass` rw on the RHS + the `hcond` condition rewrite (`simp only`) +
`fixedPairAlloc_range_card` + `Nat.cast_mul`. 0 sorries, build green (3194 jobs), 37/37 tests.

> **Session 112 (2026-11-27, final + range row-sum):** `fixedPairKernel_range_rowSum` landed — the
row-sum over the range of the injective fixed-pair exchange map is exactly `1`: the mass at each range
point is `1/M` (`fixedPairKernel_mass_choose`) and the range has exactly `M` points (`fixedPairAlloc_range_card`),
so `M * (1/M) = 1`. This ties the Pick-level bijection (two-sided transport) to the kernel's
uniform-range structure. 0 sorries, build green (3194 jobs), 37/37 tests.

> **Session 112 (2026-11-27, final + range count):** `fixedPairAlloc_range_card` landed — the
distinct exchanged allocations are exactly the image of the injective fixed-pair exchange map, so the
range has exactly `Nat.choose (n i) k * Nat.choose (n j) k` points — the same denominator as the kernel
mass (`fixedPairKernel_mass_choose`). Hence the row-sum over the range is exactly `1`. Via Classical +
Fintype.card_congr on the injective map; 0 sorries, build green (3194 jobs), 37/37 tests.

> **Session 112 (2026-11-27, final + binomial mass):** `fixedPairKernel_mass_choose` landed —
the denominator of the fixed-pair kernel is the product of the two per-pile binomials (`Nat.choose (n i) k * Nat.choose (n j) k`), the two-pile analog of the T5 denominator. Pick.card + Fintype.card_prod + Nat.cast_mul; 0 sorries, build green (3194 jobs), 37/37 tests.

> **Session 112 (2026-11-27, final + in-situ consumption):** `fixedPairAlloc_injective` now consumes
the two-sided transport in-situ — the last step uses `mapPick_injective` (a corollary of
`mapPick_eq_of_card_eq`) directly for both piles, eliminating the duplicated finset-level
`Finset.image_inj` route. Build green (3194 jobs), 37/37 tests.

> **Session 112 (2026-11-27, final + delegation):** `mapPick_injective` is now a first-class
corollary of `mapPick_eq_of_card_eq` (the two-sided transport) — the card set determines the pick;
the two-sided transport is genuinely consumed by the allocation machinery, not just parallel to it.
Build green (3194 jobs), 37/37 tests.

> **Session 112 (2026-11-27, final + corollaries):** the two-sided transport is now also consumed —
`mapPickEquiv_injective` (`Function.Injective (mapPickEquiv A i k)`, one line via `Equiv.injective`)
and `mapPick_eq_of_card_eq` (two picks whose card sets are equal are equal — the card set determines
the pick, via `Subtype.ext` on the card-set equality + the equiv's injectivity). 0 sorries, build
green, 37/37 tests.

> **Session 112 (2026-11-27, final + transport):** the two-sided transport is now a first-class
object — `pileCardSet` (the `k`-subsets of pile `i`'s cards) and `mapPickEquiv` — the two-sided
`Equiv (Pick (n i) k) (pileCardSet A i k)` with `mapPick` as the forward map and `pickOfCardSet'` as
the inverse. Both round trips are the landed two-sided identities: left_inv is
`pickOfCardSet'_mapPick` (the full reverse identity) and right_inv is the card-hypothesis round trip
`mapPick_pickOfCardSet'` (the card set of the built pick is `W` — proved by the same
`ext` + image-image chain as `mapPick_pickOfCardSet`). 0 sorries, full build green, 37/37 tests.

> **Session 112 (2026-11-27, final):** the reverse identity is now fully landed — `pickOfCardSet'`
(the card-hypothesis restatement: the pick whose card set is exactly `W`, annotated with the known
`k` via `hcard : W.card = k` instead of the suffix `W.card`) and `pickOfCardSet'_mapPick`
(`pickOfCardSet' A i (mapPick A i u) hsub (mapPick_card A i u) = u` — the full Pick-level identity,
proved via `ext` + the same image-image membership chain as the finset-level identity; the two sides
are picks of the same type `Pick (n i) k`, so no `Equiv.cast` is needed and the dependent-subtype wall
— the cast projection not reducing — is bypassed cleanly). The finset-level `pickOfCardSet_mapPick_underlying`
is strictly subsumed by this. Built and verified at the two-sided level; 37/37 tests, 0 sorries.

> **Session 112 (2026-11-27, continuation):** the mapPick bijection is now two-sided at the card-set
direction: `pickOfCardSet` (the reverse of `mapPick`: the pick whose card set is exactly `W`, via the
size-bijection applied backwards through `pileEquivOf`, with the card count via `card_image_of_injOn`
and `Fintype.card_coe`), `mapPick_pickOfCardSet` (the round trip: the card set of the built pick is
`W`), `mapPick_injective` (two picks with the same card set are equal), and
`pickOfCardSet_mapPick_underlying` (the underlying index finset of the pick built from
`mapPick A i u` is the original index finset `u.1` — the finset-level content of the reverse identity,
proved via ext + image-image membership + equiv injectivity + symm_apply_apply). Wired into the
aggregator and verify script (unchanged); build green, 37/37 tests. The full subtype identity
`Equiv.cast (congrArg (fun c => Pick (n i) c) (mapPick_card A i u)) (pickOfCardSet ...) = u`
remains **recorded as a parked item** — the cast projection does not reduce definitionally and no
subtype-cast simp lemma exists in this Mathlib (the dependent-subtype friction documented in the G5
strategy note) — not faked; the finset-level content is the honest, landed half.
> **Session 113 (2026-11-27, continuation):** the fixed-pair transport arc landed — the
> cell-bijection transport of the exchanged allocation. On top of the landed two-sided
> transport (`pileCardSet` / `mapPickEquiv`) and the `fixedPairAlloc` machinery, the
> histogram-level cell-bijection `sigmaEquiv` is built and the `signedHist_transport`
> identity lands the two-sided transport all the way to the allocation level: for any two
> allocations `A`, `B` with `signedHist color A = signedHist color B`, the transported
> fixed-pair allocation of the transport pair `⟨pilePickEquiv B i k z.1, pilePickEquiv B j k z.2⟩`
> has the same signed histogram as the A-side allocation at `z` (via the cell-bijection
> `sigmaEquiv` — glued per-cell bijections over `cellSet color A z` — with `ownerCell`
> equivariance `ownerCell_sigmaEquiv`/`color_sigmaEquiv` and the pile-level membership
> transport `image_sigmaEquiv_mem_iff'`/`cardEquiv_forward_subset`/`cardEquiv_forward_card`/
> `cardEquiv_inverse_subset`/`cardEquiv_inverse_card`, and the card-set transport
> `cardSetEquiv` (an `Equiv (pileCardSet A i k) (pileCardSet B i k)` — the σ-image of the
> card set, via the injective cell-bijection and the two card-count equalities), giving
> `pilePickEquiv` (an `Equiv (Pick (n i) k) (Pick (n i) k)` via the mapPick transport chain)
> and `mapPick_pilePickEquiv`). On top: `fixedPairOwner_sigmaEquiv` (the transported pair's
> owner equals the σ-image of the A-side owner — case analysis on the image membership of
> the two piles, using `image_sigmaEquiv_mem_iff'` to transport the membership into the
> σ-symm side) and `signedHist_transport` (the cell-histogram identity — the σ-image of
> the target cell set equals the cell set of the transported pair, via `ext` +
> `Finset.mem_image`/`Finset.mem_filter` — `hbij`, then `card_image_of_injective`), and
> finally **`fixedPairKernel_strong_lumpable`** — the kernel-level corollary: for two
> signed-hist-equal allocations, the fixed-pair kernel is `signedHist`-lumpable — the
> pushforward `(fixedPairKernel A ...).map (signedHist color)` equals the pushforward of
> the B-side kernel (via `uniformMap_reparam`-style: `change`, `simp only [map_map]`,
> the `hgeo` function equation from `signedHist_transport`, `rw [← map_map, map_bijective_uniformDist]`).
> 0 sorries, full build green (9045 jobs), 37/37 tests.

> **Session 114 (2026-11-27, continuation):** the uniform allocation law is now stationary under
> the fixed-pair kernel. On top of the landed transport arc (`fixedPairKernel_strong_lumpable`)
> and the `fixedPairAlloc_injective` crux, the fiber-symmetry iff is landed and the B4 headline
> content falls out: (1) **`fixedPairAlloc_reverse`** — the reverse construction (given `z` with
> `fixedPairAlloc A i j k hij z = B`, produce `z'` with `fixedPairAlloc B i j k hij z' = A` — the
> borrowed cards in each exchanged pile become the picked sets of the reverse exchange, via
> `pickOfCardSet'` + `mapPick_pickOfCardSet'` + the pile-set identities `fixedPairOwner_filter_i/j`
> + `Subtype.ext` on the owner function, case-split on the x-membership of the two picked sets);
> (2) **`fixedPairAlloc_swap_iff`** — the fiber-symmetry iff (`∃ z, fixedPairAlloc A … z = B` ↔
> `∃ z', fixedPairAlloc B … z' = A`); and (3) **`fixedPairKernel_uniformStationary`** — the uniform
> allocation law is stationary under the fixed-pair kernel: detailed balance (via the fiber-symmetry
> iff + the constant uniform masses) + row-sum 1 (`Dist.sum_mass`), via
> `detailedBalance_implies_stationary` — mirroring `swapKernel_uniformStationary` for the
> allocation-independent `Pick`-level k-subset exchange (the B4 "uniform allocations are stationary"
> content for the fixed-pair chain). 0 sorries; full build green (9045 jobs), 37/37 tests.

> **Session 115 (2026-11-27, continuation):** the fixed-pair allocation kernel is now connected to
> `GenericQuotient.quotient` — the normalized histogram-level fixed-pair exchange kernel. On top of the
> landed strong-lumpability (`fixedPairKernel_strong_lumpable`) and stationarity
> (`fixedPairKernel_uniformStationary`), the M1/M2-style chain is instantiated for the fixed-pair kernel
> (this is the exact gap the 2026-11-26 evening campaign review flagged as remaining: "no general normalized
> fixed-pair allocation kernel connected to `GenericQuotient.quotient`"): (1) **`fixedPairHistKernel`** — the
> reachable-quotient kernel over the signed-histogram observation (`GenericQuotient.quotient (signedHist color)
> (fun A => fixedPairKernel A i j k hij hki hkj)`), the histogram-level fixed-pair `k`-subset exchange as a
> genuine non-scalar kernel; (2) **`fixedPairHist_comp_square`** — the commuting square (raw fixed-pair kernel
> pushed through the histogram observation equals the quotient kernel applied after the observation —
> `GenericQuotient.quotient_intertwines` + the strong-lumpability hypothesis); (3) **`fixedPairHistKernel_stationary`** —
> the quotient stationary law (`histStationary` pushforward stationary under `fixedPairHistKernel`, via the
> landed `fixedPairKernel_uniformStationary` for the raw law + `GenericQuotient.quotient_stationary`); and
> (4) **`fixedPairHist_run_observation`** — the all-step projection (`(run K t μ).map histObserve =
> run Q t (μ.map histObserve)`). This is the B4 "general normalized fixed-pair allocation kernel" headline
> — the reachable-quotient machinery now applies to the fixed-pair allocation-independent choice type end-to-end.
> 0 sorries; full build green (9045 jobs), 37/37 tests.

> **Session 116 (2026-11-27, continuation):** the t-step run-stationary law for the fixed-pair chain —
> (1) **`fixedPairKernel_run_stationary`** — the uniform-allocation law is stationary under any number of
> fixed-pair kernel applications (`run`): the one-step law (`fixedPairKernel_uniformStationary`) iterates
> through `Markov.stationary_run`; (2) **`fixedPairHistKernel_run_stationary`** — the M1/M2-style
> all-step projection for the quotient kernel: the `histStationary` pushforward law is stationary under any
> number of `fixedPairHistKernel` applications — `fixedPairHist_run_observation` + the raw t-step invariance.
> This closes the M1/M2 story for the fixed-pair chain: one-step stationarity (`fixedPairHistKernel_stationary`,
> session 115) + the all-step projection (`fixedPairHist_run_observation`, session 115) now yield
> t-step stationarity of the quotient kernel under the uniform-allocation pushforward. The B4 fixed-pair chain is
> complete end-to-end: kernel machinery → reverse construction + symmetry → transport (strong lumpability) →
> quotient kernel → one-step + t-step stationarity. 0 sorries; full build green (9045 jobs), 37/37 tests.

> **Session 117 (2026-11-27, continuation):** the at-point identity for the fixed-pair quotient kernel —
> **`fixedPairHistKernel_at`** — the quotient row at an observed state (`histObserve rfl` at `A`) is the
> raw kernel's pushforward through the observation (`GenericQuotient.quotient_at` + strong lumpability):
> the M1/M2 row-mass form for the fixed-pair chain. The four M1/M2-style laws are now exposed as one
> named fixed-pair API: **kernel** (`fixedPairHistKernel`) · **commuting square** (`fixedPairHist_comp_square`) ·
> **one-step + t-step stationarity** (`fixedPairHistKernel_stationary` / `fixedPairHistKernel_run_stationary`) ·
> **all-step projection** (`fixedPairHist_run_observation`) · **at-point identity** (`fixedPairHistKernel_at`).
> 0 sorries; full build green (9045 jobs), 37/37 tests.

> **Session 118 (2026-11-27, continuation):** the M2-style exports for the fixed-pair chain —
> (1) **`fixedPairKernel_symmetric`** — the pointwise `A ↔ B` state symmetry of the fixed-pair kernel
> (the ∃-condition sides are equal by the fiber-symmetry iff `fixedPairAlloc_swap_iff`; the denominator
> `choose (n i) k * choose (n j) k` is allocation-independent); (2) **`fixedPairHistKernel_reversible`** —
> the uniform-allocation pushforward `histStationary` is reversibly balanced under `fixedPairHistKernel`
> (`π(y) Q(y,z) = π(z) Q(z,y)`, the M2 detailed-balance law for the quotient), proved via the generic
> `ReversibleQuotient.reversible_quotient` with the raw hQ (`GenericQuotient.quotient_at` + strong lumpability)
> and hrev (`fixedPairKernel_symmetric` + constant uniform masses); and (3) **`fixedPairHistKernel_uniform_fiber_lift`** —
> the uniform-fiber lift (`comp U (fixedPairKernel) = comp (fixedPairHistKernel) U`, the M2 lift), via the
> generic `ReversibleQuotient.fiberLaw_comp_eq_quotient_fiberLaw` with the raw hQ and `fixedPairKernel_symmetric`.
> This is the full M1+M2 story for the fixed-pair allocation-independent k-subset exchange — bit-for-bit the
> same exports as the two-pile swap chain (`histStationary_reversible`/`histStationary_uniform_fiber_lift`),
> generalized to arbitrary (p, c) and the fixed-pair Pick-level choice type. 0 sorries; full build green
> (9045 jobs), 37/37 tests.

> **B1/B2 landing (session 117, 2026-11-27):** the two counting applications of the partition theorem are now landed as canonical modules, wired into the aggregator and `dev/verify_next_phase.sh`. **B1** — `Shufflemath/FiniteDeck/AllocationProjection.lean` — general allocation counts + uniform deck projection: `obsAlloc` (owner of the old position `d.symm x` under a position partition `P`), `obsAlloc_image_eq`/`obsAlloc_pileCard` (per-pile image = pile-card set), `obsAlloc_eq_iff` (owner/image iff), the fiber bijection `obsAlloc_fiber_equiv` (identification of the deck fiber with `MultiFiber`), `card_fiber_obsAlloc` (constant fiber `∏ i, (n i)!`), `allocation_card_mul` (`card (Allocation N p n) · ∏ i, (n i)! = N!` — the general multiplication identity) + `allocation_card_mul_of_sum` (the summed-capacity form), and `uniformDeck_pushforward_eq_uniformAlloc` (the uniform deck pushforward is the uniform law over allocations, via `ReversibleQuotient.uniformPushforward_mass`). **B2** — `Shufflemath/FiniteDeck/HistogramCounts.lean` — the general histogram fiber count (no Fintype on the `Int`-valued histogram space; `fintypeHistFiber` is a plain decidable subtype via `Finset.univ.filter`): the color partition `R_j` + count, `relabelMap` (color-preserving decks ↦ reachable histogram, via `signedHist_transport`-style equality), the fiber-to-cell-image-decks bijection `fiberEquivToCellImage` (the `fiberToDecksEquiv` + `relabelFiberEquiv` trans chain), the fiber `Fintype` instance `fintypeFiber`, and the fiber-card theorem `fiber_card_relabelMap` — the fiber over `B` is exactly the permutations taking every `cellSet color A0 z` onto `cellSet color B z`, whose count is `∏ z, (H_z)!` via `multiPile_card` on the cell partition reindexed through `Fintype.equivFin` (`cellReindex_partition`) + `Equiv.prod_comp` for the `Fin p × Fin c ≃ Fin (card)` reindexing (the prior rw-based reindex failed on the `Finset.prod_image` pattern; `Equiv.prod_comp` is the clean route). Summing the fiber identity (`card_as_fiber_sum` + `Finset.sum_congr`/`Finset.sum_const_nat` + `card_colorPreservingDecks`) gives **`histogram_fiber_card`**: `card F_H · ∏ z, H_z! = ∏ j, r_j!`. Then **`histogram_stationary_mass`** — the stationary histogram margin `π(H) = (∏ i, n_i!) · (∏ j, r_j!) / (N! · ∏ z, H_z!)` (via `hcardFH`/`hcardAlloc` division forms, `push_cast`–free; the cast handlers use `exact_mod_cast` + `div_eq_iff` + `field_simp`). Fixed a latent bug in `dev/verify_next_phase.sh` at the same time: `Shufflemath.FiniteDeck.FixedPairExchange` and `FixedPairQuotient` were missing `\` line continuations, so they were executed as standalone commands (fatal under `set -euo pipefail`); both now chain correctly and the two new modules are appended. Build green (3213 jobs), 37/37 tests, 0 sorry/admit.

> **Session 125 (2026-11-28) — the general-c pi-stationarity inner collapse is LANDED** (`Shufflemath/FiniteDeck/MultivariateVandermonde.lean`). The `stationary_inner_C` theorem — the summand-collapse identity underlying `sum_X pi(X) K(X -> Y) = pi(Y) * sw(Y) / D` — now has its proof structure factored cleanly: (1) the shift-uniqueness helper `shift_badcase_contra` — any shift-consistent valid target `X'` with some component `X' j < a j` is impossible (the erased-sum total-excess argument: the erased sum `∑ (a j - X' j)` would exceed `0` while all terms are nonneg, the contradiction chain ends with `omega`); (2) the `hone` argument — for shift-consistent `X'`, the per-j identity `X' j = Y j + a j - b j` is proved with the bad case discharged via `shift_badcase_contra` (the ~150-line inline bad-case block is replaced by 6 lines); (3) the H-valid branch collapses via `Finset.sum_eq_single` + `ite_eq_left` (uniqueness via `hone`); (4) the H-invalid branch: sum = 0 and `sw(Y) = 0` (the bound-violating `j₀` forces `choose (r j₀ - Y j₀).val (a j₀).val = 0` by `choose_rewrite_zero_cat_all`); (5) the `¬(b ≤ Y)` branch: sum = 0 and `sw(Y) = 0` (the `j₀` factor `choose (Y j₀).val (b j₀).val` vanishes at `choose (Y j₀).val (b j₀).val = 0` since `b j₀ > Y j₀`, and no valid `X'` exists via `shift_badcase_contra`). The full build is green (3092 jobs), zero sorries in `Shufflemath/FiniteDeck/`, the file is already wired into the `Shufflemath.lean` aggregator. This is the inner collapse of the general-c πK = π identity; the outer assembly — Fubini + the Vandermonde-style reindexing that turns the collapsed inner sum into `pi(Y) * sw(Y) / D`, then `pi(Y) = sw(Y) / D` via the landed `validHistPiC_mass` normalizer — is the remaining open leg for the π-stationarity headline (follow-ups 4b/4c).

> **Session 126 (2026-11-28) — the general-c pi-stationarity assembly assembly is LANDED — and the general-`c` capstone now closes the trio** (`Shufflemath/FiniteDeck/MultivariateVandermonde.lean`, already in the aggregator). `histogramTransitionC_stationary` — the general-`c` histogram-level exchange kernel is `π`-stationary: for every valid target `Y`, `∑ X ∈ validHistSetC c m r, validHistPiC c m r X * histogramTransitionC c m r k X Y = validHistPiC c m r Y`. Outer assembly from the landed inner collapse (`stationary_inner_C`): Fubini over the `(X, a, b)` triple (the `X`-sum swaps with the per-category removed/added pair carrier), the per-`(a,b)` one-term collapse (`stationary_inner_C`), the `pi(Y)*sw(Y)/D` re-factorization over the `b`-sum, and the two Vandermonde-type factorizations (`fin_lumpedNum_sum_k` on the `b`-sum — `choose m k` — and on the `a`-sum — `choose ((Σ r) - m) k`), which cancel with the universal denominator `D = choose m k * choose ((Σ r) - m) k`. On top of the trio, the headline capstone `histogramTransitionC_stochastic_stationary` — the general-`c` analogue of the two-pile `histogramExchange_stochastic_stationary` — assembles the three landed pillars (row-sum 1 `histogramTransitionC_rowSum`, π-stationarity `histogramTransitionC_stationary`, total mass `validHistPiC_mass`) as one `And`-intro. Full build green (9051 jobs), 37/37 tests OK, 0 sorry/admit. This lands the documented follow-up 4b/4c tail: together with the landed `histogramTransitionC_rowSum` (row-sum 1, session 124) and the `validHistPiC_mass` total-mass identity (session 119), the general-`c` histogram-level exchange kernel is now a **stochastic π-preserving kernel** over the valid histogram carrier — the general-`c` analogue of the two-pile `histogramExchange_stochastic_stationary` capstone.

> **Next on the G5 thread (session 123, 2026-11-27):** the `G5capstone` multi-pile exchange kernel-equality (the B4
> histogram lumping + stationary law + final kernel-equality headline). Precise diagnosis + steps:
> `docs/planning/proof-strategies/2026-12-31-g5-multipile-state-and-walls.md`. **Landed session 123:** the detailed-balance core —
> `choose_rewrite_zero_cat_all` (the per-category factorial rewrite, self-contained private fact, identical in form to the two-pile
> `choose_rewrite_zero_cat` in `HistogramFiber.lean`) and `choose_rewrite_product` (its `Fin c → ℕ` product lift: the joint two-pile
> per-category numerator factorizes through the exchanged histogram `Y_j = X_j - a_j + b_j` as
> `∏_j choose (r_j) (Y_j) * choose (Y_j) (b_j) * choose (r_j - Y_j) (a_j)`), in `Shufflemath/FiniteDeck/Histograms.lean` — the algebraic step the
> general-`c` `πK = π` detailed balance needs. The remaining G5 items are the general-`c` stationary law (πK = π over the lumped kernel) and the
> kernel-equality headline — both genuinely-open and documented as such.

> **Status (session 84, 2026-12-30 build, canonical module):** **Gate 6 is complete** — the three-round
> *physical* headline `g6_threeRound_headline` (`TV(finiteRound³ start, uniform) < 1/1000`)
> is proved in `Shufflemath/FiniteDeck/Gate6ThreeRound.lean` (sub-lemmas A + B + the
> ideal-kernel bridge + the n-step telescope + `gate6_headline_lt_thousandth`; the
> `Eq.subst`/`hL ▸ t` trick avoids the `exchangeThenLocalReset` elaboration recursion).
> **Next real item (session 111, 2026-11-27 — LANDED):** the batch-5b within-pile headline `rhoRoundIdeal 99 50 … =
> localLift segMembership` (`GSRSegHeadline`) — landed. The support equivalence
> `∃ p, roundEmbedMap 99 50 hm p = d ↔ CommanderMembershipKernels.membership d = segMembership`
> is proved (`roundImage_iff_segMembership`, in `GSRSegHeadline.lean`): forward via `embed_m_imageLeft` + the `finiteDeck_leftCards_99_50_eq_commander` bridge (never put the `(fiberOrbit_equiv …).val` deck in a goal), reverse via `fiberOrbit_surjective` + the `act_d`/`Equiv.trans` decomposition (the `Equiv.ext` + `congrArg` idiom, avoiding `(fiberOrbit_equiv …).val` in the goal state). The headline `rhoRoundIdeal_eq_localLift_segMembership` (any `a` with `0 < a`) is then a mass computation on top of the landed pieces: `rhoRoundIdeal` unfolds to `distProduct` pushforward, `distProduct_uniform_is_uniformProd` + `map_injective_uniform_mass` (the whnf-safe injective-map workhorse) give the mass at `d` as `(card (Perm 50 × Perm (99-50)))⁻¹ = (50! · 49!)⁻¹` inside the fiber and `0` outside, `localLift_mass` + `fiberSet_segMembership_card` give the matching RHS, and `Dist.ext` closes it (the `if`-normalization via the support equivalence's `.mpr`/`.mp`, `if_pos`/`if_neg` per repo idiom). Full build green — 9044 jobs — 37/37 tests pass, 0 sorry/admit.

> **Status (session 89, 2026-11-26, canonical module):** **Gate 6 orientation-corrected stable-sort round (M5c/M5d) LANDED** —
> `Shufflemath/FiniteDeck/Gate6Corrected.lean` (in the verified build) corrects the finite law that the
> Gate-6 certificate used: `gsrPermutationLaw` maps each label vector to `rank` (old position -> new
> position), so the stable-sort pullback is `rank.symm`. New primitives: `embed_m_symm` /
> `roundEmbedMap_symm` (the deck-level inverse is the product of the per-pile inverses); the corrected
> laws `rhoRoundFiniteCorrected` / `rhoRoundIdealCorrected`; the **ideal-law invariance**
> `rhoRoundIdealCorrected_eq_rhoRoundIdeal` (the ideal side is untouched — the embedded uniform product
> law is invariant under the inversion, via `distProduct_uniform_is_uniformProd` +
> `GSR.map_bijective_uniformDist` under `permInverseEquiv`); the concrete `correctedFiniteLaw99` /
> `correctedIdealLaw99` + `correctedIdealLaw99_eq_rho99Ideal`; `correctedFiniteLaw99_tv_eq_rho99Finite`
> (TV is unchanged under the common bijection); `correctedFiniteRound` / `correctedIdealRound`;
> `corrected_kernelDiscrepancy_le_delta1` (sub-lemma A for the corrected round); `corrected_threeRound_headline`
> (TV < 1/1000 from the reference segregated deck, same assemble as `g6Deterministic_headline`); and
> `corrected_threeRound_headline_anyDeck` (**M5d**, the any-deterministic-deck transport through
> equivariance + `corrected_run_map_relabel` + `uniformDeck_relabel_invariant` +
> `tv_bijective_invariance`). 0 `sorry`/`admit`; added to the aggregator and `dev/verify_next_phase.sh`;
> full build green (9000 jobs), 37/37 tests pass.
>
> **Status (session 87, 2026-11-26, canonical module):** **Gate 6 arbitrary-start extension LANDED** —
> `Shufflemath/FiniteDeck/Gate6Deterministic.lean` (in the verified build) upgrades the three-round
> headline from the *reference* fiber-uniform start to an **arbitrary deterministic deck**:
> `g6Deterministic_headline` (from the reference segregated deck `segDeck`) and `g6Deterministic_headline_anyDeck`
> (from any deterministic start, via deck-relabeling equivariance), both proving TV < 1/1000.
> The documented four-step bridge is carried out end-to-end: same-fiber exchange-law identity
> (`rawExchangeMembership_eq_fiberUniform`) → equal-weight mixture argument
> (`apply_fiberUniformStart_rawExchangeMembership`) → one-step bridge + the unchanged telescope
> (`apply_segDeck_idealKernel_eq`) → relabeling transport (`pak_relabel_equivariant`,
> `finite_kernel_relabel_equivariant`, `run_map_relabel`). The four bridge steps are the recorded
> doc's exact architecture.

> **Status (session 93, 2026-11-26, canonical module):** **G7 — the joint two-position uniform law LANDED** in the new canonical module `Shufflemath/FiniteDeck/TwoPositionLaw.lean` (added to the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`; full build green — 9026 jobs — 37/37 tests pass). The single-card conditional-uniform fact (`topCard_uniform_law`, `1 / N`) now has its two-position sibling: `pairPerm` (the two-card transfer permutation sending `(c, c')` to `(c₀, c₁)`) + `pairPerm_c` + `pairPerm_c'` (its card-image equivariance), `twoPositions_fiber_card` (pair fibers all equal — the `d ↦ d.trans (pairPerm …)` bijection), `diag_fiber_empty` (the diagonal fiber is empty), `twoPositions_uniform_law` (the joint law: under the uniform deck law, the ordered pair at two distinct positions is uniform over the ordered distinct pairs — every `(c, c')` with `c ≠ c'` carries mass `1 / (N * (N - 1))` — via `sum_fiber_card` over the pair space = `N!`, the `Finset.sum_product'` product-sum, the `N - 1`-card erase count per position, `uniformMap_mass_card` + `field_simp`), and `topTwoCards_uniform_law` (the top-two-positions specialization at `⟨0, hN⟩`/`⟨1, hN2⟩` — the drawn-pair analog of `drawnCard_uniform_law`) plus `topTwoCards_diag_mass_zero` (the diagonal pair carries zero mass), and — in the batch deal — `deal_first_two_remaining_uniform_law`: the joint law of the first two cards remaining in the draw pile after the deal (deck positions `⟨k, hk⟩`/`⟨k + 1, hk2⟩`), every distinct ordered pair carrying mass `1 / (N * (N - 1))` — the two-position strengthening of `deal_first_remaining_uniform_law`. 0 sorry/admit; builds clean with no new warnings. Next G7 item: hand secrecy / variable player counts / known vs unknown identities — deliberately left for a future session.

> **Status (session 94, 2026-11-26, canonical module):** **G7 — the uniform-transport / transfer-kernel core LANDED** in the new canonical module `Shufflemath/FiniteDeck/UniformTransport.lean` (added to the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`; full build green — 3193 jobs — 37/37 tests pass, 0 sorry/admit). The G7 changing-capacities arc needs a uniform-law transport theorem across *different* allocation carriers, plus an arithmetic identity that makes it possible without any ratio of factorials — this module lands both, and the transfer relation that witnesses them. (1) `uniform_transport_of_colsum` — a rectangular stochastic kernel with constant column sums transports the uniform law to the uniform law (no symmetry or equal-sized state spaces assumed); (2) `biregular_count` — the same relation counted once in each direction: constant outgoing and incoming degrees relate the old and new allocation space sizes, no factorials; (3) `pileCard`/`pileCard_card`/`pileCard_disjoint` — per-pile named-card counts and disjointness; (4) `transferCap`/`transferOwner` — the target capacities and owner function after transferring `t` cards from pile `i` into pile `j`, with `transferOwner_filter_pile_i`/`_j`/`_other` and `transfer_capacity` (conservation of every pile's count); (5) `TransferChoices`/`TransferChoices.card`/`.nonempty`/`.subtype_iff` — the `t`-subsets of pile `i`, `choose (n i) t` counted, nonempty when `t ≤ n i`; (6) `transferAllocation`/`transferAllocation_injective` — the transfer as a typed map with injectivity (fixed source; different `U`s give different targets); (7) `transferKernel`/`transferKernel_mass` — the kernel (move `t` cards chosen uniformly from pile `i` into pile `j`); at most one `U` produces a target `B`, so the row mass at `B` is `1 / card (TransferChoices A i t)` when reachable and `0` otherwise; (8) **the reverse construction** — `revOwner`/`revOwner_filter_pile_i`/`_j`/`_other`, `revAllocation`/`pileCard_revAllocation_*`, `transferAllocation_revAllocation` (forward-from-reverse: the transfer of the returned set from the reverse construction recovers `B`), `pileCard_transferAllocation_i`/`_j`, `revAllocation_ext` (the reverse-from-forward equality), `returnSet`/`returnSet_subset`/`returnSet_eq`, `reverseEquiv` (an `Equiv` between the reachable return sets), and `sources_card` (the number of source allocations reaching `B` equals the number of `t`-subsets of `B`'s pile `j`); (9) `transferCap_sum` — total capacity is preserved (pile `i` loses `t`, pile `j` gains `t`); (10) `uniformTransferAlloc` — the uniform law over the post-transfer carrier (nonempty when `t ≤ n i`, via `transferCap_sum`); (11) `transferKernel_incoming_degree` (incoming degree of `B` = `choose (n j + t) t`, via `sources_card` + the target pile-`j` count `n j + t`), `transferKernel_outgoing_degree` (outgoing degree of `A` = `choose (n i) t`, via injectivity), `transferKernel_biregular` — `card (Allocation N p n) * choose (n i) t = card (Allocation N p (transferCap n i j t)) * choose (n j + t) t`, the biregular identity; and (12) `uniform_transport_transferKernel` — **the headline**: the transfer kernel transports the uniform law on the source carrier to the uniform law on the post-transfer carrier (`FiniteKernel.apply (uniformAlloc hsum) (transferKernel i j t hij ht) = uniformTransferAlloc i j t hij hsum ht`), proved by `uniform_transport_of_colsum` with the column-sums identity supplied by the biregular count. Next G7 item: the changing-capacities run — compose the transfer kernel with the deal/discard/recycle actions (`ChangingPiles`/`DealDraw`/`DealBatch`) for a capacity-changing uniform-law transformer — deliberately left for a future session.

> **Status (session 95, 2026-11-26, same module):** **G7 — the changing-capacities run (2-step kernel composition) LANDED** in `Shufflemath/FiniteDeck/UniformTransport.lean` (full build green — 37/37 tests pass, 0 sorry/admit). On top of the session-94 uniform-transport core, `uniform_transport_transferKernel_comp` proves the composition of two transfer kernels along different pile pairs (first `t₁` cards from `i₁` into `j₁`, then `t₂` cards from `i₂` into `j₂` in the middle carrier) transports the uniform law from the source carrier to the final carrier: `FiniteKernel.apply (uniformAlloc hsum) ((transferKernel i₁ j₁ t₁ hij1 ht1).comp (transferKernel i₂ j₂ t₂ hij2 ht2)) = uniformTransferAlloc i₂ j₂ t₂ hij2 hsum_mid ht2`, where `hsum_mid : (∑ k, transferCap n i₁ j₁ t₁ k) = N` (preservation) and the second transfer's legality `t₂ ≤ (transferCap n i₁ j₁ t₁) i₂` is carried explicitly. Proof: `← FiniteKernel.apply_comp` (monad associativity) + the session-94 headline at each step; the middle-carrier uniform law is defeq to `uniformAlloc hsum_mid` (both unfold to `GSR.uniformDist` on the shared middle carrier). The general k-step heterogeneous run stays open (`run` is homogeneous); the 2-step composition pins the pattern. Next G7 item: iterate to the full run, or compose with the deal/discard/recycle action objects (`ChangingPiles`/`DealDraw`/`DealBatch`) — left for a future session.

> **Status (session 98, 2026-11-26, canonical module):** **G7 — the arbitrary-length changing-capacity run is LANDED** in `Shufflemath/IndexedRun.lean` and `Shufflemath/FiniteDeck/IndexedTransfer.lean` (aggregator + verify script; full build green — 3195 jobs — 37/37 tests pass, 0 sorry/admit). The parked `LegalChain` representation is replaced by a time-indexed run: `indexedRun`/`indexedRun_reference` (generic, no capacities/Fintype) and the concrete instance `transferSchedule` (recursive capacities — successors are definitionally `transferCap`), `transferSchedule_sum` (feasibility by induction), `transferStep` (typed one-step kernel), and `indexedTransfer_reference` (uniform law transport along any legal schedule), with the `uniformAlloc_eq_uniformTransferAlloc` bridge in UniformTransport.lean. Next G7 item: the conditional hand law (known set → next-hand complement law) and the arbitrary-length run composed with the deal/draw/discard actions.

> **Status (session 99, 2026-11-26, canonical module):** **G7 — the joint hand + next-block law is LANDED** in the new canonical module `Shufflemath/FiniteDeck/JointHand.lean` (added to the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`; full build green — 3201 jobs — 37/37 tests pass, 0 sorry/admit). This is the roadmap's conditional-hand-law item (known set → next-hand complement law): the hand (positions `0, …, h-1`) and the next block (positions `h, …, h+t-1`) are treated **jointly** — the pair of card sets is uniform over the valid joint pairs — and dividing by the hand marginal gives the conditional law. Contents: (1) `blockPositions`/`deckBlockSet` + `blockPositions_card`/`deckBlockSet_card`/`deckBlockSet_trans`; (2) `handPositions_blockPositions_disjoint`/`handSet_blockSet_disjoint`; (3) `jointBlocks`/`jointBlocks_mem`/`jointBlocks_isPartition` (the three-block partition — hand / next block / remainder) + `jointComplement_card` (the remainder holds exactly `N - h - t` cards); (4) `jointBlockEquivs`/`jointTransitive` (per-block equivalences glued by `glueBlocks`) + `jointHand_image_trans`/`jointBlock_image_trans`; (5) `jointObs`/`jointFiber` + `jointFiber_trans_fwd`/`jointFiber_trans_bwd`/`jointFiber_image_eq`/`jointFiber_card` (the fibers for any two valid pairs are equal); (6) `subset_compl_iff_disjoint` + `validPairs_card` (the number of valid joint pairs is `Nat.choose N h * Nat.choose (N - h) t`); (7) **the headline** `jointHand_uniform_law` — under the uniform deck law, every valid joint pair carries mass `1 / (Nat.choose N h * Nat.choose (N - h) t)`; and (8) `jointHand_conditional_mass` — the joint mass divided by the hand marginal mass is `1 / Nat.choose (N - h) t`. Pure `Nat` arithmetic with a single `exact_mod_cast` at the mass step — no ratio of factorials. The `h = 0` and `h + t = N` cases are degenerate but sound. Next G7 item: the run composed with the deal/draw/discard actions, or known-vs-unknown identity extensions.

> **Status (session 97, 2026-11-26, canonical module):** **G7 — the hand secrecy law LANDED** in the new canonical module `Shufflemath/FiniteDeck/HandSecrecy.lean` (added to the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`; full build green — 9027 jobs — 37/37 tests pass, 0 sorry/admit). The roadmap's next T7 step — hand secrecy — is proved: the **card set of the hand is uniform over the `k`-subsets of the card universe**. `handPositions` (the first `k` deck positions as a finset of positions, `k ≤ N`), `handSet` (the card set of the hand — those cards, *order discarded* — exactly the secrecy statement), `handPositions_card`/`handSet_card` (the hand set is a `k`-element subset), `handSet_trans` (the transcomposition acts on the hand set by `image τ` — the `img_comp` idiom), `handSet_fiber_card` (the fibers of the hand-set observation for any two `k`-subsets are equal — the `d ↦ d.trans τ` bijection with the `fibTransitive` transcomposition), and the headline `handSet_uniform_law`: under the uniform deck law, every `k`-subset carries mass `1 / Nat.choose N k` — the hand-set analog of the joint two-position law (sum over all finsets = `N!` by `sum_fiber_card`; empty fibers for non-`k`-subsets; the `k`-subsets number `Nat.choose N k` via `powersetCard` cardinalities; `choose N k * K = N!`; the mass formula via `uniformMap_mass_card`). Pure `Nat` arithmetic (fiber counts, `powersetCard` cardinalities) with a single `exact_mod_cast` at the mass step — no ratio of factorials. The `k = 0` and `k = N` cases are degenerate but sound. Next G7 item: variable player counts / known-vs-unknown identities — deliberately left for a future session.

> **Status (session 96, 2026-11-26, same module):** **G7 — the three-step changing-capacities run is LANDED** in `Shufflemath/FiniteDeck/UniformTransport.lean` (full build green — 37/37 tests pass, 0 sorry/admit). `uniform_transport_transferKernel_comp3` — the composition of three transfer kernels along arbitrary pile pairs transports the uniform law from the source carrier to the final carrier (`comp (comp K₁ K₂) K₃` from `Allocation N p n` to `Allocation N p (transferCap (transferCap (transferCap n i₁ j₁ t₁) i₂ j₂ t₂) i₃ j₃ t₃)`), with the middle sums preserved by `transferCap_sum` at both steps and three-step legality carried explicitly. Proof: `← FiniteKernel.apply_comp` (monad associativity) + the session-95 2-step composition at the first two steps + the session-94 headline at the third. Dot-notation `.comp` fails for nested compositions (the repo's convention is explicit `FiniteKernel.comp`); the outer composition is written in the explicit form. Heterogeneous chain iteration beyond the 3-step level stays open.  Recorded in UniformTransport.lean as a parked TODO (explicit-parameter inductive rejects the recursive occurrence; index-style family does not elaborate against section-variable implicit arguments — the same dependent-subtype-wall class as the G5capstone).







> **Status (session 92, 2026-11-26, canonical module):** **G7 — the batch deal (variable counts) LANDED** in the new canonical module `Shufflemath/FiniteDeck/DealBatch.lean` (added to the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`; full build green — 9025 jobs — 37/37 tests pass). The roadmap's next T7 step after the single-card actions (`draw` in `ChangingPiles.lean`, `discard` in `DealDraw.lean`): generalize to variable counts — the **batch deal** moves the first `k` cards of the draw pile into the hand in one typed action (the `k` cards on top of the draw pile, most-recently-dealt card on top; the draw pile is the rest; the discard pile is unchanged). Three facts are proved, mirroring the single-card structure: (1) **Conservation of named cards** — `deal_cover`: the union finset is unchanged; (2) **Exact mapping of capacities** — `deal_drawPile_length` (draw pile shrinks by `k`), `deal_hand_length` (hand grows by `k`), `deal_discard_length` (discard unchanged), `deal_total_length` (total unchanged), and `deal_new_hand_head` (the top card of the new hand is the `k`-th card of the old draw pile — the card that was dealt last); (3) **The conditional-uniform law** — `deal_first_remaining_uniform_law`: the card at deck position `⟨k, hk⟩` — the first card remaining in the draw pile after the deal — is uniform over the card universe (`1 / N`) under the uniform deck law — the sound conditional-uniform hypothesis the batch deal relies on: the deck must be **uniform**, not a nonuniformly ordered list. 0 sorry/admit; builds clean with no warnings. Next G7 item: hand secrecy / variable player counts / known vs unknown identities — deliberately left for a future session.

> **Status (session 91, 2026-11-26, canonical module):** **G7 — the discard action LANDED** in the new canonical module `Shufflemath/FiniteDeck/DealDraw.lean` (added to the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`; full build green, 37/37 tests pass). The second typed action on the three-pile capacity state — the other half of the roadmap's "move it to a player's hand **or discard**" — moves the **top card of the hand** into the **discard pile** (on top of it; the "head = most recent" convention, mirroring the draw action's hand convention). Three distinct facts are proved, mirroring the draw action's structure: (1) **Conservation of named cards** — `discard_cover`: the union finset is unchanged; (2) **Exact mapping of capacities** — `discard_drawPile_length` (draw pile unchanged), `discard_hand_length` (hand shrinks by one), `discard_discard_length` (discard grows by one), `discard_total_length` (total unchanged), and `discardedCard_eq_discard_head` (the discarded card is the head of the new discard pile); (3) **The conditional-uniform law** — `discardedCard_uniform_law`: the card the discard action moves off the hand is the deck's card at the position the hand top corresponds to — under the uniform deck law it is uniform over the card universe (`1 / N`), the sound conditional-uniform hypothesis for the toy. 0 sorry/admit; builds clean with no new warnings. Next G7 item: the deal/recycle extension (variable counts, hand secrecy) — deliberately left for a future session.

> **Status (session 90, 2026-11-26, canonical module):** **G7 — the transfer-one-card toy LANDED** in the new canonical module `Shufflemath/FiniteDeck/ChangingPiles.lean` (added to the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`; full build green, 37/37 tests pass). This is the first G7 module — the acceptance row for G7 (`docs/planning/roadmaps/2026-11-15-arbitrary-finite-deck-generalization.md`) is a 3+-pile toy draw/deal/discard configuration that typechecks and states precisely which uniformity assumption is needed. The toy is an **ordered three-pile capacity state** (drawn pile / hand / discard, head = top card) for the `N`-card deck, with `draw` (the transfer-one-card action) moving the top card out of the draw pile into the hand (draw pile shrinks by one, hand grows by one, discard unchanged). Three distinct facts are proved, as the roadmap requires: (1) **Conservation of named cards** — `draw_cover`: the union finset is unchanged, every card still appears exactly once; (2) **Exact mapping of capacities** — `draw_drawPile_length` / `draw_hand_length` / `draw_total_length` (draw pile shrinks by one, hand grows by one, total unchanged) and `drawnCard_eq_hand_head` (the drawn card is the head of the new hand); (3) **The conditional-uniform law** — `fiber_top_positions_card_eq` (the fibers of the position-`p` observation are all the same cardinality, via the card-swap `swap c c'` involution), `topCard_uniform_law` (the pushforward of the uniform deck law through the position-`p` observation is the uniform law on the card universe, `(1 : Rat) / N` — via `FiberDisintegration.sum_fiber_card` + `uniformMap_mass_card` + the equal-fiber-cardinality argument), and `drawnCard_uniform_law` (the position-`⟨0, hN⟩` specialization — the sound conditional-uniform fact the draw relies on). The explicit uniformity hypothesis is stated: the deck must be **uniform** — a draw from a nonuniformly ordered deck is *not* a uniform sample. The next G7 item is the `DealDraw.lean` extension (deal/discard/recycle with 3+ piles); it is deliberately left for a future session.

**F1–F5 and G1–G4 are complete** (no sorries in the A3/F5/G4 modules). The
G4 arbitrary-finite-deck generalization (the 2026-11-15 pivot) is done:
`Shufflemath/FiniteDeck/*` (G1 `TwoPile`, G2 `Fiber`, G3 `SubsetExchange`,
G4 `BLRefinement`) closes with the kernel-equality capstone
`g4MacroIntertwining`, discharging the Commander A3 physical-exchange reduction
(`hMembershipExchange_kernel`, `CommanderA3KernelLaw`) at the 99-card parameters.
F5 certificates (`f5FullDeck_certificate` / `f5Nondegenerate_certificate`,
`CommanderCostedCertificate.lean`) are assembled, with the optimization
quantifiers stated separately in the `## F5-B` section (feasibility proved;
bounded-surrogate + actual-TV optimality stated, not claimed).
**F4.2 is fully resolved** (the permutation law `GSRPermutationLaw.lean` —
`gsrPermutationLaw` / `idealShuffle_canonical_eq_perm*` as a `Dist (Equiv.Perm (Fin n))` —
plus session 93's `GSRF42KeyOrder.stableBuckets_eq_orderByNewPosition`): the GSR is a
genuine rearrangement of the deck, not merely set-equal. *Note (2026-11-20):* the
direct *multiset-level* formulation of that fact (`stableBuckets_nodup`: the bucketed
deck is `Nodup`) was explored and found a **redundant parallel formulation** of the
already-proven `orderByNewPosition`/`Equiv.Perm` result — not pursued further (this
Mathlib's `BEq`/`==`-based `List.filter`/`count` API blocks the direct count route;
the `orderByNewPosition` route avoids it). *Packaging (2026-11-20, commit `891a5a7`):* the ~1,070-line `section firstMode` block (the first centered eigenfunction `blFirstModeFunc`, `blConditionalMean`, the hypergeometric means, `gProd`/`gSplit`) was split out of `BernoulliLaplaceGeneral.lean` into a new `Shufflemath/BernoulliLaplaceFirstMode.lean` — a build-granularity win (editing `blConditionalMean` no longer forces a recompile of the 12-module BL-General surface); the declarations keep their `BernoulliLaplaceGeneral.*` names (the section is naming-transparent) and all 37 Python tests pass. **The remaining deep work is now **Gate 6** (see "Next after F5" below); the prior
(i) — F5 `perDeckBridge` → `uniformFiber_intertwines` — is **done** (`perDeckBridge`
committed in `Shufflemath/FiniteDeck/CommanderPerDeckKernel.lean`; `uniformFiber_intertwines`
+ the G4 capstone `g4MacroIntertwining` in `Shufflemath/FiniteDeck/BLRefinement.lean`);
the last F5 piece, Section 3 of
`planning/proof-strategies/2026-11-20-deep-structural-hints-for-qwen.md` — **and (ii)
the F4.2-deferred non-degenerate full-deck budget certificate**, now realized at any
exchange count `n` by `Shufflemath/TelescopeF5.f5FullDeck_nondegenerate_nstep`
(length-free crude-telescope F4.2 crack; see the F5 section), with only the optional
Dobrushin-contraction sharpening left as a refinement. **Next after F5 (2026-12-17):** (a) is **done** — `perDeckBridge` is committed in `Shufflemath/FiniteDeck/CommanderPerDeckKernel.lean` and the pointwise `uniformFiber_intertwines` + the G4 capstone `g4MacroIntertwining` are proved in `Shufflemath/FiniteDeck/BLRefinement.lean`; and (b) **Gate 6** — *the next item*, started 2026-12-17 (continued): the exact target bound `q3 + δ3 < 1/1000` is now pinned in the new module `Shufflemath/FiniteDeck/Gate6FiniteGSR.lean` (`norm_num`), and the remaining construction is to — specialize the now-proved F4.2 n-step abstract telescope (`Shufflemath/TelescopeF5.telescopeTV_le_idealPlusN` / `compList_telescope_nstep_le_n`) to a concrete 99-card finite-GSR protocol (the `Deck` with the 50/49 split in `Shufflemath/CommanderDeckGSR.lean`, the `idealShuffle`/`gsrProductKernel` machinery in `Shufflemath/GSR.lean`, the schedule machinery in `Shufflemath/PhysicalRefinement.lean`) — via the deck-valued `finiteRound` kernel (25-choice + fixed swap + 23 per-pile inverse-GSR riffles) and the per-round physical-vs-ideal TV ≤ `δ1 = 2401/8388608` collision bound — to obtain the explicit symbolic/rational TV-against-uniform terminal bound the qwen engineering review asks for (one concrete protocol, explicit initial/target; a short calc chain per the deep-structural hints — *no* Dobrushin/full-deck maxima needed). The F5 bounded-optimization (Gate 8) stays deliberately deferred (competitor lower bounds). The exact
resume point is in [`agent_handoff.md`](agent_handoff.md); the campaign roadmap
is
[`planning/roadmaps/2026-11-15-arbitrary-finite-deck-generalization.md`](planning/roadmaps/2026-11-15-arbitrary-finite-deck-generalization.md).
For new Lean work, run `lake exe cache get` followed by the affected module's
`lake build`; run `./dev/verify_next_phase.sh` when finishing a tranche. This
is a regression workflow, not an extra gate on the existing results.

> **C1 cost-optimization certificate (2026-11-27, session 119):** the scalar content of the 22+21
> binary-riffle terminal schedule is LANDED in the new canonical module `Shufflemath/FiniteDeck/CostCertificate.lean`
> (added to the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`; full build green — 37/37 tests,
> 0 sorry/admit). Contents: `leftCollisionBudget`/`rightCollisionBudget` (`C(50,2)/2^r` and `C(49,2)/2^s`),
> `collisionBudget` (the `rowTV_22_21` row-bound shape `1225/2^r + 1176/2^s`), `terminalBudget` (`q3` +
> `collisionBudget`), `q3_nonneg`/`collisionBudget_nonneg`/`terminalBudget_nonneg` (nonnegativity),
> the `1/1000`-margin facts `leftCollisionBudget_20_gt` (`1/1000 < 1225/2^20`), `rightCollisionBudget_20_gt`
> (`1/1000 < 1176/2^20`) and `riffles21_gt` (`1/1000 < 2401/2^21`), `terminalBudget_22_21_feasible`
> (`q3 + 1225/2^22 + 1176/2^21 < 1/1000` — the scalar half of `terminal_22_21_anyDeck`), and
> **`terminalBudget_feasible_ge_43`** — the exact scalar optimality under the sufficient bound: any `(r, s)`
> with `terminalBudget r s < 1/1000` has `43 ≤ r + s` (the two-sided `r ≥ 21`/`s ≥ 21` squeeze — each
> one-pile budget at `20` alone exceeds `1/1000` — then the `r = s = 21` exclusion via `2401/2^21 > 1/1000`).
> The **cost export** `terminalBinaryProtocol` (three exchange steps + `r + s` riffle steps) +
> `terminalBinaryProtocol_cost` (`3 * c_exchange + (r + s) * c_riffle`, `3 * c_exchange + 43 * c_riffle`
> at 22+21) + `terminalBinaryProtocol_nonneg` is the explicit costed-schedule pin. This is certificate-optimality
> over the sufficient bound, not a physical minimum claim; the operational unequal-binary schedule *equality*
> (left-only 22-riffle ∘ right-only 21-riffle = the product pullback law) and the full Pareto-frontier
> optimizer remain open follow-ups.

> **M8a-core adjacent-deck contraction bound (2026-11-27, session 120):** the unrestricted uniform position-swap kernel and its adjacent-deck TV contraction land in the new canonical module `Shufflemath/FiniteDeck/MixingBound.lean` (added to the `Shufflemath.lean` aggregator and `dev/verify_next_phase.sh`; full build green — 37/37 tests, 0 sorry/admit). The kernel: `positionSwapKernel`/`positionSwapKernel_eq` — from a deck `d`, pick an ordered pair `(a, b) ∈ Fin N × Fin N` uniformly and apply the position transposition `{a, b}` (`N^2` pairs, `a = b` pairs no-op) — with uniform-deck stationarity (`positionSwapKernel_stationary`, via `stationary_permutationActionKernel` — the singleton fiber identity `mass_map_trans_single_gen` + the weight-reindexing bijection `reindexWeights_gen` — the same structure as the observation-level stationarity chain). The headline new content — **the first-step contraction bound** `positionSwapKernel_tv_first_step`: two adjacent decks `d` and `e = (transposition u v).trans d` (differing by one position transposition, `u ≠ v`) are at TV at most `1 - 4 / N^2` after one step of the uniform position-swap kernel. The two-sided coupling is `z ↦ (act z d, act (φ z) e)` where `φ` swaps `(u,v)` with `(u,u)` and `(v,u)` with `(v,v)`, fixing every other ordered pair — `phiSwap` (the involution, `phiSwap_1/2/3/4` boundary values, `phiSwap_fixed_outside`, `phiSwap_involutive`), `phiEquiv` (`Equiv.ofBijective` via the involution), `uniformDist_map_bijection_comp` (`(uniformDist Y).map (f ∘ φ) = (uniformDist Y).map f` for a bijection `φ` — `Convexity.StdSimplex.map_map` + `GSR.map_bijective_uniformDist`), `fourthSet` (the four pairs `{(u,v), (u,u), (v,u), (v,v)}`, `fourthSet_card = 4`), `transposition_neq_refl`/`transposition_mul_deck_ne` (the boundary deck is not the initial deck — `u ≠ v`, via the injectivity of the deck and `transposition_apply` + `cardTransposition`), `act_map_eq_act_phiSwap` (the mismatch characterization — `(τ z).trans d = (τ (φ z)).trans (τ.trans d)` iff `z ∈ fourthSet`, the four boundary cases + `deck_precomp_bijective` on the complement), and the bound itself — `Dist.tv_maps_le_mismatch` + the mismatch-set card `N*N - 4` + `field_simp` close (`hFinal` — the `↑(N * N - 4)/↑(N * N) ≤ 1 - 4/N^2` shape). The full run-t induction (`TV ≤ (1 - 4/N^2)^t`, strong induction to `(N-1) * rho^t` for arbitrary starts, and the mixture extension to arbitrary initial laws) is the documented follow-up. **Session 121 (2026-11-27) lands the run-t induction half:** `positionSwapKernel_run_tv_le` in `Shufflemath/FiniteDeck/MixingBound.lean` — the t-step run-t contraction bound for adjacent decks with point-mass start: `TV (run K t (pointMass d)) (run K t (pointMass e)) ≤ (1 - 4 / N^2)^t`. The induction is by `t`: base `t = 0` (TV `≤ 1`) and the `Nat.succ` step — a `run` after the coupled first noise is identified as the shared uniform law over per-pair run laws (`positionSwapKernel_run_map_mixture`, the `run_compPow` + `GSR.apply_map_kernel` + `congrArg` kernel-congruence chain), `pairedMixtureTV` bounds the sum by the per-pair run-t TV, the per-pair TV is `0` on the four-pair mismatch set (`act_map_eq_act_phiSwap` mismatch characterization) and `≤ (1 - 4/N^2)^t` on the complement (the `Nat.succ`-step IH applied to the precomposed decks via `transposition_transposition_precompose`, with `fourthSet_card` + complement card `N*N - 4` + the same `field_simp` close), and `pow_succ` reassembles the `(1 - 4/N^2)^(t+1)` bound. The strong-induction arbitrary-start case (`(N-1) * rho^t`) and the mixture extension to arbitrary initial laws are landed as well:
**Session 122 (2026-11-27)** lands the F2-arbitrary half — `applyChain` / `applyChain_prod` (the chain identity `applyChain τs d = (τs.prod).trans d`), `card_swap_mul_support_lt` / `support_card_ge_two_of_nontrivial` / `perm_is_product_of_transpositions` (any permutation of `Fin N` is a product of at most `support.card - 1 ≤ N - 1` position transpositions), `transposition_eq_swap`, `tv_chain_le` (TV over a transposition chain ≤ `length * rho^t`) and the headline `positionSwapKernel_run_tv_le_arbitrary` (two arbitrary decks `d` and `e` are at TV at most `(N - 1) * rho^t` after `t` folds with a point-mass start); and the F4 mixture extension in the same module — `apply_run_pointMass_eq` (the mixture-of-runs identity `apply μ (fun e => run K t (pointMass e)) = run K t μ`), `positionSwapKernel_stationary_run` (uniform decks stationary over any run-`t` fold), the deterministic-start mixing bound `positionSwapKernel_tv_run_uniform` and the arbitrary-initial-law mixing bound `positionSwapKernel_tv_run_uniform_of_law` (any initial law is at TV at most `(N - 1) * rho^t` from the uniform law after `t` folds), plus `positionSwapKernel_tv_run_uniform_le_min` (the same bound combined with `Dist.tv_le_one`). Full build green — 37/37 tests, 0 sorry/admit.

> **Session 123 (2026-11-27) — the detailed-balance core (B4 histogram lumping):** the algebraic core of the general-`c` stationary law landed in `Shufflemath/FiniteDeck/Histograms.lean`: `choose_rewrite_zero_cat_all` (the per-category factorial rewrite, self-contained private fact identical in form to the two-pile `choose_rewrite_zero_cat`, kept local to this leaf module to avoid dragging the BL surface into it) and `choose_rewrite_product` (public — the product lift: for a valid exchange, the joint two-pile per-category numerator factorizes through the exchanged histogram `Y_j = X_j - a_j + b_j` as `∏_j choose (r_j) (Y_j) * choose (Y_j) (b_j) * choose (r_j - Y_j) (a_j)`, per-category via `Finset.prod_congr`). The statement needed the per-category function wrapped in parens as `.prod (fun j => ...)` — a bare `.prod fun j =>` lambda on the LHS of an equality fails to infer its `CommMonoid`. Full build green — 9045 jobs, 37/37 tests, 0 sorry/admit.

> **Status (2026-12-30, canonical module — closure of the cons case of `pileCompKernels_apply_pointMass`):** the `append_singleton ys x ih` case of the support-family induction invariant in `Shufflemath/FiniteDeck/IdealResetBridge.lean` is now fully proved — no `sorry`/`admit` anywhere in the file. The proof chain: `hnodup.of_append_left` + `List.disjoint_singleton` on `List.nodup_append'.1 hnodup` give `ys.Nodup` and `x ∉ ys`; `List.mem_toFinset` lifts `x ∉ ys` to `x ∉ ys.toFinset`; `simp only [List.map_append, List.map_singleton]` exposes the snoc shape; `pileCompKernels_snoc_append N p n _ _` (explicit args — bare `rw [pileCompKernels_snoc_append]` leaves `.p`/`.n` unsolved goals because the 5 explicit arguments cannot be inferred) factors the composed kernel; `← FiniteKernel.apply_comp` moves the point-mass through the composition; the IH (`ih n hsum hnodup_ys d`, with an explicit type annotation rather than bare `have hIH :=`) substituted via `rw [hIH]` gives the LHS as the `.map` of a `.uniformDist` with support `ys.toFinset`; `apply_pileIdealKernel_on_support_map` (explicit args `N p n hsum d ys.toFinset x hyx_mem_fs`) rewrites that `.map`-of-kernel to `.map` of `.uniformDist (insert x ys.toFinset)`; a local `htop` (`ext z; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]; tauto` — the IFF `z ∈ ys ∨ z = x ↔ z = x ∨ z ∈ ys`) rewrites the RHS support family; and the goal closes by `rw [htop]` (the `.map`/`.uniformDist` sides are definitionally identical). Full build green — 9091 jobs — 0 sorry/admit in this file.

## Work queue in dependency order

### F1. Prove the exact Commander fiber count -- COMPLETE

**Proved goal:** discharge
`CommanderFullDeckDisintegration.HasCommanderFiberCounts`, already defined
in `Shufflemath/CommanderFullDeckDisintegration.lean`:

```lean
forall x : BernoulliLaplace.CommanderState,
  Dist.mass BernoulliLaplace.commanderStationary x =
    ((FiberDisintegration.fiberSet CommanderPermutation.project x).card : Rat) /
      (Fintype.card CommanderPermutation.Deck : Rat)
```

This **cannot be proved solely** by `CommanderPermutation.project_surjective`: an
inhabited fiber need not have the right *cardinality*. Build a structural
counting proof, without evaluating a type containing `99!` permutations.

> **Progress (F1 complete, 2026-11):** All of F1a-F1d are proved and
> committed (`12e66df`). F1a (`decksWithLeft_card = 50! * 49!`) lives in
> `Shufflemath/CommanderFiberCount.lean`. F1b (`fiberMembershipSets_card =
> choose 50 k * choose 49 (50 - k)`), F1c, and F1d live in
> `Shufflemath/CommanderFiberMembership.lean` and
> `Shufflemath/CommanderFullDeckDisintegration.lean`:
> - **F1c:** `fiberSet_card` proves the fiber at state `x` has exactly
>   `choose 50 (x.val + 1) * choose 49 (50 - (x.val + 1)) * 50! * 49!` decks.
>   Proof shape: the macro fiber `fiberFin k` is reindexed by the section map
>   `d -> (leftCards d, d)` (injective on the fiber), which is exactly the
>   fiber-sigma `(fiberMembershipSets k).sigma leftCardsFin`; `Finset.card_sigma`
>   (Fubini) then reduces the count to the F1b sum times the F1a per-membership
>   count. The dependent-Sigma finset is stated over the Sigma type directly
>   (`Prod` and `Sigma` are distinct in Lean 4.34); the pair equality in the
>   image lemma is closed with `Sigma.ext` plus `HEq.refl`.
> - **F1d:** `commander_fiber_counts : HasCommanderFiberCounts` is unconditional.
>   The hypergeometric stationary mass equals the normalized fiber count because
>   `99! = choose 99 50 * 50! * 49!` (exact rational arithmetic, `native_decide`).
>   The two-/three-exchange uniformity corollaries and
>   `commander_uniform_disintegration_unconditional` follow.
> Verified with `./dev/verify_next_phase.sh` (35 Python tests).

Split into small compilable subresults, preferably in a new dedicated
`Shufflemath/CommanderFiberCount.lean` importing only what is needed:

1. **F1a: fixed membership:** for any valid 50-card subset of `Fin 99`,
   count complete ordered decks with exactly that left-membership set as
   `50! * 49!`. A bijection with independent left/right orderings is the
   preferred proof; avoid brute-force `native_decide` on `Deck`.
2. **F1b: count memberships:** for `x.val + 1` originally-left cards in the
   left pile, count allowed membership sets as
   `Nat.choose 50 (x.val + 1) * Nat.choose 49 (49 - x.val)`.
3. **F1c: combine and normalize:** prove
   `|fiber x| = choose(50,x+1)*choose(49,49-x)*50!*49!`, divide by `99!`,
   and rewrite into the existing exact hypergeometric `commanderStationary`.
4. **F1d: consume the theorem:** export a theorem of type
   `HasCommanderFiberCounts` with no extra premises, then use it in
   `commander_uniform_disintegration` and the existing conditional oracle
   2-/3-step results to give unconditional **ideal-oracle** results.

**Acceptance:** compile the dedicated counting module and
`CommanderFullDeckDisintegration`; check that the exported theorem has no
unproven counting assumptions. Existing `tests/test_commander_fiber_witness.py`
provides exact numeric regression evidence, not a substitute for Lean.
No need to change the already verified BL certificates.

### F2. Define the concrete membership and perfect-local kernels -- COMPLETE

**Dependency:** The compiled `CommanderPermutation` and fiber/disintegration
foundations. F2 can develop independently of F1's arithmetic, but needs F1
for uniform targets.

1. Define `Membership` as the subtype of 50-element subsets of card identities
   in `Fin 99` (or an equivalent bijective type).
2. Define `membership : Deck -> Membership`, and prove that its marked-card
   count agrees with `CommanderPermutation.project`.
3. Define `localLift : FiniteKernel Membership Deck` as uniform orderings of
   the *given membership set*, and prove
   `localLift.comp (FiniteKernel.deterministic membership) = identity`.
4. Define `membershipLift : FiniteKernel CommanderState Membership` as the
   uniform law among memberships with a specified marked count. Prove
   `membershipLift.comp localLift = FiberDisintegration.fiberLaw project
   project_surjective` (or first prove a generic version and specialize).

**Acceptance:** compile new modules and a small-deck exact reference test.
Neither `localLift` nor a physical local shuffle may change pile membership.
Do not confuse `localLift` with the canonical oracle's count-fiber reset.

> **Progress (F2, 2026-11): COMPLETE.** In `Shufflemath/CommanderMembershipKernels`:
> items 1–2 (`Membership`, `membership`, `membershipCount`, and the
> count-agreement `membershipFiber_iff`), item 3 (`localLift` +
> `localLift_preserves_membership`), and item 4 (`membershipLift` +
> `apply_mass_eq_sum` + the F2c-iv-b capstone
> `membershipLift_localLift_eq_fiberLaw`) are all proved. The F2 disintegration
> layer is done.
>
**New preferred intervention (Nov 11):** Model `localLift` as the already
proved generic `FiberDisintegration.fiberLaw membership membership_surjective`.
Its mass law and recovery theorem eliminate the blocked `Finsupp.mapDomain`
pushforward proof. Use the existing `leftCardsFin`/`decksWithLeft` cardinality
bridge from `CommanderFiberMembership.fiberFin_card`; details and proof order
are in [`f2_fiberlaw_unblock.md`](f2_fiberlaw_unblock.md). This is a proposed
route, not a theorem already in the tree.

> **COMPLETE (F2c-iv-b, the capstone, Nov 12):** the two-layer equality
> `membershipLift.comp localLift = FiberDisintegration.fiberLaw project
> project_surjective` is **proved** (commit `19d417c`), in the full
> *kernel* form — not just the point-mass form. With this, **all of F2 is
> complete**.
>
> *How the wall actually broke (revising the Nov 12 difficulty note):* the
> recursion was **not** a fundamental normalisation wall. It was the **default
> `simp` set** (and `field_simp`, which uses it) unfolding `membership` / `leftCards`
> (which depend on `d : Equiv.Perm (Fin 99)`). Once the proof is written with
> `simp only` over an *explicit* lemma list (never the default set),
> `if_pos`/`if_neg`-style `ite` reductions (`ite_eq_left`/`ite_eq_right`), and
> `by_cases` on the `Membership`/`Nat` equalities, none of the `Rat`/`Finset`
> arithmetic recurses. The kernel-level lift is then just
> `StdSimplex.weights_inj` + `Finsupp.ext` (both confirmed non-recursing over
> `Finsupp Deck`), applied to the point-mass equality.
>
> The earlier "point-mass is the deliverable / kernel form is blocked" framing
> in this file and in [`f2c_ivb_sum_collapse.md`](f2c_ivb_sum_collapse.md) is
> **superseded**: the kernel-equality form is proved. That difficulty note is
> kept as a record of the diagnosis but no longer reflects the open work.

### F3. Prove the 25-position physical-exchange membership law

> **Route change (2026-11-15 pivot):** the route to item 3 (A3) is now the
> **G1–G4 generic finite-deck theory** (see `docs/agent_handoff.md`,
> 2026-11-15 pivot + 44th-session note), from which the 99-card A3 kernel
> equality is a specialization at `(99,50,50,25)`. The 99-only A3 counting
> (`commanderExchange25_countMass`) is documented below but parked pending the
> generic route; it is not the next action. The 25th-session machinery
> (`map_equiv_mass`, `distUniform_ofInvariantTransitive`,
> `membershipFiber_card`, `membershipLift_count`, `commanderCountFiber_card`)
> remains committed and usable.

> **Progress (F3, 2026-11-12):** In `Shufflemath/CommanderPhysicalExchange`:
> **(item 1, done)** the post-exchange left-pile membership `newLeftCards d L R`
> and the macro-count transition `newLeftOriginalCount_eq`.
> **(item 2, done, commits `b25d5f4`)** the deck-level `rawExchange : FiniteKernel
> Deck Deck` kernel, built as the composition of the membership-level exchange law
> `rawExchangeMembership` (pushforward of a uniform 25+25 `(L,R)` choice to its
> post-exchange membership `newLeftCards d L R`) and the uniform membership-fiber
> lift `localLift`; with the push-through lemma
> `rawExchange_membership_pushforward` (`comp rawExchange (deterministic membership)
> = rawExchangeMembership`).
> **(item 3a, done, commit `958d5f5`)** the structural reduction
> `hMembershipExchange_lhs_reduces`: the `hMembershipExchange` premise's left-hand
> side equals `comp (fiberLaw project) rawExchangeMembership` (via `comp_assoc` +
> the F2 capstone + the push-through). So the core law is
> `comp (fiberLaw project) rawExchangeMembership = comp commanderExchange25 membershipLift`.
>
> **(item 3 core, OPEN — the hard counting identity):** prove
> `comp (FiberDisintegration.fiberLaw project project_surjective) rawExchangeMembership
> = comp commanderExchange25 membershipLift`. Both sides are
> `FiniteKernel CommanderState Membership`. Mass-at-`m` (from input `x`) reduces to the
> exact counting identity
> `|{ (d,(L,R)) : project d = x, newLeftCards d L R = m }| / (|fiber project x| * choose 50 25 * choose 49 25)
>  = transitionWeight 99 50 25 (count x) (count m) / |{m' : count m' = count m}|`.
> This has two parts: (i) the new-count distribution of the physical exchange equals
> the Bernoulli--Laplace `transitionWeight` hypergeometric sum, and (ii) *given* the new
> count, the new membership is *uniform* over that count's fiber (a symmetry/group-action
> statement). Part (ii) is the harder half. This is on the critical path for item 4 and
> F4.5.
> **4th-session reduction (2026-11-12):** the underlying counting identity
> `overlap_count (n m r k) x y = transitionNumerator (n m r k) y x` now reduces to a
> single new **fiber-counting lemma (CL)** —
> `fiberSum p x y = choose(r, y) * choose(N - r, m - y) * overlap_count (N m r k) x y`
> — plus the already-proved `fiberSum_swap` and `fiberSum_eq` (the stationary `choose`
> factors cancel by pure algebra). **CL is verified on all three small decks**
> (`ExchangeOverlap.fiberCounting_{6321,7442,8431}`); the single remaining piece is the
> general (symbolic) proof of CL (reindex the 7-way `fiberSum` sum to the `(S, T)`
> double count). See `docs/qwen_unblock_nov12.md` §3.
> **6th-session progress (2026-11-14, `d55b69d`):** the **S1-side** of the CL is
> proven symbolically: `s1Fiber_choose` gives `|s1Fiber x t T1| =
> choose |T1| t * choose (|stars|-|T1|) (x-t)` for any `ExchangeAdmissible`, via
> `s1Fiber_biUnion` + `fiberA_card` (dependent `Finset.card_bij`) + `s1Fiber_card`
> (`card_biUnion` + sum-of-constant). This is the marked-side half of the 4-bin
> count for a *fixed* `T`; the remaining assembly is the mirrored plain/target
> (S2) side and the `choose(r,y)*choose(N-r,m-y)` target-choice factor, then
> `fiberSum_swap`/`fiberSum_eq` to close the full `fiberSum` identity.
> **7th-session progress (2026-11-14, `6ae278f`/`08a864b`/`19892fa`):** (a) the
> parameter-free **`Shufflemath.FinsetFiberCount`** module was extracted from
> `ExchangeOverlap.lean` (`sFiber`/`sFiberA`/`sFiber_biUnion`/`sFiberA_card`/
> `sFiber_card`/`sFiber_choose`, only `[DecidableEq α]` needed), so the marked
> and plain sides both instantiate one general lemma.  (b) Since `fiberSum_eq`
> and `fiberSum_swap` are already proven, the general CL was **sharply reduced
> to a single pure-`Nat`/`choose` identity** `transitionNumerator (N m r k) y x
> = overlap_count (N m r k) x y` (only `native_decide` small-deck versions exist
> today).  The `ExchangeOverlap.lean` section comment records the concrete
> reindexing `t = y - a` under which the four transition factors match the four
> overlap factors (two by `Nat.choose` symmetry), and characterizes the one
> remaining difficulty as the **boundary** (`if`-guards / `Nat`-saturated
> `y - a` vs `chooseSigned = 0` out of range) — a pure reindexing with no
> `Finset` API.
> **8th-session progress (2026-11-14, `0811eb6`):** the target was corrected
> to a **sum** identity (the pointwise `g(a) = h(y-a)` is *false* for `a > y`,
> where Nat-saturating `t := y-a` to `0` makes `h(0)` potentially nonzero
> while `g(a)=0`). The precise statement is
> `transitionNumerator (N m r k) y x = overlap_count (N m r k) x y` as a
> finite-sum equality; the `ExchangeOverlap.lean` comment records the exact
> factor structures of both sums and the exact common support
> `[max (0, y-k), min y (m-k)]` under `t := y-a`. This is a
> **generalized Vandermonde / hypergeometric convolution** between the two
> 4-factor decompositions (no Mathlib Vandermonde lemma exists; it must be
> proven from scratch — a combinatorial double-counting or an iterated
> Vandermonde manipulation). The S1-side counting (`FinsetFiberCount`) is
> complete; the remaining step is this one hypergeometric sum identity.
> **11th-session progress (2026-11-15, `2f93a91`/`135968c`/`b95f389`):** all
> **four** summand factor matches are now proven — `F1match`/`F2match` (9th),
> `F3match` (10th), and **`F4match`** (this session, via the new
> `intSub_eqCast`/`intSubSubAdd_eqCast` `Int`-no-saturation bridges) — plus the
> **summand assembly `tterm_eq_oterm`** (`tterm (N m r k) x y a = oterm (N m r k)
> x y (y-a)` in the admissible regime, by `rw [F1match, F2match, F3match,
> F4match]` + one `omega` base identity + `ring`) and the **definitional
> decomposition `transitionNumerator_eq_sum_tterm`** (the transition is the sum
> of `tterm` over `a ∈ [0,k]`, by `rfl`).  Combined with
> `overlap_eq_sum_oterm` (overlap = sum of `oterm` over `t ∈ [0,m-k]`), the
> general CL is reduced to the **final step: the `t = y-a` `Finset` sum
> reindexing** between the `a`-sum and the `t`-sum, aligning the supports on
> `[max (0, y-k), min y (m-k)]` where `oterm = 0` outside.  No `Finset`-API
> 2-bin products are involved.  Then (item 4) the 2-exchange TV follows from the
> CL + `fiberSum_eq`.
> **12th-session — COMPLETE (2026-11-15, `tterm_eq_oterm_all` / `oterm_sum_clip_eq`
> / `generalCL` commits):** the general CL is **proven symbolically**.
> `tterm_eq_oterm_all` gives the pointwise all-`a` equality `tterm (N m r k) x y a
> = oterm (N m r k) x y (y-a)` (three cases: both guards hold → `tterm_eq_oterm`;
> the F4 guard fails / the F2 guard fails → the corresponding `oterm` factor has a
> negative index and the product is `0`, via `chooseSigned_zero_neg` + the
> single-cast `let t := y-a` representation trick).  `transition_eq_sum_oterm_ySuba`
> reindexes the `a`-sum over `[0,k]` to the `t`-sum over `[y-k,y]` (`a ↦ y-a` is a
> bijection for `k ≤ y`, via `Finset.sum_image` + `rangeImage_ySuba_eq_Icc`).
> `oterm_sum_clip_eq` then clips *both* the transition and overlap `oterm`-sums to
> the common range `[y-k, min (y, m-k)]` (oterm is `0` outside, via
> `oterm_zero_below`/`above_mk`/`above_y` — the F3 factor `choose (m-y) (m-k-t)` and
> the F1 factor `choose y t` are off-range), so they are equal.  **`generalCL`**
> assembles these into `transitionNumerator N m r k y x = overlap_count N m r k x y`
> for the admissible regime (`k ≤ y ≤ m`, `y ≤ r`, `m+r ≤ N`, `r-y ≤ N-m`).  Also
> proved: **`fiberSum_eq_overlap`** — the fiber-level CL
> `fiberSum p x y = choose r y * choose (N-r) (m-y) * overlap_count (N m r k) x y`
> (compose `fiberSum_swap` + `fiberSum_eq` + `generalCL`).
>
> **m + r > N regime — RESOLVED this session.**  The 4th-factor base subtlety
> (`N - m - r + y` (left-saturated `Nat`) = `y` vs `(N-m) - (r-y)` = `y - 1` for
> the Commander) is fixed by using the **non-saturating** base `(N-m) - (r-y) =
> (N-r) - (m-y)` (equal, both = `N-m-r+y` as an `Int`, nonnegative for
> `y ≥ blLo = max (r-(N-m)) 0`).  The chain `baseInt_eqNatCast` → `F4match_ns` →
> `tterm_eq_oterm_ns` → `tterm_eq_oterm_all_ns` → `transition_eq_sum_oterm_ySuba_ns`
> → **`generalCL_ns`** proves the counting identity **without** `m + r ≤ N`, and
> **`generalCL_cmdr_2525`** proves the 25-25 Commander transition **symbolically**
> (no `native_decide`).  Together with `generalCL` (`m + r ≤ N`: 6321, 8431) the
> counting identity `transitionNumerator N m r k y x = overlap_count N m r k x y`
> now holds for **every valid deck**, including the Commander (99 50 50 25) and
> 7442.  **The F3 item 3 counting core is COMPLETE in both regimes.**
> **(item 4 / item 3 core — part (ii) COMPLETE, commit `43f845f`):** the
> member-level uniformity (part (ii)) is now proved: `membershipFiber_transitive`
> shows any two same-count memberships are related by a deck bijection `orbitMap`
> preserving the left pile and carrying `m.1` onto `m'.1`.  The counting (part (i))
> was already done, so the remaining half of the kernel equality
> `comp (fiberLaw project) rawExchangeMembership = comp commanderExchange25
> membershipLift` is **part (ii): given the new count `m`, the new membership is
> uniform over `{μ : membershipCount μ = m}`** — a symmetry/group-action statement
> (the physical-exchange law, averaged over the uniform `project`-fiber, treats all
> same-count memberships equally).  This is the "harder half" per the original
> F3 note; it is a member-level uniformity, distinct from the count-level CL.
> **16th-session progress (groundwork):** `Shufflemath/CommanderMembershipOrbits.lean`
> proves the well-typed range `1 ≤ membershipCount m ≤ 50` for every membership
> (`membershipCount_pos` + `membershipCount_le_50`), plus the `leftOrigSet`/
> `rightOrigSet` disjoint-cover identities the orbit construction (Spec A1) needs.
> **17th–18th-session progress (orbit primitive):** the building block
> `equiCardFinsets_bij` (`{x//x∈s} ≃ {x//x∈t}` when `#s = #t`, via
> `Fintype.card_ofFinset` + `Fintype.equivFinOfCardEq`) is committed. The core
> lemma `finsetType_perm` (a `s ≃ s` sending `A ↦ A'` and `s \ A ↦ s \ A'`, for
> `#A = #A'`) is **~90% built**: the **injective half is complete** (all four
> cases: same-piece via `Subtype.ext` + `eAB/eCD.injective`; cross-piece via the
> `A' ∩ (univ \ A') = ∅` disjointness contradiction), and the **surjective half
> has three tiny mechanical walls** documented with one-line fixes
> (`docs/agent_handoff.md`, 18th-session section: final `rfl` blocked by a `have`
> abbreviation; a `rw`-at-hypothesis motive; `rename_i` grabbing a `DecidableEq`
> typeclass). Once `finsetType_perm` closes, `membershipFiber_transitive` (two
> calls on the left/right pieces, agreeing on the disjoint cover `leftOrigSet ⊎
> rightOrigSet = univ`) is bookkeeping, and Specs A2/A3 follow.
> **21st–22nd-session progress (COMPLETE):** `finsetType_perm` is **COMPLETE**
> (commit `a637cee`); the constructive witness `orbitMap : Fin 99 → Fin 99` is
> **built** (commit `55c07b5`): four `equiCardFinsets_bij` piece-equivs
> (`orbitEquivA/B/C/D`) composed piecewise over the four-part partition (marked /
> unmarked × left/right pile), on top of the equi-card lemmas
> (`partCard_eqA/B/C/D`), pile-cover lemmas (`leftCoverPieces`/`rightCoverPieces`),
> and the apply-lemmas (`orbitMap_apply_partA/B/C/D`). The three conjuncts are all
> now proved: the `⊆` image directions (`orbitMap_preservesLeft`,
> `orbitMap_mapsM1`), the `⊇` image directions (`left_subset_fimageLeft`,
> `right_subset_fimageRight`, `m1p_subset_fimageM1`), surjectivity
> (`orbitMap_surjective`), and — the hard piece — **injectivity**
> (`orbitMap_injective`, via the 4 image lemmas, the 12 pairwise-disjointness
> lemmas, and the 4 preimage lemmas `orbitMap_preimagePartX`: equal images force the
> two sources into the same piece, and the piece-equiv is injective). The image
> equalities `orbitMap_imageLeft`/`orbitMap_imageM1` and the capstone
> `membershipFiber_transitive` close it (commit `43f845f`).
> **Gate (F3-a): the combinatorial/orbit ingredients of F3 item 3 are complete**
> (the symbolic counting part (i) core in `generalCL`/`fiberSum_eq_overlap` and
> the member-uniformity part (ii) orbit/transitivity `membershipFiber_transitive`),
> and `newLeftCards_conjugate` (below) gives the equivariance they need.
> **Gate (F3-b) is still open:** the *concrete* membership-kernel equality (A3)
> `comp (fiberLaw project) rawExchangeMembership = comp commanderExchange25
> membershipLift` has not been proved; it must be assembled from these
> ingredients (part (i) count-total + part (ii) within-count uniformity) and then
> discharged in the physical-perfect corollary.  See
> `docs/planning/reviews/2026-11-15-qwen-proof-engineering-review.md` (R1) for the
> two-gate distinction.
> **47b/47c-session progress (A3 RHS, both forms):** `commanderExchange25_mass`
> (the `commanderExchange25` transition bridge), `hMembershipExchange_rhs_mass`
> (the pointwise mass of `comp commanderExchange25 membershipLift`, commit
> `c276eda`), and `commanderExchange25_countMass` (the count-level companion: the
> mass at `(x, c)` of `comp commanderExchange25 (det commanderLeftCount)` is
> `transitionWeight 99 50 25 (count x) c` for feasible `c`, commit `a7fabd3`) are
> in `Shufflemath/CommanderMembershipExchange.lean` — the *RHS* half of (A3) is
> now pointwise established in both the membership and count formulations.
> Next: the LHS counting core `rawExchangeMembership_count` (part (i)).
> **47d-session progress (Route B unblocker):** the GPT-6 route's `exchangePair_exists`
> (the Nov-12 5-conjunct `isExchangePair` wall) is now **committed** in
> `Shufflemath/FinsetCombinatorics.lean` (commit `9b693f3`), together with the two
> pure set-identities `sdiff_sdiff_inter` (`S \ (S \ T) = S ∩ T`) and
> `sdiff_sdiff_union_eq` (`(S \ (S \ T)) ∪ (T \ S) = T`, the 5th conjunct). The
> canonical pair `(S \ T, T \ S)` is a valid 25/25 exchange `S → T` when
> `|S| = |T| = 50` and `|S∩T| = 25`. Next on Route B: the membership-level mass
> identity via `BernoulliLaplaceFiber.lean`'s `detailedBalance` + the
> `BernoulliLaplaceCommanderBridge` (gives the point mass `= transitionWeight/F(y)`
> and, as a consequence, within-count uniformity — bypassing part (ii)).
> **47e-session progress (A3 ingredient — reversibility):** `commanderDetailedBalance`
> is **committed** (`BernoulliLaplaceCommanderBridge.lean`, commit `e84fe7e`): the
> Commander `commanderStationary` + `commanderExchange25` satisfy detailed balance
> (`π(i) W(i,j) = π(j) W(j,i)`), a two-line transport of the general
> `blDetailedBalance` across the two bridge theorems. This is one of the two A3
> ingredients (the macro-kernel reversibility); the other is the stationary
> count distribution (`commanderStationary_matches_blStationary` already committed).
> **47e (hypergeometric invariance):** `commanderStationary_is_stationary` +
> `commanderStationaryRun` committed (`f7976d2`, same file) — the third macro-kernel
> A3 ingredient (fixed-point under the kernel).
> **47g-session progress (25-overlap preservation):** in
> `Shufflemath/CommanderPhysicalExchange.lean` (commit `9b5a45a`):
> `leftCards_disjoint_rightImage` (the original left pile is disjoint from the
> selected-right-card part of `newLeftCards`), `newLeftCards_inter_leftCards` (the
> post-exchange left pile intersects the original exactly in the unselected 25
> left cards), and `newMembership_overlap_25` (for a valid 25/25 exchange, the
> original and post-exchange left piles share exactly 25 cards — the `|S ∩ T| = 25`
> fiber that the mass-identity steps are indexed by). Proven by a light `rw`
> (distributivity + the disjointness helper + subset); a `Finset.ext`/`mem_union`
> case analysis hit the 200000-heartbeat `whnf` timeout — avoid that shape.
> **NEXT (the genuinely hard half):** the *physical* membership-level mass identity
> — `rawExchangeMembership : FiniteKernel Deck Membership` has point mass
> `1/(choose(50,25)·choose(49,25))` on the `|S∩T|=25` fiber, then `=
> transitionWeight/F(y)` via the fiber `detailedBalance` + bridge — building toward
> the `hMembershipExchange` capstone. Start with the **count-transition LHS**
> `comp (comp (fiberLaw project) rawExchangeMembership) (det membershipCount) =
> comp commanderExchange25 (det commanderLeftCount)` (RHS =
> `commanderExchange25_countMass`): a multi-lemma development, more tractable than
> the full membership-level mass because it only tracks `membershipCount`.
> `CommanderState = Fin 50` (a *count*) is
> distinct from the physical `Membership = {S : Finset (Fin 99) // S.card=50}`.
> Full step-by-step spec: `docs/agent_handoff.md` → "NEXT ACTION — F3 item 3".
> **47h-session progress (step 2 "unique half" building blocks):** in
> `Shufflemath/CommanderPhysicalExchange.lean` (commit `45dd4b7`, additive after
> `newMembership_overlap_25`): `image_injective_eq` (injective `f` ⇒ equal images ⇒
> equal sets — the general recovery engine), `newLeftCards_leftPart` (the
> left-position part of the post-exchange pile `= newLeftCards d L R ∩ leftCards d`),
> `newLeftCards_rightPart` (the selected-right part `= newLeftCards d L R ∩
> (R.image fR)`, a light RHS), and `newLeftCards_injective_L` (a fixed deck's `L` is
> recovered from the post-exchange pile: equal piles ⇒ equal `L`); **`cbc61e8`** —
> `leftCards_disjoint_rightCards` (a deck's left-position and right-position cards are
> disjoint — the key fact the `R`-recovery was blocked on); **`a5abd2b`** —
> `leftImg_disjoint_rightFull` (the unselected-left part is disjoint from the deck's
> full right-position set); **`1c7b46e`** — **`newLeftCards_injective`** (the capstone:
> the full `(L,R)↦T` **injectivity** — equal post-exchange left piles force equal `L`
> and equal `R`), completing the unique half of the deck-level bijection (F3 item 3,
> step 2). Next: step 1 (deck-independence), then step 3 (point mass) — see
> `docs/agent_handoff.md`.
> **53rd-session progress (A3 part (i) normalization, general + concrete, `e0b6ebe` +
> `0bf218a`):**
> `Shufflemath/CommanderA3UniformPushforward.lean` proves
> **`uniformPushforward_pointMass`** — for a finite nonempty `X` and any
> `f : X → Y`, `Dist.mass ((GSR.uniformDist X).map f) y = (1/card X) · #{j : f j = y}`
> — the A3 part (i) normalization in *fully general* form, plus the pure-`Finset`
> helper **`sumConstIte`**. The route *sidesteps the 52nd-session `.map`-on-`Dist` /
> `Finsupp.mapDomain` rabbit hole entirely*: pushforward `= apply U (deterministic f)`
> (`apply_deterministic_eq_map`) → `apply_mass` opens the `Fintype` sum → each summand
> is `GSR.mass_uniformDist j` **as a term** (not `rw`/`simp` — re-unfolding
> `GSR.uniformDist`'s total-mass proof was the earlier heartbeat blocker) times the
> deterministic point mass (`Dist.mass_pointMass`), directional `ite`s reconciled by
> `if_congr`, sum collapsed by `mul_sum` + `Finset.sum_boole`. Then
> **`Shufflemath/CommanderA3ExchangePushforward.lean`** applies it to the concrete
> exchange: **`rawExchangeMembership_pointMass`** — `Dist.mass (rawExchangeMembership d)
> m = (1/#exchangeChoice) · #{j : exchangeChoice | newMembership d j.1.1 (leftCard25
> j.1.2) j.2.1 (rightCard25 j.2.2) = m}` (via `dsimp [rawExchangeMembership]; apply
> uniformPushforward_pointMass`). **Next:** the fiber-sum double-count
> `Σ_{m : count m = c} #{j : F j = m} = #{j : count (F j) = c}` — use the **fiber-product
> equiv** (NOT `biUnion`/`sum_ite`; see `.pi-glla/53_fiberSum_wip.lean`) — then the
> `exchangeChoice ≃ leftChoices ×ˢ rightChoices` equiv + `newLeftCount_eq_transitionNumerator`
> + `exchangeChoice_card_eq_transitionDenominator` bridges give
> `rawExchange_membershipCount_mass` (see `docs/agent_handoff.md`).
> **51st-session progress (A3 `hTrans` bridge, part (ii) constancy, part (i)
> normalization + count connection):** in
> `Shufflemath/CommanderMembershipExchange.lean`, four `hMembershipExchange` inputs
> are proved. **`membershipFiber_transitive_asEquiv`
> (`de1d4b0`)** is the `hTrans` bridge — it wraps the bare bijection `f : Fin 99 → Fin 99`
> from `membershipFiber_transitive` as a `Deck` (`Equiv.ofBijective`) so the orbit map is
> exactly `relabelMembership_equiv (g) g.bijective`, the `E`-form equiv
> `distUniform_ofInvariantTransitive` needs; its `.val`-field equality is a `Finset.ext`
> iff bridged to the Set image equality via a direction-controlled `rw` chain
> (`← Finset.mem_coe` / `← hSet` / `← Finset.coe_image` / `Finset.mem_coe`) — solving the
> 48th/49th-session Finset/Set-coercion wall. **`mu_x_constant_on_countFiber`
> (`0259ab2`)** is the part (ii) core — `μ_x` is constant on each membership-count fiber
> (invariance + transitivity ⇒ equal mass on the orbit = the fiber). **
> `exchangeChoice_card_eq_transitionDenominator` (`a82673b`)** is the part (i)
> normalization — `#exchangeChoice = choose 50 25 * choose 49 25 = transitionDenominator
> 99 50 25`. **`membershipCount_newMembership` (`1be4918`)** is the part (i) count
> connection — `membershipCount (newMembership d L R …) =
> (newLeftCards d L R ∩ leftOrigSet).card` (`dsimp [membershipCount, newMembership]`).
> **Next: the part (i) inner-sum** `rawExchange_membershipCount_mass` (total mass of
> the raw exchange into the `c`-fiber = `transitionNumerator (count x) c /
> transitionDenominator 99 50 25`) — all counting inputs are now in the library; only
> the Finsupp/measure bookkeeping remains (WIP skeleton `.pi-glla/52_innerSum_wip.lean`; avoid
> `.map`-on-`Dist`, compute the fiber-sum as a `Finset.sum` over `exchangeChoice`). Then
> the fiber-average collapse to `rawExchangeMembership_count`, then combine with part (ii)
> to discharge `hMembershipExchange` (see `docs/agent_handoff.md`).
> **56th-session finding (the part-(i) bridge is a hard wall):** every route that
> transports the `exchangeChoice` **Fintype** count to the 47v-kernel **×ˢ-filter
> Finset** card recurses — (i) `exact Finset.mem_product.mpr`, (ii) a direct Fintype
> fiber-card, and (iii) the explicit identity `Equiv` the 55a note proposed (both
> `mem_product.mpr` and `.mp` hit max-recursion).  Root cause is a Fintype↔Finset
> asymmetry: `exchangeChoice`'s subtypes sit over `powersetCard` (~10^14 elements), so
> any fiber-card or membership proof over it unfolds the powersetCard and recurses, while
> the 47v kernel only works because it stays at the relational Finset-card/sum level
> (`pairCountByConstSub` over generic finsets) and never proves a specific membership.  The
> A3 target LHS is a Fintype-card (its support is `exchangeChoice`), so the transport
> needs the recursive membership.  **Landed this session (wall-free):** the pointwise
> `count_exchangeChoice_eq_markedCount` (the step-iii count connection, committed in
> `CommanderMembershipExchange`).  **Next (see `docs/planning/proof-strategies/55a_a3mass_wip.lean`)**:
> either re-prove the 47v fiber-sum directly over the `exchangeChoice` Fintype (route A —
> first probe whether a `Fintype.card_biUnion` over powersetCard-filtered fibers recurses),
> or pivot to the A3 discharge via the *generic* T4 theorem `uniformFiber_intertwines`
> (`19d964d`), which may yield a hypothesis-free 2-exchange theorem without the concrete
> `hMembershipExchange` capstone.
> **50th-session progress (A3 within-count invariance, `67a4efc`):** in
> `Shufflemath/CommanderMembershipExchange.lean`, four building blocks assembling the
> *within-count* invariance the A3 capstone needs from `distUniform_ofInvariantTransitive`
> (part (ii) — the stabilizer side of the orbit-stabilizer uniformity argument): `deckRelabel`
> (the deck relabeling `d ↦ d.trans g` as an `Equiv Deck Deck`, proved injective/surjective via
> `Equiv.ext` + `g.injective`/`g.apply_symm_apply`), `h6_fiberLaw_fixed` (a uniform `project` fiber
> law is fixed by the *deterministic* deck-relabeling kernel — a two-line `apply_deterministic_eq_map`
> + `fiberLaw_invariant_underFiberEquiv` + `project_conjugate` transport), `comp_L_detM_eq_comp_detE_L`
> (kernel-composition equivariance `comp L (det M) = comp (det E) L`, both sides reducing to
> `rawExchangeMembership (d.trans g)`), and `mu_x_map_invariance` — the 7-step kernel-monad calc
> (`apply_deterministic_eq_map` unit → `apply_comp` associativity → the comp-equivariance →
> `h6_fiberLaw_fixed` → back) showing the post-exchange membership law at fiber `x` is fixed by the
> `leftOrigSet`-preserving deck relabeling `g`. This is the within-count invariance input; the LHS
> group-uniformity (part (i)) and the LHS=RHS equality (part (iii)) still stand.
> **23rd–24th-session progress (Spec A2 core + A3 scaffold):**
> `newLeftCards_conjugate` (`CommanderPhysicalExchange.lean`, commit `6ccae33`)
> proves the **pointwise** equivariance of the post-exchange left set under any
> deck relabeling `f`: `newLeftCards (d.trans f) L R = (newLeftCards d L R).image
> f` (via `leftOrigSet_image` + `Equiv.trans_apply`) — the distributional-invariance
> building block for part (ii).  (A 23rd-session Python-splice truncation lost the
> file once; restored from `958d5f5` and re-merged, `dd221fd` — see the splice-safety
> warning in `docs/agent_handoff.md`.)  The **A3 target module**
> `Shufflemath/CommanderMembershipExchange` (commit `74f5dab`) scaffolds the kernel
> equality `comp (fiberLaw project) rawExchangeMembership = comp commanderExchange25
> membershipLift` with its two-stage proof plan.
> **(item 4 / Spec C — remaining):** (A3) prove that equality.  It splits into (i)
> **counting** (the fiber-average post-exchange `membershipCount` = the
> `commanderExchange25` transition — the counting core is DONE in
> `generalCL`/`fiberSum_eq_overlap`; the fiber average over *decks* needs a
> deck-level orbit/transitivity argument) and (ii) **within-count uniformity**
> (given the count, the membership is uniform over its fiber), which follows from
> **`newLeftCards_conjugate`** (equivariance) + **`membershipFiber_transitive`
> (transitivity)**.  Then F3 item 4 (the 2-exchange TV theorem
> `two_physical_perfect_exchanges_uniform_of_counts`) instantiates with this proved
> `hMembershipExchange`.  F4.2 item 4 (Dobrushin contraction / `Equiv.Perm (Fin
> 99)` lift) and F5 remain downstream; do not re-attempt the `List.mem_bind`/
> `toMultiset` sub-wall.

**Dependency:** F2 (satisfied: `membershipLift_localLift_eq_fiberLaw`, commit `19d417c`).

1. Specify the raw operation exactly: choose 25 distinct positions from each
   pile uniformly; swap the selected positions in a fixed bijective pairing.
   Randomness is in the chosen subsets, not an unspecified human procedure.
2. Implement `rawExchange : FiniteKernel Deck Deck` and verify the
   corresponding transition on named-card membership after a fiber-uniform
   input. Use counting/symmetry rather than enumerating permutations.
3. Discharge the `hMembershipExchange` premise of
   `CommanderFullDeckDisintegration.two_physical_perfect_exchanges_uniform_of_counts`
   through `PhysicalExchangeReduction.intertwining_of_membership_exchange`.
4. Combine with F1 to state the **unconditional physical-perfect-local**
   2-exchange TV theorem. The 3-exchange variant can follow the generic
   run/intertwining theorem; do not duplicate a giant kernel calculation.

**Acceptance:** no new abstract exchange hypothesis at the final exported
Commander theorem; exact small-deck checks in
`experiments/full_deck_oracle.py` and
`experiments/commander_fiber_witness.py` continue passing.
Do **not** try to prove pointwise equality of raw physical and canonical
oracle kernels: it is false in the documented 5-card example.

### F4. Quantify finite-GSR versus physical-perfect-local error

**Dependency:** F2 and F3 for the full 99-card statement; the standalone GSR
algebra can advance in parallel.

1. Extend `GSR.idealShuffle_comp`'s product-label theorem to the numeric
   uniform `Fin (a*b)` label alphabet via an explicit encoding and proof
   of pushed-forward uniformity. The present theorem is not this result.

   *Progress (clean dedicated pass):* the single-label core is done in
   `GSR.lean`: `encodeLabel`/`decodeLabel` give the lexicographic split of a
   `Fin (a*b)` label into a `Fin b` major and `Fin a` minor (a bijection,
   `encodeLabel_decodeLabel`/`decodeLabel_encodeLabel`); `combineLabels`/
   `splitLabels` lift this per-card to label arrays and assemble the
   `labelReparam` `Equiv`; `map_bijective_uniformDist` (a bijection carries
   the uniform law to the uniform law on the target) plus
   `productLabels_pushforward_uniform` prove the `(a*b)`-alphabet GSR label
   law equals the pushforward of the independent product of a `b`- and an
   `a`-alphabet law. The mixed-radix arithmetic is in place:
   `mixedRadix_unique` (`x*a + y = j*a + i`, with `y < a`, `i < a`, forces
   `x = j ∧ y = i`, proved via `Nat.add_mod`/`Nat.mod_eq_of_lt`/`Nat.mul_mod_right`/
   `Nat.add_right_inj`/`Nat.mul_left_cancel`) and `combinedLabel_pred`
   (per-card: `major c * a + minor c = j*a + i ↔ major c = j ∧ minor c = i`).
   *Remaining:* the **kernel equality**
   `productLabelShuffle a b (uniform) (uniform) = idealShuffle n (a*b)` — a
   joint-distribution bridge (the sorting-compatibility lemma is now DONE:
   `stableBuckets_combine_eq_lex` + the per-card `Bool`/`==`/`&&` bridge
   `combineVal_filter_eq`). **DONE:** the kernel equality
   `productLabelShuffle_uniform_eq_ideal` is proved (`GSR.lean`, `17ffab6`)
   via the joint-distribution bridge (iterated uniform `apply` = uniform
   product law, `apply_uniform_uniform_eq_product`) + the `labelReparam`
   pushforward + `stableBuckets_combine_eq_lex`. The bridge and
   `map_uniform_mass` were relaxed (codomain needs only `DecidableEq`, not
   `Fintype`, via `Finite.lean`'s `apply_mass_dom`) so they apply at the
   deck level (`α = List (Fin n)`). **F4.1 is complete.**
2. Define a permutation-preserving local-GSR kernel for the ordered cards in
   each *fixed* pile. Prove it cannot change the membership state.

   *Progress:* `CommanderLocalGSR.lean` defines the within-pile relabeling
   `pileRelabelFn pl pr` (a left position `leftPosition i` goes to
   `leftPosition (pl i)`, a right position `rightPosition j` to
   `rightPosition (pr j)`; it never moves a card between piles), with
   `pileRelabelFn_left`/`pileRelabelFn_right`. The central F4.2 fact
   `permutedLeftCards_eq` proves the left-card set of the permuted deck equals
   `leftCards d` (reindexing the 50 left positions by a bijection leaves the
   image of `univ` unchanged, `univImage_reindex`), i.e. a local shuffle
   **cannot change the membership state**. The bijection is now DONE via
   `pileRelabelEquiv` (`Fin.sumFinEquiv` + `Equiv.sumCongr` + `Equiv.trans`,
   building the `Fin 99 ≃ Fin 99` by construction) and `reorderedDeck` /
   `reorderedDeck_leftCards`. *Progress (5th session, `4e1b76f`):* **`gsrProductKernel (nL nR a b)`**
   (`CommanderLocalGSR.lean`) is now in the library — it applies the F4.1
   `GSR.idealShuffle` independently to the left and right piles (a
   `FiniteKernel` on the pile-list product), and **`gsrLocal_preserves_pile`**
   proves a within-pile GSR output holds exactly the pile's original cards
   (via `stableBuckets_set`), i.e. a local GSR cannot change the membership
   state. *Remaining:* lift the pile-list kernel to the full `Deck`
   (`Equiv.Perm (Fin 99)`) — the distributional multiset/permutation fact
   (output is a genuine rearrangement, not merely set-equal) is the sub-wall
   (`List.mem_bind`/`length_filter`/`toMultiset` absent in this build).
   *Progress (19th session, `0b7460a`/`f097fec`):* new `Shufflemath/CommanderDeckGSR.lean`
   establishes the Fintype-free **structural identification** the deck-level lift
   rests on: a *membership-preserving* deck permutation (one that sends the 50 left
   positions to left cards and the 49 right positions to right cards, i.e.
   `preservesPiles σ`) is **exactly** a within-pile relabeling.  Proven:
   `pileRelabelEquiv_pairInjective` (a within-pile pair is recovered from its `Deck`
   action by reading the left/right components on the position maps),
   `pileRelabelEquiv_image` (any `preservesPiles` `σ` equals `pileRelabelEquiv` of
   its components, via `leftPermOf`/`rightPermOf` + `Equiv.ofBijective` +
   `Finite.surjective_of_injective`), and the capstone
   `preservesPiles_iff_pileRelabel : preservesPiles σ ↔ ∃ p, pileRelabelEquiv p.1 p.2 = σ`.
   Together `pileRelabelEquiv` is a bijection `Equiv.Perm (Fin 50) ×
   Equiv.Perm (Fin 49) ≃ {σ : Deck // preservesPiles σ}` — the deck-level GSR
   support, built without `List.mem_bind`/`toMultiset`.
   *Progress (F4.2 last-wall, this session):* new **`Shufflemath/GSRF42.lean`**
   resolves the *sorted-key rank* half of the last wall — turning
   `GSR.idealShuffle`'s output (ordered by the lex `(label, position)` key) into a
   **genuine finite permutation** of the deck positions.  The blocker was that this
   Mathlib has no `DecidableRel` for the lexicographic `<` on a product type, so
   the rank cannot be defined by `Finset.filter` on the lex order directly; the fix
   **flattens the lex key to one `Nat`**: `keyNat i = (ℓ i).val * n + i.val`, whose
   `<` is exactly the lex order (proved as `keyNat_lex`, the algebraic core) and is
   decidable.  Established: `keyNat_injective` (equal keys force equal indices,
   via mod-

 `n` uniqueness), `rankVal` (rank = size of the below-set) with
   `rankVal_rankEquivSymm`, and the capstone ingredients **`rankEquiv : Equiv
   (Fin n) (Fin n)`** (a real permutation, via `Equiv.ofBijective` +
   `Finite.surjective_of_injective`), `rankEquiv_symm_apply` (symm recovers the
   rank-ordered deck), `rankEquiv_eq_orderByNewPosition` (the only remaining list
   equality), `rankOrderKeyList_sortedLT` (the GSR output is a *sorted* key
   sequence), `rankOrderKeys_nodup`, and `map_inj_eq` (injective maps reflect list
   equality).  The single remaining sub-lemma for the full capstone
   `stableBuckets a ℓ (finRange n) = (finRange n).map rankEquiv.symm` is the
   `SortedLT` of the stable-bucketed deck's key image (hL): each label bucket
   `[i·n + pos | pos increasing]` is a strictly-increasing run and consecutive
   buckets are disjoint/ordered (`keyNat_lex`), so the `flatMap` is `SortedLT` by
   induction on the bucket count via `List.sortedLT_append` — but a single bucket
   is `(finRange n).filter …`, and this Mathlib exposes **no filter/subsequence-

 sortedness and no filter-`get`** lemma, so the bucket's `SortedLT` must be
   proved by a manual element-wise `get` induction (or a small added
   `IsSublist ⇒ SortedLT` lemma).  That is the exact, isolated next step; the
   module documents it in full.
   *Resolved (this session, `93fd7a2`):* the hL sub-lemma **landed** and the
   full capstone **proves** in new **`Shufflemath/GSRF42KeyOrder.lean`**.
   `bucketKeys_sortedLT` (the hL sub-lemma) is proved by the induction just
   derived: `List.SortedLT.flatMap_cons` gives that a filtered-then-mapped list
   (mapped by the *per-label strictly-increasing* key `keyNat`,
   `keyNat_strictMono`) is `SortedLT` exactly when its `flatMap`-tail is, and
   each bucket's `head.SortedLT` is `List.SortedLT.nodup` (the key image is
   `Nodup` because `keyNat` is strictly increasing inside a label).  Chaining
   the `flatMap` over the `finRange` labels gives **`stableBuckets_keySortedLT`**
   (the stable-bucket deck is `SortedLT` on the new key); combined with
   `rankOrderKeyList_sortedLT` and `List.SortedLT.eq_of_mem_iff` (both key
   images are `SortedLT` and carry the same membership — both decks contain
   every card, `keyNat` a fixed card→key map) this yields the **F4.2 sorting
   identity `stableBuckets_keys_eq_rankOrderKeyList`**: the keys emitted by
   `GSR.stableBuckets` are *exactly* `rankOrderKeyList`, i.e. the keys in the
   unique order by `(label, position)`.  This is "stableBuckets = order by new
   position" at the key level — the heart of F4.2.
   *Preserve the law (this session):* new **`Shufflemath/GSRPermutationLaw.lean`**
   names the GSR's law as `gsrPermutationLaw : Dist (Equiv.Perm (Fin n))` (the `ν_{n,a}`
   of the `2026-11-20` Section 3 "transport") and proves
   `idealShuffle_canonical_eq_permPushforward` / `idealShuffle_canonical_eq_permLaw` —
   the GSR on the canonical deck is that permutation law pushed through "apply the
   permutation to the deck" (via `Convexity.StdSimplex.map_map`). **F4.2 is now fully
   resolved** (both the "turn into a permutation" and "preserve the law" halves).
3. Establish the row-wise bound against *physical perfect-local* shuffling:
   for each deck, the TV discrepancy is no greater than the sum of the two
   local GSR-versus-uniform errors (49-card and 50-card working sets).
   *Progress (5th session, `87cc71f`/`104fd5e`):* the general reusable core is
   proven — `Finite.distProduct` (the independent product distribution, with
   the `distProduct_mass` simp-lemma) and
   `TotalVariation.distProduct_tv_subadditive` (`TV(μ⊗ν, μ'⊗ν') ≤ TV(μ,μ') +
   TV(ν,ν')` — the two-pile subadditivity). *Remaining:* connect the concrete
   `gsrProductKernel` to `distProduct` — `gsrProductKernel (L,R)` (a nested
   `map`/`join`) should equal
   `distProduct (GSR.idealShuffle nL a _ L) (GSR.idealShuffle nR b _ R)`, then
   `distProduct_tv_subadditive` gives the per-pile bound. **Wall:** the mass
   reduction normally uses `apply_mass_dom`, which requires a `Fintype`
   *domain*, but `idealShuffle : FiniteKernel (List (Fin n)) (List (Fin n))`
   and `List (Fin n)` is **not** a `Fintype`. Prove the point-mass equality
   directly from the `Finsupp` `map`/`join` weight definitions instead.
4. Use the existing `PhysicalRefinement.finite_local_uniform_bound` and
   `ProtocolCertificate` weighted telescope to compose these errors over a
   schedule. Use a named initial law and an explicit 99-card uniform target.

   *Progress (6th session, Fintype-free route — the `List (Fin n)` pile-list
   space is not a `Fintype`, so the `Finset.univ`-sup Dobrushin telescope has no
   direct Finsupp analog; a stochastic kernel is instead 1-Lipschitz on TV,
   which needs no finiteness):* `Finite.apply_mass_finsupp` (Fintype-free
   `apply_mass_dom` over the support), `TotalVariation.kernel_apply_lipschitz`
   (Fintype-free 1-Lipschitz kernel contraction), `TotalVariation.mixtureTV_le`
   (a mixture is no further from a reference than its component average),
   `CommanderLocalGSR.gsrOneStep_terminalTV_bound` (one two-pile GSR step keeps
   TV from the two-pile product reference within the start-weighted per-pile
   GSR-vs-reference errors — the 49+50 one-step terminal bound),
   `TotalVariation.run_nonexpansive` + `CommanderLocalGSR.gsrRunNonexpansive`
   (multi-step non-expansiveness for GSR schedules). *Remaining / blocked:* the
   fully *contractive* decay to the uniform target needs a Dobrushin coefficient
   (a `Fintype` supremum) — available only after the F4.2 Deck-level GSR lift to
   the Fintype space `Equiv.Perm (Fin 99)` (the `List.mem_bind`/`toMultiset`
   sub-wall); deferred.

**Acceptance:** a Lean-checked numeric or symbolic full-deck terminal TV
upper bound for one explicit physical finite-GSR protocol, with every model
assumption stated. Python's `experiments/oracle_gsr_budget.py` may propose a
candidate, but its output is not a Lean certificate.

### F5. Attach measured/parametric costs; certify a bounded optimizer

**Dependency:** F4 for a realistic finite-GSR protocol.

Re-use `Cost.lean`; specify the action alphabet, cost units (local riffle,
exchange, split/recombine), admissible schedules, and target TV threshold.
First prove the candidate's cost and **sufficient** TV upper bound; only then
address finite-class minimum-cost claims. A search over conservative upper
bounds is not proof that the candidate minimizes actual TV unless competing
candidates have suitable lower bounds or exact TV values.

*Progress (5th session, `e203310`/`ec68b71`):* the model-agnostic halves are
in. **`ProtocolCertificate.costed_terminalTV_le`** proves a costed schedule's
terminal TV ≤ its step kernels' weighted perturbation budget + the
ideal-reference TV (the "sufficient TV upper bound" half; reuses
`terminalTV_le_reference_add_budget`, so no F4 protocol instance is required).
**`Cost.protocolCost_nonneg`** (a schedule of nonnegative-cost actions has
nonnegative total cost) and the **`ActionKind`** action alphabet
(`localRiffle`/`exchange`/`splitRecombine`) supply the "cost" and "action
class" halves. *Remaining:* assemble these into the full F5 theorem over an
explicit finite-GSR protocol, and state the optimization quantifiers
separately. **DONE (79th+ session, this audit):** the full F5 certificates
are assembled in `Shufflemath/CommanderCostedCertificate.lean` —
`macroCountExchange_costedCertificate`, the recursion-free
`f5FullDeck_certificate` (over `Deck = Equiv.Perm (Fin 99)`, budget-free via
the exact F3 value), the non-degenerate `f5Nondegenerate_certificate`, and
`f5Nondegenerate_riffle` — each with model, action class, initial state,
target, terminal bound, and cost all explicit. The **optimization quantifiers
are stated separately** in the module's `## F5-B` section: claim (i) certified
feasibility is **proved** (the certificates above); claim (ii) bounded
(surrogate) optimality (min `protocolCost` among bound-passing protocols, via a
finite `argmin` — `f5OptCost` names the objective) is **stated, not proved**;
claim (iii) actual-TV optimality (needs competitor lower bounds) is **stated,
not proved, and deliberately not claimed**. *Landed (2026-11-29):* the L4
**bounded-family** fold-based certificate is now proved in
`Shufflemath/FiniteDeck/Optimizer.lean` (the `foldBest`/`pick` deterministic
selection over the `r + s ≤ T` candidate family, `foldBest_spec` — the fold
soundness, and `boundedFamily_16_16_optimal` / `bestCandidate_boundedFamily_eq_16_16`
— the bounded family's fold-selected candidate is the 16+16 split, over the
exact-TV sufficient criterion, for the 16+16 and 22+21 regimes). This is the
finite-family surrogate-optimality artifact for the L4 bounded optimizer —
**distinct from** the full-deck F5 claim (ii) above, which remains stated-not-proved.
A non-degenerate *full-deck*
budget certificate (over the 99! `Finset.univ`) is now realized at any exchange
count `n`: **`Shufflemath/TelescopeF5.f5FullDeck_nondegenerate_nstep`** (backed by
the abstract `compList_telescope_nstep_le_n` / `telescopeTV_le_idealPlusN` and the
`d := 1` `Perturbation.telescopeBound_le_length`) generalizes the existing 2-/3-step
telescope lemmas to any `n` through the length-free crude telescope, so no
`Finset.univ` is instantiated and the F4.2 wall is avoided. It bounds the physical
`n`-exchange TV toward `GSR.uniformDist` by `n` (the per-step physical-vs-ideal
discrepancy, each `≤ 1`) plus the oracle chain's TV toward uniform. The
*Dobrushin-contraction* sharpening has landed at the **macro** level (2026-11-24,
this session): `Shufflemath.BernoulliLaplaceCommanderBridge.blExchangeKernel_dobrushinCoeff_lt_one`
proves `Dobrushin.dobrushinCoeff (blExchangeKernel commanderBLParams) < 1` — every
`BLState 99 50 50` macrostate reaches the mid-window state `25` in one exchange
(`blExchangeKernel_allStatesReach25`, via the uniform surviving summands `a = 1` for
`x ≤ 26` and `a = 25` for `x ≥ 27` of the 6-arg `transitionNumerator`, isolated with the
correct 2-arg `Finset.single_le_sum`), so every row-pair shares that positive-mass
successor and `tv < 1` throughout, hence the max over `pairDistances` is `< 1`. This is
*qualitative* (the macro-chain is irreducible / sub-maximally contracting); the
quantitative `< 1/1000` objective still needs a concrete rational `d < 1` with
`d^n < 1/1000` (the 50×50 macro-`tv` sup, then `dobrushinCoeff ≤ d`, fed to
`physicalExchange_dobrushinDecay`). The `n` budget in the telescope certificate above
is non-vanishing, so no optimality is claimed (F5-B (ii)/(iii) stay deferred).

**Quantitative bound landed (`DobrushinDecay99`, this audit).** The `d < 1` /
`d^n < 1/1000` objective above is now PROVED with an explicit rational `d`.
`Shufflemath/FiniteDeck/DobrushinDecay99.lean` gives
`blExchange_dobrushinCoeff_le : dobrushinCoeff (blExchangeKernel commanderBLParams)
≤ 1 − w50 25 25`, where `w50 25 25 = 997540809461453561581 / 6330095096149974879912
≈ 0.15759`, so `d = 1 − w50 25 25 ≈ 0.8424` (matching the Python oracle
`1 − P(25→25) = 0.8424…`). This is *not* the `< 1` irreducibility argument: it rests
on two reusable lemmas — `TotalVariation.tv_overlap_identity` (Theorem A: the TV of
two probability laws is `½·Σ|μ k − ν k|`) and `Dobrushin.rowTV_le_one_sub_minMass`
(Theorem B: `rowTV K i j ≤ 1 − min (mass (K i) y, mass (K j) y)` for any state `y`),
plus the structural fact `w50_25_min_reach` (state `25` minimizes the incoming mass
to `25` over all `50` states — a `native_decide` over the exact weights). Applying
Theorem B at `y = 25` to every row pair then bounds `dobrushinCoeff` by `1 − w50 25 25`.
`one_sub_w50diag_pow41_lt_thousand` : `(1 − w50 25 25)^41 < 1/1000` is a single
`native_decide` on the exact rational (stated standalone to keep the `^41` reduction
in its own elaboration context), and the headline
`physicalExchange_decay_41_lt_thousand (x0)` composes this with the existing
`physicalExchange_dobrushinDecay` to state: **41 physical perfect-exchange steps from
any 99-card deck drive the TV to `GSR.uniformDist (Deck 99)` below `1/1000`.** The
tightest available `d` is `1 − w50 25 25`; a smaller one via the true max-rowTV pair
is possible but not needed for the `< 1/1000` objective.

*Landed (2026-11-29, L4 per-candidate soundness):* `rowTV_correctedU_exactProductTV` and `rowTV_correctedU_collision` give the generic unequal-alphabet row bound for **arbitrary** `(aL, aR)` and both criteria; `terminal_anyDeck_eval_eval_le_row_bound` is the threshold-free operational assembly (`TV ≤ δ + q3`, any deterministic start, no `1/1000` hypothesis); `RiffleSchedule.apply_comp_S3_eq_apply_run_S3` is exported. In `Optimizer.lean`: `exactCertifiedBudget` (exact-TV) and the new `collisionCertifiedBudget` (collision), `riffleSchedule_direct_execution_tv_le_exactBudget` / `_collisionBudget` / `_minBudget` / `_min_clipped` (any `(r, s)`, any deterministic start), `riffleSchedule_direct_execution_cost` (cost = `3*c_exchange + r*c_left + s*c_right`), `bestCandidate_schedule_tv_cost` (fold-selected candidate: operational cost + TV soundness for **every** start), and `boundedFamily_16_16_operational_certificate` (the 16+16 selection, operational). `L4 every candidate`, `L4 selection`, L4 weighted-optimality (`weighted_cost_ge_16_16`, `weighted_cost_strict_of_ne`, `collisionCertifiedBudget_eq_terminalBudget`, `collision_weighted_cost_ge_min`, `collision_witness_choice`), the weighted-cost fold itself (`foldBestCost` / `bestCandidateCost` / `foldBestCost_spec` / `bestCandidateCost_feas_le` / `bestCandidateCost_16_16` — generic in `(cost, feas)`, equal-cost fold is its specialization), and the compiled Pareto frontier over the bounded family (`paretoDominates` / `paretoFrontierCond` / `paretoFrontier` with `paretoFrontier_mem` / `mem_paretoFrontier` / `paretoFrontier_sublist` / `paretoFrontier_iff` — membership/non-domination certified, full evaluation at production sizes stays with the Python evaluator) are now landed; the direct baseline (`DirectBaseline.fullDeckBinaryRiffleKernel`, `directBaseline_execution_tv`, `directBaseline_99_17_certified`, `directBaseline_99_16_fails`, `directBaseline_17_cost_lt_terminal` — 17 riffles strict `< 1/1000`, t=16 fails, cost `17*c_full`, exact TV from any start) is landed; `L4 cost/frontier` (Pareto/report) remains partial.

*Landed (2026-11-29, L2d actual finite schedule):* `MultiPhaseTelescope.actualPhaseKernel` /
`actualProtocolKernel` / `actualProtocol_tv_ge_projection` — the actual finite schedule, each
phase a finite kernel followed by the deterministic cut (**no ideal destination fiber law**),
and its projection lower bound (TV from the uniform deck ≥ the final destination-allocation
projection; data processing through the last phase's observation, arbitrary start laws). The
physical composition laws are also landed: `actualPhaseKernel_map` (mapping the actual phase's
output through an observation equals mapping the kernel law through the composed `cut; observe`)
and `actualProtocol_apply_cons` (the law of the actual protocol on a nonempty phase list is the
prefix phase law composed with the remaining actual protocol) — the per-phase composition the
§3.2/§3.3 physical telescope peels off. The ideal-reset telescope
(`protocol_tv_le_telescopeBound`, `finiteProtocol_tv_ge_projection`) is unchanged. The
actual-schedule **upper bound** (§3.3 backward telescope, no fictitious ideal
resets; triangle `TV ≤ δ_final + Σ projected_i`) is **partially** landed:
`actualPhaseTV` / `actualTelescopeBound` / `actualProtocol_tv_le_telescopeBound`
give the coarse **full-order** bound (the guide's fallback) — the actual
protocol's TV from the ideal reference is at most the sum of per-phase full
TVs, each evaluated with the ideal prefix law. The **sharper projection-only**
bound (earlier phases charged the allocation-level `projectedError`, `tv_fiber_lift`
/ `phaseKernel_tv_eq_projectedError`-style identity) is not yet landed.

**Acceptance:** theorem with model, action class, initial state, target,
terminal bound, and cost all explicit; separately state any optimization
quantifiers and their proof source.

### Optional / deferred tracks

- **P1: two-exchange exact optimum.** `dev/BernoulliLaplacePairOptimality.lean`
  is opt-in (`./dev/verify_next_phase.sh --pair`). Its source expresses the
  2,401-row objective. This optional certificate is independent of F1-F5.
  Prove variable-exchange-size semantics before
  presenting it as an operational schedule theorem. Do not make it a default
  library-build dependency.
- **GSR exact finite TV tables / Bayer--Diaconis permutation formula.** Useful
  for tighter F4 bounds; not a prerequisite for proving F1-F3.
- **Human bias, clumping, correlated labels, spectral higher modes.** Defer
  until a physical-perfect result and one finite-GSR bound are certified.
- **Presentation work.** The 155-scene Manim study deck is independent of
  Lean correctness. It has had LaTeX/build issues; do not count an authored
  deck or successful preflight as a completed full render without local
  evidence. See `visualizations/README.md` for build commands.

## Verification and completion rules

- Build only touched Lean targets first. **Always** run `lake exe cache get`
  before `lake build`, and run `./dev/verify_next_phase.sh` before handing
  off a tranche. That script intentionally builds modules missing from
  `Shufflemath.lean` imports. The legacy `dev/verify.sh` runs `lake update`
  and is not the preferred incremental verification path.
- Maintain current hypotheses in theorem statements until proved. Never
  silently promote a conditional theorem to an unconditional result, or
  replace proof obligations with `sorry`, `admit`, or opaque axioms.
- Exact Python tests are useful independent checks, **not** Lean proofs.
- Follow the quiet, targeted compilation policy in `AGENTS.md`; do not add
  unrelated proof-audit checks to normal build or CI workflows.
- Do not block a mathematically verified result on cosmetic linter warnings.
  Fix related warnings when editing a proof, not as an independent campaign.
- Update this file's status and `agent_handoff.md` after each completed
  tranche, recording tested targets and the next single task.

## Reference / history (not active task lists)

- [commander_fiber_disintegration.md](commander_fiber_disintegration.md):
  the concrete 99-card fiber and membership architecture.
- [full_deck_oracle_bridge.md](full_deck_oracle_bridge.md): three kernel
  models, numerical counterexample, and exact-count formula.
- [formalization_next_phase.md](formalization_next_phase.md): October 20
  source tranche and GSR/protocol rationale.
- [autonomous_lean_build.md](autonomous_lean_build.md) and
  [lean_build_history.md](lean_build_history.md): historical October 4-12
  autonomous-session record, **not current instructions**.
- [formalization_dependency_audit.md](formalization_dependency_audit.md):
  architectural background from before the `StdSimplex` migration.
