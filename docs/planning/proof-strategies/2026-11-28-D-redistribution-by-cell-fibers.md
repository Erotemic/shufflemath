# D. Deterministic and randomized redistribution: exact finite double-coset counting

This is the main new proof for L2, elaborating the literature-informed roadmap. Attribution: classical Fisher--Yates contingency-table / double-coset enumeration (`diaconis2022doubleEnumeration`, `simper2024contingency`); constrained large-deck shuffle application (`nestoridi2019large`). The theorem below can be proved by existing partition-fiber counts; no spectral analysis and no new dependent Sigma counting of random subsets.

## D.0 The target (general first, two-pile corollary next)

Let P be a source partition of positions, indexed i in Fin p, and Q a destination partition, j in Fin q. Let n_i=|P_i| and m_j=|Q_j|, both summing to N. A deck d: position -> card is a permutation. Fix d for the duration of the statement. Define card categories by original source pile, R_i=P_i.image d. For e a deck, its destination allocation A_j=Q_j.image e and observed redistribution table

```
T_d(e)[i,j] = |R_i intersect (Q_j.image e)|.
```

Represent observations initially as reachable images of `signedHist color (obsAlloc Q hQ e)`, with color x = `pileOwner P hP (d.symm x)`. **Existing hist orientation is destination pile first, category second.** In these notes i is source, j destination: transpose notation consistently, do not interchange margins. Use Nat cell cardinalities for factorials; signed hist arithmetic only where updates require it. The reachable carrier is a subtype/range of a finite observation (e.g. `GenericQuotient.ReachObs`), no Fintype on raw Int tables. All tables actually sampled must be reachable; for explicit user-facing tables prove realizability by gluing (D.6).

Let H_P, H_Q be independent uniform within-pile resets on those fixed position partitions. For D a fixed position pullback, applying D to deck x gives `D.trans x` (x composed with D). Define source-position cells

```
C_ij = P_i intersect (Q_j.image D),   t_ij = |C_ij|.
```

This is the movement table of D, with rows original source piles and columns new destination piles. H_P ; D ; H_Q from d has uniform distribution over the entire fiber `{e | T_d(e)=t}`. For every e its mass is

```
if T_d(e)=t then (prod_ij t_ij!)/(prod_i n_i! * prod_j m_j!) else 0.
```

This formula includes p != q and changed capacities. No action changes the set of N cards. All operations are on ordered Deck N; distinct cards are assumed. No assertion that every physical permutation is cheap or respects a user's working-size constraint; that is a separate operation-feasibility/cost problem.

## D.1 Generic tools, in order

1. Export `obsAlloc_surj` from `AllocationProjection`: `card_fiber_obsAlloc` is product of factorials, positive, hence every allocation has a realizing deck (`Fintype.card_pos_iff` / `Fintype.card_ne_zero`, check pin). If this causes instance issues use `multiPile_equivFiber` and choose per-block equivalences with `Fintype.equivOfCardEq`. Do not require nonempty individual piles; `0! = 1`, `Fin 0` has identity permutation. Keep `N=0` and zero-pile index types as trivial valid or impossible cases.
2. Define `H(P) := comp (deterministic (obsAlloc P)) (fiberLaw (obsAlloc P) surj)`. A row is the uniform distribution on source allocation fiber. For operational identification, define uniform local noise by mapping the uniform family of per-block permutations (or uniform `MultiFiber N p P P`) through `.val` and use action. Translation `g -> g.trans d` bijects pile-preserving position permutations to fiber `obsAlloc P = obsAlloc P d`; inverse `e -> e.trans d.symm`. Prove pointwise using `obsAlloc_eq_iff`; use `uniformFiberMapEqFiberLaw` and `GSR.map_bijective_uniformDist`. This gives an honest reset kernel for any P. For two piles, identify it with the existing `uniformOrbitLaw`/`idealLocalReset` and `embed_m` law, do not re-prove if already equal.
3. `TVLiftSeeds.lean`: any stochastic lifting kernel L and deterministic observation f with `comp L (deterministic f)=identity` preserve TV exactly. The finite proof is two applications of `Dist.kernel_contraction`. Specialize to uniform fiber law. Marginal of U is `marginalLaw`, use its existing disintegration and recovery rather than calculating two huge sums.
4. Generic `mapUniformFiberMass`: if U uniform on type X and f:X->Y, point mass `(card {x // f x=y}:Rat)/(card X:Rat)`. Use `Dist.map_mass_eq_univ_fiber`, `GSR.mass_uniformDist`, `FiberDisintegration.sum_if_constant`, `Fintype.card_subtype`. Seed candidate supplied. This is usable for pre-cut allocations and GSR labels. Prove it abstractly, not on `Deck 99`.
5. Generalize/reindex `multiPile_card` on `Fin p × Fin q` once. Reuse `HistogramCounts.cellReindex_partition` and the `Fintype.equivFin` pattern in `fiber_card_relabelMap` if generalization would be invasive. Alternatively use `MultiFiber` with index `Fin (p*q)` and reindex the factorial product; prove index equivalence first, not repeated in probability proof.

## D.2 The pre-reset count (the essential shortcut)

Fix a target destination allocation A, with card sets A_j=pileCard A j. Source card sets R_i are fixed. Define E_ij=R_i intersect A_j. Both C and E are genuine partitions of the same Fin N by index (i,j). Why: for each position x there is a unique P owner i and a unique Q owner j of D.symm x; for each card y there is a unique R owner i and A owner j. `cell_image_iff` turns all cell image equalities into a pointwise owner pair equation.

Define source fiber X = `{x : Deck N // obsAlloc P hP x = obsAlloc P hP d}`. H_P d is uniform on X. For x:X, let f(x)=`obsAlloc Q hQ (D.trans x.val)`. We want card of `{x : X // f x=A}`.

Prove the following equivalence of predicates on a plain deck x:

```
(obsAlloc P x = obsAlloc P d AND obsAlloc Q (D.trans x) = A)
 <-> forall (i,j), C_ij.image x = E_ij.
```

Detailed pointwise proof, avoiding `Finset.image_inter` lemma name hunting:
- Left side implies `sourceColor (x z) = pileOwner P z` since x maps P_i to R_i (use `obsAlloc_eq_iff`, or owner equation via x.symm and substitution). The destination owner of `x z` equals `pileOwner Q (D.symm z)` because `(D.trans x).symm (x z)=D.symm z`. The pair of these equalities is exactly `cell_image_iff` for source index `(pileOwner P z,pileOwner Q (D.symm z))` and target `(sourceColor y,A.owner y)`.
- Right side by `cell_image_iff` gives both pointwise equalities; substitute `z=x.symm y` (and in destination equation note inverse composition). Get the two `Allocation` equalities by `Subtype.ext`, `funext y`. No arithmetic on N or case explosion over piles.
- Package an equivalence between the nested subtype `{x:X // f x=A}` and the existing `MultiFiber` on C,E by retaining the underlying permutation and changing proof fields. `left_inv`/`right_inv` are `Subtype.ext` or rfl/proof irrelevance. No new inverse deck construction.
- If `T(A) != t`, some cell sizes mismatch, and a bijective permutation cannot map a finite cell to one of another cardinality: `Finset.card_image_of_injective`. Then the subtype is empty; use `Fintype.card_eq_zero_iff` or directly show mass zero.
- If `T(A)=t`, all cell sizes match. `multiPile_card` gives exactly `prod_ij t_ij!` decks in that subtype. `card_fiber_obsAlloc` gives `prod_i n_i!` decks in X. All denominator factors positive. D.1 uniform pushforward lemma yields the pre-reset/cut membership mass `prod_ij t_ij! / prod_i n_i!` for A, zero otherwise.

This counts **the whole pre-reset deck fiber**, including unselected card order, once. It replaces the earlier separate per-pile choose/profile proof for *deterministic redistribution*. It does not by itself replace the explicit general fixed-pair subset exchange transition theorem for arbitrary initial histograms: keep C1 for that.

## D.3 Post-reset and exact shell law

Write `H_P ; D ; H_Q` as the pre-cut allocation law followed by `fiberLaw (obsAlloc Q)`; use `GSR.apply_map_kernel` or `FiniteKernel.apply_comp`, do not expand a sum over all full decks. To compute output mass at e, only A=obsAlloc Q e contributes. `fiberLaw_mass` divides by `prod_j m_j!`. This proves the target pointwise formula. A quick alternative to proving equality with `fiberLaw (T_d)` by its exact cardinality is the generic lemma "mass constant on a nonempty fiber and zero outside => uniform fiber law". Normalize using `Dist.sum_mass` and `sum_if_constant`; cancellation of fiber size is legal by surjectivity of reachable observation. Then no new factorial algebra is needed in this step.

To obtain stationary table probabilities, two choices:
- compose uniform deck -> uniform destination allocation -> histogram and reuse `histogram_stationary_mass` and `uniformDeck_pushforward_eq_uniformAlloc`; or
- derive the shell cardinality by applying `Dist.sum_mass` to the proved mass formula and multiply through by factorial products. This yields `|shell| * prod t! = prod n! prod m!`. Divide by `N!` (`Fintype.card_perm`). Both should agree; prefer reusing the earlier theorem, use the second as a division-free cross-check.

Thus `w_star(T)=prod n! prod m!/(N! prod t!)`, the classical Fisher--Yates law. Cite it. For each reachable t choose a representative destination deck e (classical surjectivity), let D_t=e.trans d.symm. It has table t. For an operational plan independent of card identities, choose D_t from the table of position partitions instead, using D.6. The law of the row is independent of which D_t is chosen, as proved above. Do not introduce an algorithm that reads d's card identities to choose the cut.

## D.4 Mix table laws, exact TV and finite sandwich

Let w be a `Dist` on reachable tables, independent of all local resets, and D_w a stochastic position action from `w.map D_t`. For a fixed start d, apply H_P, then D_w, then H_Q. Prove the ideal row is `FiniteKernel.apply w (fiberLaw T_d surj)`. One way: use `apply_map_kernel`, `apply_comp` and interchange of two independent draws (`GSR.apply_uniform_uniform_eq_product` where uniform, otherwise `distProductFinsupp_mass` and `FiniteKernel.apply_mass`). `D_t` must not depend on the random pre/post samples. Another way: use `apply_mass` to swap the sum over t and pre deck with `Finset.sum_comm`; establish this generic interchange for kernels once. The product law on noise also avoids expanding huge permutations; `comp_pak_eq_pak_conv` plus convolution bilinearity.

Uniform target is `apply (marginalLaw T_d) (fiberLaw T_d)`. By TV isometry the ideal error is exactly `TV(w,w_star)` (reindex if the table types depend on d; prove table values/range independent of d by relabeling, D.6).

For finite local kernels F_P,F_Q with uniform row errors deltaP,deltaQ against H_P,H_Q, first fix d:

```
actual = F_P ; D_w ; F_Q
ideal  = H_P ; D_w ; H_Q
TV(actual(d),U) <= TV(w,w_star)+deltaP+deltaQ.
```

Use `ProtocolCertificate` or two `apply_tv_of_row_bound` steps plus contraction; cap at 1. `F_P` and `F_Q` preserve the relevant partitions, so the observed final table is exactly T sampled at the cut, no matter how imperfect the local shuffles are. `Dist.tv_map_contraction` gives the exact lower bound `TV(w,w_star) <= TV(actual(d),U)`. The lower bound needs pile-preservation, not closeness to reset. For arbitrary random initial decks the upper bound follows by `mixtureTV_le` with same per-row upper bound. **Do not extend the fixed-start lower bound to an arbitrary initial mixture**: the observed original-source labels depend on the start; uniform input is a counterexample.

If nonempty allowed support B, minimum ideal TV is `1-w_star(B)`. Use `Dist.tv_eq_one_sub_overlap` (the overlap mass is sum of min); outside B zero mass, overlap ≤ w_star(B). When positive, condition w_star on B; on B new mass ≥ original so overlap equals w_star(B). If zero, every supported w has TV=1. This supports fixed easy-to-count ranges and cost LP. Do not call truncated w best for cost unless the objective is only residual error.

## D.5 Two piles and existing BL work

For source=destination 50/49, index by k in `{k : Nat // k <= min m (N-m)}` or `Fin (min m (N-m)+1)`. Table rows `[m-k,k]` and `[k,N-m-k]`. Compute w_star(k) as `choose(m,k)*choose(N-m,k)/choose(N,m)` via factorial identities; handle k=0 identity separately if existing BL type requires positive exchange. Prove `D_k` swaps fixed contiguous k-position blocks, independent of order, and realizes this table. Choose the cheapest physically feasible block geometry; no difference to the ideal shell law. k sampled according to w_star makes ideal law U after one cut. Full count for any fixed k gives TV=1-w_star(k), which is a useful lower bound for one-cut protocols. For fixed-k *repeated* deterministic cuts, pre-reset before each cut induces the same membership kernel as uniform-subset exchange, by the pre-cut mass formula: in the two-pile case the mass of each reachable A is `1/(choose(m,k)*choose(N-m,k))`. Reuse `fixedPairKernel_mass_choose` or `LiteralSwapKernel` rather than a new hypergeometric Markov proof. With final reset, membership TV equals full ideal TV. This identifies the three fixed-cut reference q3 with previously proved BL q3; finite shuffles require pre resets, unlike independent subset exchange terminal-only schedules. Repeated random-size cuts likewise use a weighted mixture of k-step kernels. The existing terminal-only absorption theorem does NOT delete deterministic pre-cut resets.

## D.6 Feasible tables and constructive representatives

The reachable table carrier is enough for the abstract theorem; for the executable optimizer supply a concrete bounded table type and equivalence to reachable. Given a nonnegative table t with row sums n and column sums m:

1. For each i choose `P_i ≃ Sigma j, Fin(t_ij)` (card equality by row sum); take inverse images of each j slot as source cell P_ij. For each j similarly split Q_j into Q_ij using column sum. These are partitions of positions and each pair of corresponding cells has equal card. Use existing gluing of per-cell equivalences `Q_ij ≃ P_ij` to build **pullback** D. Then `Q_j.image D` is the union of P_ij over i; intersect P_i gives P_ij. No dependence on d. A single theorem of cell membership/card is enough for all tables.
2. `T_d(D.trans d)=t` since card relabel d preserves intersections/cardinality. Thus every feasible table reachable from any fixed d. Infeasible margins cannot arise from partitions. Use bounded entries `Fin (N+1)` or a subtype over matrices with margin equalities for computable carrier; no Fintype on all Nat/Int functions. Prove two-way conversion only after abstract result.
3. Uniform random deck of *position identities*, observed under P,Q, yields exactly w_star. To sample, use a trusted exact digital uniform permutation (Fisher--Yates), then compress to table; for two piles, exact hypergeometric sampler via selecting a uniform m-subset of N indices, counting those in other pile. This samples table only, not physical deck. A direct weighted integer draw or Patefield algorithm can be optimized later; account for RNG and counting. If approximation is used, include TV(w_actual,w_star) explicitly. Do not use uniform sampling of tables; the margins generally have unequal weights.
4. Construct D as a deterministic movement procedure with known slot/block permutations; make physical feasibility explicit (some general transport tables require intermediate storage). For two piles exchange exactly k blocks; for multi-pile include number of transfers, capacity constraints at intermediate steps, and time costs. Never give a mathematical arbitrary permutation unit cost without specifying implementation.

## D.7 Regression / failure checklist

- Small test P=(2,1), Q=(1,2), not just equal capacities; also zero-sized piles, N=0, k=0, maximal k. For N=4, m=2, w*(0,1,2)=(1,4,1)/6. Uniform over three k is not equilibrium. Fixed k=1 gives ideal TV 1/3; fixed k=0 or 2 TV 5/6. Compare every ideal mass via exhaustive local permutations in Python only.
- Verify actual map orientation with a non-involutive D and a nonidentity initial deck. Symmetric block swaps alone cannot expose reversal errors.
- Uniform inside each pile is not uniform global deck; exactly the observed table distribution supplies missing randomness. Support lower bounds hold only for fixed-start reference and no extra cross-pile movement.
- `card_fiber_obsAlloc` assumes the allocation capacity vector matches P or Q. Keep `P`, `Q`, R (cards) and C (positions) separate; use no casts between card identities and positions other than the explicit deck permutation.
- Do not turn these Lean lemmas into `native_decide` over full deck state space. Test generic statements at small abstract types then import at N=99. Mark each milestone complete only after canonical build and axiom check.
