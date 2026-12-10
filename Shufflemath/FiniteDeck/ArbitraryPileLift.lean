module

public import Shufflemath.FiniteDeck.FixedPairQuotient
public import Shufflemath.FiniteDeck.PhysicalFixedPair
public import Shufflemath.FiniteDeck.PhysicalProtocol
public import Shufflemath.FiniteDeck.TerminalCertificate
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiberDisintegration
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

variable {N p c : Nat} {n : Fin p → Nat}

/-!
# Arbitrary-pile histogram lift (finish guide §3)

The fixed-pair quotient development lands the commuting square
`fixedPairQuotient_uniform_fiber_lift`: pushing the allocation-uniform law
through the signed-histogram observation and applying the raw fixed-pair kernel
is the same as applying the histogram quotient and then the uniform fiber lift.
This module assembles that one-step law into an arbitrary exchange list and
lifts the resulting histogram-TV identity to a genuine deck-level certificate
over the block layout:

* `PairExchange` packages a legal fixed-pair step `(i, j, k)` for arbitrary pile
  capacities — including `k = 0`, repeated destinations across the list, and the
  empty list;
* `PairExchange.fiberLaw_compList` is the list-level lift
  `U E_1 … E_t = Q_1 … Q_t U` (pure associativity on top of the one-step law,
  the same shape as `HeteroStep.obsAlloc_compList`);
* `ownerColor_fiberSet_singleton` identifies the allocation fiber of the
  original-owner coloring as a singleton by a direct cell contradiction — no
  color-orbit theorem, no new combinatorial orbit argument;
* `allocTV_eq_histTV` says that from the original-owner start the exact
  allocation TV equals the histogram TV (via `FiberDisintegration.tv_fiber_lift`,
  which cancels the lift on both sides);
* `fiberUniform_run_tv_eq` generalizes to an arbitrary initial histogram that is
  *given* as a uniform conditional lift (the guide's "require a uniform
  conditional lift as the input");
* `arbitraryPile_deck_certificate` combines the terminal certificate
  (`physicalPrefix_tv_le_telescopeBound_add_marginal`) with the observation
  square (`physicalFixedPairKernel_obsAlloc_square`) and the uniform pushforward
  (`uniformDeck_pushforward_eq_uniformAlloc`) to give the deck-level bound
  `histTV + Σ_i C(n_i, 2) / 2^{t_i}` — the conservative general budget computed
  at the original capacities.
-/

/-- A legal fixed-pair exchange step for arbitrary pile capacities: exchange `k`
cards between piles `i ≠ j`, each holding at least `k`.  Allows `k = 0` (a no-op
step), repeated destinations across list entries, and the empty list. -/
structure PairExchange (p : Nat) (n : Fin p → Nat) where
  /-- Source pile. -/
  i : Fin p
  /-- Destination pile. -/
  j : Fin p
  /-- Number of cards exchanged. -/
  k : Nat
  /-- The two piles are distinct. -/
  hij : i ≠ j
  /-- The source pile holds at least `k` cards. -/
  hki : k ≤ n i
  /-- The destination pile holds at least `k` cards. -/
  hkj : k ≤ n j

namespace PairExchange

/-- The allocation-level fixed-pair kernel of a legal step. -/
noncomputable def kernel (s : PairExchange p n) :
    FiniteKernel (Allocation N p n) (Allocation N p n) :=
  fixedPairKernelK s.i s.j s.k s.hij s.hki s.hkj

/-- The histogram quotient kernel of a legal step under coloring `color`. -/
noncomputable def quotient (color : Fin N → Fin c) (s : PairExchange p n) :
    FiniteKernel
      (@GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color))
      (@GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color)) :=
  fixedPairQuotient color s.i s.j s.k s.hij s.hki s.hkj

/-- **The list lift** (`U E_1 … E_t = Q_1 … Q_t U`): the uniform fiber law
intertwines the composition of the allocation kernels with the composition of the
histogram quotient kernels.  Pure associativity on top of the one-step law
`fixedPairQuotient_uniform_fiber_lift`; a single `U` is independent of the steps. -/
theorem fiberLaw_compList (color : Fin N → Fin c) (xs : List (PairExchange p n))
    [FI : Fintype (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin c → Int) (signedHist color))]
    [DEQ : DecidableEq (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin c → Int) (signedHist color))]
    [NE : Nonempty (Allocation N p n)] :
    FiniteKernel.comp
        (FiberDisintegration.fiberLaw (histObserve N p c n color)
          (GenericQuotient.observe_surjective (signedHist color)))
        (compList (xs.map fun s => kernel s))
      = FiniteKernel.comp
        (compList (xs.map fun s => quotient color s))
        (FiberDisintegration.fiberLaw (histObserve N p c n color)
          (GenericQuotient.observe_surjective (signedHist color))) := by
  induction xs with
  | nil => simp [compList_nil]
  | cons s xs ih =>
    simp only [List.map_cons, compList_cons]
    have hstep : FiniteKernel.comp
        (FiberDisintegration.fiberLaw (histObserve N p c n color)
          (GenericQuotient.observe_surjective (signedHist color)))
        (kernel s)
      = FiniteKernel.comp (quotient color s)
        (FiberDisintegration.fiberLaw (histObserve N p c n color)
          (GenericQuotient.observe_surjective (signedHist color))) :=
      fixedPairQuotient_uniform_fiber_lift s.i s.j s.k s.hij s.hki s.hkj color
    rw [← FiniteKernel.comp_assoc, hstep, FiniteKernel.comp_assoc, ih,
      ← FiniteKernel.comp_assoc]

section

variable {N p : Nat} {n : Fin p → Nat} (hsum : (∑ i, n i) = N)

/-- One legal fixed-pair exchange on the block layout, as a physical deck kernel. -/
noncomputable def deckStep
    (s : PairExchange p (fun i => (blockCap N p n i).card)) :
    FiniteKernel (Deck N) (Deck N) :=
  physicalFixedPairKernel (blockCap N p n) (blockIsPartition N p n hsum)
    s.i s.j s.k s.hij s.hki s.hkj

/-- One legal fixed-pair exchange on the block layout as a costed deck kernel
with a declared cost. -/
noncomputable def exchangeCosted
    (s : PairExchange p (fun i => (blockCap N p n i).card)) (cost : Rat)
    (hcost : 0 ≤ cost) : CostedKernel (Deck N) :=
  ⟨deckStep hsum s, cost, hcost⟩

/-- The composed observation square for a list of block-layout exchanges: the
deck run followed by the deterministic allocation observation equals the
deterministic observation followed by the allocation-level run. -/
theorem obsAlloc_compList_block
    (xs : List (PairExchange p (fun i => (blockCap N p n i).card))) :
    FiniteKernel.comp
        (compList (xs.map fun s => deckStep hsum s))
        (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
      = FiniteKernel.comp
        (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
        (compList (xs.map fun s => kernel s)) := by
  have hsq (s : PairExchange p (fun i => (blockCap N p n i).card)) :
      FiniteKernel.comp (deckStep hsum s)
          (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
        = FiniteKernel.comp
          (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
          (kernel s) :=
    physicalFixedPairKernel_obsAlloc_square (blockCap N p n) (blockIsPartition N p n hsum)
      s.i s.j s.k s.hij s.hki s.hkj
  induction xs with
  | nil => simp [compList_nil]
  | cons s xs ih =>
    simp only [List.map_cons, compList_cons]
    calc FiniteKernel.comp
          (FiniteKernel.comp (deckStep hsum s)
            (compList (xs.map fun t => deckStep hsum t)))
          (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
      = FiniteKernel.comp (deckStep hsum s)
          (FiniteKernel.comp
            (compList (xs.map fun t => deckStep hsum t))
            (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))) :=
        FiniteKernel.comp_assoc _ _ _
    _ = FiniteKernel.comp (deckStep hsum s)
          (FiniteKernel.comp
            (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
            (compList (xs.map fun t => kernel t))) := by rw [ih]
    _ = FiniteKernel.comp
          (FiniteKernel.comp (deckStep hsum s)
            (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))))
          (compList (xs.map fun t => kernel t)) :=
        (FiniteKernel.comp_assoc _ _ _).symm
    _ = FiniteKernel.comp
          (FiniteKernel.comp
            (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
            (kernel s))
          (compList (xs.map fun t => kernel t)) := by rw [hsq s]
    _ = FiniteKernel.comp
          (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
          (FiniteKernel.comp (kernel s)
            (compList (xs.map fun t => kernel t))) :=
        FiniteKernel.comp_assoc _ _ _

/-- The observed-run identity for a block-layout exchange list: observing the
deck run is the allocation run of the observed start. -/
theorem observedRun_block (μ : Dist (Deck N))
    (xs : List (PairExchange p (fun i => (blockCap N p n i).card))) :
    (FiniteKernel.apply μ (compList (xs.map fun s => deckStep hsum s))).map
        (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))
      = FiniteKernel.apply
        (μ.map (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
        (compList (xs.map fun s => kernel s)) := by
  calc (FiniteKernel.apply μ (compList (xs.map fun s => deckStep hsum s))).map
          (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))
      = FiniteKernel.apply μ (FiniteKernel.comp
          (compList (xs.map fun s => deckStep hsum s))
          (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))) := by
        rw [(FiniteKernel.apply_comp μ _ _).symm, GSR.apply_deterministic]
    _ = FiniteKernel.apply μ (FiniteKernel.comp
          (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
          (compList (xs.map fun s => kernel s))) := by
        rw [obsAlloc_compList_block hsum xs]
    _ = FiniteKernel.apply (μ.map (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
        (compList (xs.map fun s => kernel s)) := by
        rw [(FiniteKernel.apply_comp μ _ _).symm, GSR.apply_deterministic]

/-- The declared cost of a block-layout exchange list. -/
theorem exchangeCosted_list_cost
    (xs : List (PairExchange p (fun i => (blockCap N p n i).card)))
    (cost : Rat) (hcost : 0 ≤ cost) :
    CostedKernel.protocolCost (xs.map fun s => exchangeCosted hsum s cost hcost)
      = (xs.length : Rat) * cost := by
  induction xs with
  | nil => simp [CostedKernel.protocolCost]
  | cons s xs ih =>
    simp only [List.map_cons, CostedKernel.protocolCost_cons, List.length_cons]
    have hcst : (exchangeCosted hsum s cost hcost).cost = cost := rfl
    rw [hcst, ih]
    push_cast
    ring

end

end PairExchange

/-- The block capacities sum to `N`. -/
theorem blockCapSum (N p : Nat) (n : Fin p → Nat) (hsum : (∑ i, n i) = N) :
    (∑ i : Fin p, (blockCap N p n i).card) = N := by
  have h' : (fun i : Fin p => (blockCap N p n i).card) = n :=
    funext fun i => blockCap_card N p n hsum i
  rw [h']
  exact hsum

/-- Pushing a point mass through an observation is the point mass of the
observed value. -/
theorem pointMass_map {α β : Type*} (x : α) (f : α → β) :
    (Dist.pointMass x).map f = Dist.pointMass (f x) := by
  simp [Dist.pointMass, Convexity.StdSimplex.map_single]

/-- The uniform pushforward of an observation is its fiber marginal. -/
theorem marginalLaw_eq_uniform_pushforward {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β] (observe : β → α) :
    FiberDisintegration.marginalLaw observe = (GSR.uniformDist β).map observe := by
  ext x
  change Dist.mass (FiberDisintegration.marginalLaw observe) x
    = Dist.mass ((GSR.uniformDist β).map observe) x
  rw [FiberDisintegration.marginalLaw_mass, ReversibleQuotient.uniformPushforward_mass]

/-- The deck-observation marginal law is the uniform allocation law at the block
capacities. -/
theorem marginalLaw_obsAlloc_eq_uniformAlloc (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ i, n i) = N) :
    FiberDisintegration.marginalLaw
        (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))
      = uniformAlloc (blockCapSum N p n hsum) := by
  rw [marginalLaw_eq_uniform_pushforward]
  exact uniformDeck_pushforward_eq_uniformAlloc n hsum

/-- The uniform allocation law is the fiber lift of the histogram stationary law. -/
theorem uniformAlloc_eq_apply_fiberLaw_histStationary (hsum : (∑ i, n i) = N)
    (color : Fin N → Fin c)
    [FI : Fintype (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin c → Int) (signedHist color))]
    [DEQ : DecidableEq (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin c → Int) (signedHist color))]
    [NE : Nonempty (Allocation N p n)] :
    uniformAlloc hsum
      = FiniteKernel.apply (histStationary N p c n hsum color)
        (FiberDisintegration.fiberLaw (histObserve N p c n color)
          (GenericQuotient.observe_surjective (signedHist color))) := by
  have h1 : histStationary N p c n hsum color
      = FiberDisintegration.marginalLaw (histObserve N p c n color) := by
    ext x
    change Dist.mass (histStationary N p c n hsum color) x
      = Dist.mass (FiberDisintegration.marginalLaw (histObserve N p c n color)) x
    rw [FiberDisintegration.marginalLaw_mass]
    show Dist.mass ((GSR.uniformDist (Allocation N p n)).map (histObserve N p c n color)) x = _
    rw [ReversibleQuotient.uniformPushforward_mass]
  rw [h1]
  rw [FiberDisintegration.marginal_comp_fiber_eq_uniform (histObserve N p c n color)
    (GenericQuotient.observe_surjective (signedHist color))]
  rfl

/-- Under the original-owner coloring (`color = A0.val`), the signed histogram of
`A0` determines `A0`: its observation fiber is the singleton `{A0}`.  Direct cell
contradiction — no orbit argument. -/
theorem ownerColor_fiberSet_singleton (A0 : Allocation N p n)
    [DEQ : DecidableEq (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin p → Int) (signedHist A0.val))] :
    FiberDisintegration.fiberSet (histObserve N p p n A0.val)
        (histObserve N p p n A0.val A0) = {A0} := by
  ext A
  simp only [FiberDisintegration.fiberSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro h
    apply Subtype.ext
    funext x
    by_contra hne
    have hcell : ownerHist A0.val A (A.val x, A0.val x)
        = ownerHist A0.val A0 (A.val x, A0.val x) :=
      Int.ofNat.inj (congrFun (congrArg Subtype.val h) (A.val x, A0.val x))
    have hzero : ownerHist A0.val A0 (A.val x, A0.val x) = 0 := by
      have hne' : ∀ y : Fin N, ownerCell A0.val A0 y ≠ (A.val x, A0.val x) := by
        intro y hcell'
        have h1' : A0.val y = A.val x := congrArg Prod.fst hcell'
        have h2' : A0.val y = A0.val x := congrArg Prod.snd hcell'
        exact hne (h1'.symm.trans h2')
      have hfilter : Finset.univ.filter
          (fun y : Fin N => ownerCell A0.val A0 y = (A.val x, A0.val x)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun y _ => hne' y)
      have h4 : ownerHist A0.val A0 (A.val x, A0.val x)
          = (Finset.univ.filter
            (fun y : Fin N => ownerCell A0.val A0 y = (A.val x, A0.val x))).card := rfl
      rw [h4, hfilter]
      simp
    have hpos : 0 < ownerHist A0.val A (A.val x, A0.val x) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
    rw [hcell] at hpos
    rw [hzero] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro h
    subst h
    rfl

/-- Under the original-owner coloring, the point mass at `A0` is the uniform
fiber lift of the observed histogram state. -/
theorem ownerColor_pointMass_eq_fiberLaw (A0 : Allocation N p n)
    [FI : Fintype (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin p → Int) (signedHist A0.val))]
    [DEQ : DecidableEq (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin p → Int) (signedHist A0.val))]
    [NE : Nonempty (Allocation N p n)] :
    Dist.pointMass A0 =
      FiberDisintegration.fiberLaw (histObserve N p p n A0.val)
        (GenericQuotient.observe_surjective (signedHist A0.val))
        (histObserve N p p n A0.val A0) := by
  ext b
  change Dist.mass (Dist.pointMass A0) b
    = Dist.mass (FiberDisintegration.fiberLaw (histObserve N p p n A0.val)
      (GenericQuotient.observe_surjective (signedHist A0.val))
      (histObserve N p p n A0.val A0)) b
  have hL := Dist.mass_pointMass A0 b
  have hR := FiberDisintegration.fiberLaw_mass
    (histObserve N p p n A0.val)
    (GenericQuotient.observe_surjective (signedHist A0.val))
    (histObserve N p p n A0.val A0) b
  have hcard : (FiberDisintegration.fiberSet (histObserve N p p n A0.val)
      (histObserve N p p n A0.val A0)).card = 1 := by
    rw [ownerColor_fiberSet_singleton A0]
    simp
  have hkey : histObserve N p p n A0.val b = histObserve N p p n A0.val A0 ↔ b = A0 := by
    constructor
    · intro h
      have : b ∈ FiberDisintegration.fiberSet (histObserve N p p n A0.val)
          (histObserve N p p n A0.val A0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩
      rw [ownerColor_fiberSet_singleton A0] at this
      exact Finset.mem_singleton.mp this
    · intro h
      subst h
      rfl
  rw [hL, hR]
  by_cases hb : b = A0
  · subst hb
    simp [hcard]
  · have hne : ¬(histObserve N p p n A0.val b = histObserve N p p n A0.val A0) :=
      mt hkey.mp hb
    simp [hb, hne]

/-- **Sorted allocation run factorization**: from the point mass at `A0`
(original-owner coloring), the allocation-level run of the exchange list factors
as the quotient-level run followed by the uniform fiber lift. -/
theorem sortedAlloc_run_eq (xs : List (PairExchange p n)) (A0 : Allocation N p n)
    [FI : Fintype (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin p → Int) (signedHist A0.val))]
    [DEQ : DecidableEq (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin p → Int) (signedHist A0.val))]
    [NE : Nonempty (Allocation N p n)] :
    FiniteKernel.apply (Dist.pointMass A0) (compList (xs.map fun s => PairExchange.kernel s))
      = FiniteKernel.apply
        (FiniteKernel.apply
          (Dist.pointMass (histObserve N p p n A0.val A0))
          (compList (xs.map fun s => PairExchange.quotient A0.val s)))
        (FiberDisintegration.fiberLaw (histObserve N p p n A0.val)
          (GenericQuotient.observe_surjective (signedHist A0.val))) := by
  have hpm : Dist.pointMass A0
      = FiniteKernel.apply
        (Dist.pointMass (histObserve N p p n A0.val A0))
        (FiberDisintegration.fiberLaw (histObserve N p p n A0.val)
          (GenericQuotient.observe_surjective (signedHist A0.val))) := by
    rw [FiniteKernel.apply_pointMass, ownerColor_pointMass_eq_fiberLaw A0]
  calc FiniteKernel.apply (Dist.pointMass A0) (compList (xs.map fun s => PairExchange.kernel s))
    = FiniteKernel.apply
        (FiniteKernel.apply
          (Dist.pointMass (histObserve N p p n A0.val A0))
          (FiberDisintegration.fiberLaw (histObserve N p p n A0.val)
            (GenericQuotient.observe_surjective (signedHist A0.val))))
        (compList (xs.map fun s => PairExchange.kernel s)) := by rw [hpm]
    _ = FiniteKernel.apply
        (Dist.pointMass (histObserve N p p n A0.val A0))
        (FiniteKernel.comp
          (FiberDisintegration.fiberLaw (histObserve N p p n A0.val)
            (GenericQuotient.observe_surjective (signedHist A0.val)))
          (compList (xs.map fun s => PairExchange.kernel s))) :=
        FiniteKernel.apply_comp _ _ _
    _ = FiniteKernel.apply
        (Dist.pointMass (histObserve N p p n A0.val A0))
        (FiniteKernel.comp
          (compList (xs.map fun s => PairExchange.quotient A0.val s))
          (FiberDisintegration.fiberLaw (histObserve N p p n A0.val)
            (GenericQuotient.observe_surjective (signedHist A0.val)))) := by
        rw [PairExchange.fiberLaw_compList A0.val xs]
    _ = FiniteKernel.apply
        (FiniteKernel.apply
          (Dist.pointMass (histObserve N p p n A0.val A0))
          (compList (xs.map fun s => PairExchange.quotient A0.val s)))
        (FiberDisintegration.fiberLaw (histObserve N p p n A0.val)
          (GenericQuotient.observe_surjective (signedHist A0.val))) :=
        (FiniteKernel.apply_comp _ _ _).symm

/-- **Fiber-uniform start**: for an initial histogram macrostate `ν` whose
microscopic conditional law is the uniform fiber lift, the allocation-level TV
after the exchange list equals the histogram-level TV after the quotient list.
This is the guide's "require a uniform conditional lift as the input" form for
initial histograms other than the original-owner point mass. -/
theorem fiberUniform_run_tv_eq (color : Fin N → Fin c)
    (ν : Dist (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin c → Int) (signedHist color)))
    (xs : List (PairExchange p n)) (hsum : (∑ i, n i) = N)
    [FI : Fintype (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin c → Int) (signedHist color))]
    [DEQ : DecidableEq (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin c → Int) (signedHist color))]
    [NE : Nonempty (Allocation N p n)] :
    Dist.tv
      (FiniteKernel.apply
        (FiniteKernel.apply ν
          (FiberDisintegration.fiberLaw (histObserve N p c n color)
            (GenericQuotient.observe_surjective (signedHist color))))
        (compList (xs.map fun s => PairExchange.kernel s)))
      (uniformAlloc hsum)
    = Dist.tv
      (FiniteKernel.apply ν (compList (xs.map fun s => PairExchange.quotient color s)))
      (histStationary N p c n hsum color) := by
  rw [uniformAlloc_eq_apply_fiberLaw_histStationary hsum color]
  rw [FiniteKernel.apply_comp]
  rw [PairExchange.fiberLaw_compList color xs]
  rw [← FiniteKernel.apply_comp]
  exact FiberDisintegration.tv_fiber_lift (histObserve N p c n color)
    (GenericQuotient.observe_surjective (signedHist color))
    (FiniteKernel.apply ν (compList (xs.map fun s => PairExchange.quotient color s)))
    (histStationary N p c n hsum color)

/-- **Exact allocation TV = histogram TV** from the original-owner start: for any
starting allocation `A0` colored by its own owner (`color = A0.val`), the
allocation-level TV of the exchange list to `uniformAlloc` equals the
histogram-level TV of the quotient list to `histStationary`.  The singleton fiber
identifies the point mass with the uniform fiber lift; `tv_fiber_lift` cancels
the lift on both sides. -/
theorem allocTV_eq_histTV (xs : List (PairExchange p n)) (A0 : Allocation N p n)
    (hsum : (∑ i, n i) = N)
    [FI : Fintype (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin p → Int) (signedHist A0.val))]
    [DEQ : DecidableEq (@GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin p → Int) (signedHist A0.val))]
    [NE : Nonempty (Allocation N p n)] :
    Dist.tv
      (FiniteKernel.apply (Dist.pointMass A0) (compList (xs.map fun s => PairExchange.kernel s)))
      (uniformAlloc hsum)
    = Dist.tv
      (FiniteKernel.apply
        (Dist.pointMass (histObserve N p p n A0.val A0))
        (compList (xs.map fun s => PairExchange.quotient A0.val s)))
      (histStationary N p p n hsum A0.val) := by
  rw [uniformAlloc_eq_apply_fiberLaw_histStationary hsum A0.val]
  rw [sortedAlloc_run_eq xs A0]
  exact FiberDisintegration.tv_fiber_lift (histObserve N p p n A0.val)
    (GenericQuotient.observe_surjective (signedHist A0.val))
    (FiniteKernel.apply
      (Dist.pointMass (histObserve N p p n A0.val A0))
      (compList (xs.map fun s => PairExchange.quotient A0.val s)))
    (histStationary N p p n hsum A0.val)

/-- **Arbitrary-pile deck certificate** (finish guide §3): for any starting deck
`d0`, any list of legal fixed-pair exchanges on the block layout, and the
`t i`-riffle physical terminal, the deck-level TV to the uniform deck law is at
most the per-pile collision telescope plus the exact histogram TV of the
original-owner quotient run.  This is the conservative general budget
`histTV + Σ_i C(n_i, 2) / 2^{t_i}`, the telescope computed at the original
capacities `n`. -/
theorem arbitraryPile_deck_certificate (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ i, n i) = N) (t : Fin p → Nat) (c : Fin p → Rat) (hc : ∀ i, 0 ≤ c i)
    (cost : Rat) (hcost : 0 ≤ cost) (d0 : Deck N)
    (xs : List (PairExchange p (fun i => (blockCap N p n i).card)))
    [FI : Fintype (@GenericQuotient.ReachObs
      (Allocation N p (fun i => (blockCap N p n i).card))
      (Fin p × Fin p → Int)
      (signedHist (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val))]
    [DEQ : DecidableEq (@GenericQuotient.ReachObs
      (Allocation N p (fun i => (blockCap N p n i).card))
      (Fin p × Fin p → Int)
      (signedHist (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val))]
    [NE : Nonempty (Allocation N p (fun i => (blockCap N p n i).card))] :
    Dist.tv
      (FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted
          ((xs.map fun s => PairExchange.exchangeCosted hsum s cost hcost) ++
            physicalRiffleList N p n hsum t c hc)))
      (GSR.uniformDist (Deck N))
    ≤ pileTelescopeBound p n (fun i => 2 ^ t i) +
      Dist.tv
        (FiniteKernel.apply
          (Dist.pointMass
            (histObserve N p p (fun i => (blockCap N p n i).card)
              (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val
              (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0)))
          (compList (xs.map fun s =>
            PairExchange.quotient (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val s)))
        (histStationary N p p (fun i => (blockCap N p n i).card)
          (blockCapSum N p n hsum)
          (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val) := by
  classical
  have hbound : Dist.tv
      (FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted
          ((xs.map fun s => PairExchange.exchangeCosted hsum s cost hcost) ++
            physicalRiffleList N p n hsum t c hc)))
      (GSR.uniformDist (Deck N))
    ≤ pileTelescopeBound p n (fun i => 2 ^ t i) +
      Dist.tv
        (FiniteKernel.apply
          (Dist.pointMass (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0))
          (compList (xs.map fun s => PairExchange.kernel s)))
        (uniformAlloc (blockCapSum N p n hsum)) := by
    have h0 := physicalPrefix_tv_le_telescopeBound_add_marginal N p n hsum t
      (xs.map fun s => PairExchange.exchangeCosted hsum s cost hcost) (Dist.pointMass d0)
    have hA : FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted
          ((xs.map fun s => PairExchange.exchangeCosted hsum s cost hcost) ++
            physicalRiffleList N p n hsum t c hc))
        = FiniteKernel.apply
          (FiniteKernel.apply (Dist.pointMass d0)
            (ProtocolCertificate.kernelOfCosted
              (xs.map fun s => PairExchange.exchangeCosted hsum s cost hcost)))
          (physicalPileProtocol N p n hsum (fun i => 2 ^ t i) (fun i => by positivity)) := by
      rw [kernelOfCosted_append, physicalRiffleList_execution N p n hsum t c hc]
      exact (FiniteKernel.apply_comp _ _ _).symm
    have hk : ProtocolCertificate.kernelOfCosted
        (xs.map fun s => PairExchange.exchangeCosted hsum s cost hcost)
        = compList (xs.map fun s => PairExchange.deckStep hsum s) := by
      simp only [ProtocolCertificate.kernelOfCosted]
      rw [List.map_map]
      have hfun : (CostedKernel.step ∘ fun s => PairExchange.exchangeCosted hsum s cost hcost)
          = fun s => PairExchange.deckStep hsum s := by
        funext s
        rfl
      rw [hfun]
    have hmarg : (FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted
          (xs.map fun s => PairExchange.exchangeCosted hsum s cost hcost))).map
          (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))
        = FiniteKernel.apply
          (Dist.pointMass (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0))
          (compList (xs.map fun s => PairExchange.kernel s)) := by
      rw [hk, PairExchange.observedRun_block hsum (Dist.pointMass d0) xs, pointMass_map]
    rw [hA, hmarg.symm, (marginalLaw_obsAlloc_eq_uniformAlloc N p n hsum).symm]
    exact h0
  have htv : Dist.tv
      (FiniteKernel.apply
        (Dist.pointMass (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0))
        (compList (xs.map fun s => PairExchange.kernel s)))
      (uniformAlloc (blockCapSum N p n hsum))
    = Dist.tv
      (FiniteKernel.apply
        (Dist.pointMass
          (histObserve N p p (fun i => (blockCap N p n i).card)
            (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val
            (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0)))
        (compList (xs.map fun s =>
          PairExchange.quotient (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val s)))
      (histStationary N p p (fun i => (blockCap N p n i).card)
        (blockCapSum N p n hsum)
        (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val) :=
    allocTV_eq_histTV xs (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0)
      (blockCapSum N p n hsum)
  rw [htv] at hbound
  exact hbound

/-- The declared cost of the full arbitrary-pile protocol (exchanges + riffles). -/
theorem arbitraryPile_protocol_cost (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ i, n i) = N) (t : Fin p → Nat) (c : Fin p → Rat) (hc : ∀ i, 0 ≤ c i)
    (cost : Rat) (hcost : 0 ≤ cost)
    (xs : List (PairExchange p (fun i => (blockCap N p n i).card))) :
    CostedKernel.protocolCost
      ((xs.map fun s => PairExchange.exchangeCosted hsum s cost hcost) ++
        physicalRiffleList N p n hsum t c hc)
      = (xs.length : Rat) * cost +
        ((List.finRange p).map (fun i => (t i : Rat) * c i)).sum := by
  rw [CostedKernel.protocolCost_append,
    PairExchange.exchangeCosted_list_cost hsum xs cost hcost,
    physicalRiffleList_cost N p n hsum t c hc]

end FiniteDeck
end Shufflemath