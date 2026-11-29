module

public import Shufflemath.FiniteDeck.MultiPileFiber
public import Shufflemath.FiniteDeck.BlockPartition
public import Shufflemath.FiniteDeck.MultiExchange
public import Shufflemath.FiniteDeck.UniformTransport
public import Shufflemath.ReversibleQuotient
public import Shufflemath.FiniteDeck.UniformExchange
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath.FiniteDeck

open Classical

/-!
# B1 — general allocation counts and the uniform deck projection

The `obsAlloc` observation maps a deck `d` to its allocation relative to a
position partition `P`: the owner of card `x` is the pile containing the position
`d.symm x`.  The module proves:

* the per-pile images of `d` under `P` are exactly the pile-card sets of the
  observed allocation (`obsAlloc_pileCard`), and `obsAlloc d = A` iff the
  per-pile images of `d` equal the per-pile card sets of `A` (`obsAlloc_eq_iff`);
* the deck fiber over any allocation is in bijection with the multi-pile fiber
  (`obsAlloc_fiber_equiv`), and therefore has constant cardinality
  `∏ i, (|P i|)!` (`card_fiber_obsAlloc`);
* the general card identity (`allocation_card_mul`):
    `card (Allocation N p n) · ∏ i, (n i)! = N!`;
* the uniform deck pushforward is the uniform law over allocations
  (`uniformDeck_pushforward_eq_uniformAlloc`), via the reversible-quotient
  uniform-projection formula.
-/

variable {N p : Nat}

/-- The pile `i` filter of the deck-observation map is exactly the image of the
    position pile `P i` under the deck — the pile-card set of the observed
    allocation. -/
theorem obsAlloc_image_eq (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (i : Fin p) :
    Finset.univ.filter (fun x => pileOwner P hP (d.symm x) = i) = (P i).image d := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [pileOwner_iff P hP (d.symm x) i, Finset.mem_image]
  constructor
  · intro h
    exact ⟨d.symm x, h, Equiv.apply_symm_apply d x⟩
  · rintro ⟨y, hy, hyx⟩
    have h1 : d.symm x = y := by rw [← hyx]; exact Equiv.symm_apply_apply d y
    rw [h1]
    exact hy

/-- The deck-observation observation map: the card-owner function of `d`
    relative to the position partition `P` — pile of the position `d.symm x`. -/
noncomputable def obsAlloc (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) : Allocation N p (fun i => (P i).card) :=
  ⟨fun x => pileOwner P hP (d.symm x), by
    classical
    intro i
    rw [obsAlloc_image_eq P hP d i, Finset.card_image_of_injective _ d.injective]⟩

/-- The `i`-th pile of `obsAlloc d` is exactly `(P i).image d`. -/
theorem obsAlloc_pileCard (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (i : Fin p) :
    pileCard (obsAlloc P hP d) i = (P i).image d := by
  exact obsAlloc_image_eq P hP d i

/-- `obsAlloc d = A` iff each per-pile image of `d` is the corresponding
    pile-card set of `A`. -/
theorem obsAlloc_eq_iff (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (A : Allocation N p (fun i => (P i).card)) :
    obsAlloc P hP d = A ↔ ∀ i, (P i).image d = pileCard A i := by
  classical
  constructor
  · intro h
    intro i
    have h' := congrArg (fun X : Allocation N p (fun i => (P i).card) => pileCard X i) h
    exact obsAlloc_pileCard P hP d i ▸ h'
  · intro h
    apply Subtype.ext
    funext x
    have hx_mem : x ∈ pileCard A (A.val x) := by simp [pileCard]
    have h_image : (P (A.val x)).image d = pileCard A (A.val x) := h (A.val x)
    have h_mem : x ∈ (P (A.val x)).image d := h_image.symm ▸ hx_mem
    rw [Finset.mem_image] at h_mem
    rcases h_mem with ⟨y, hy, hyx⟩
    have h1 : d.symm x = y := by rw [← hyx]; exact Equiv.symm_apply_apply d y
    exact (pileOwner_iff P hP (d.symm x) (A.val x)).mpr (h1.symm ▸ hy)

/-- The fiber of `obsAlloc` over `A` — the decks whose observation is `A` —
    is in bijection with the multi-pile fiber realizing the card allocation. -/
noncomputable def obsAlloc_fiber_equiv (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card)) :
    {d : Deck N // obsAlloc P hP d = A} ≃ MultiFiber N p P (fun i => pileCard A i) := by
  classical
  exact {
    toFun := fun ⟨d, hd⟩ => ⟨d, (obsAlloc_eq_iff P hP d A).mp hd⟩
    invFun := fun ⟨d, hd⟩ => ⟨d, (obsAlloc_eq_iff P hP d A).mpr hd⟩
    left_inv := fun ⟨d, hd⟩ => rfl
    right_inv := fun ⟨d, hd⟩ => rfl }

/-- The per-pile card sets of any allocation form a genuine partition. -/
theorem pileCard_partition (P : Fin p → Finset (Fin N)) (A : Allocation N p (fun i => (P i).card)) :
    IsPartition (fun i => pileCard A i) := by
  classical
  constructor
  · intro x
    exact ⟨A.val x, by simp [pileCard]⟩
  · intro i j x h1 h2
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    exact h1'.2.symm.trans h2'.2

/-- The fiber of `obsAlloc` over any allocation has constant cardinality
    `∏ i, (|P i|)!` — via the equiv with the multi-pile fiber plus pileCard_card. -/
theorem card_fiber_obsAlloc (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card)) :
    Fintype.card {d : Deck N // obsAlloc P hP d = A} =
      (Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((P i).card)) := by
  classical
  rw [Fintype.card_congr (obsAlloc_fiber_equiv P hP A)]
  rw [multiPile_card N p P (fun i => pileCard A i) hP (pileCard_partition P A)
    (fun i => (A.property i).symm)]
  apply Finset.prod_congr rfl
  intro i _
  rw [pileCard_card A i]

/-- **Cardinality form of the observation identity**: summing the constant-fiber
    cardinalities over the allocation carrier gives the carrier size back. -/
theorem fiber_card_mul {P : Fin p → Finset (Fin N)} {f : Deck N → Allocation N p (fun i => (P i).card)}
    (m : Nat)
    (h : ∀ y, (Finset.univ.filter (fun x : Deck N => f x = y)).card = m) :
    Fintype.card (Deck N) = Fintype.card (Allocation N p (fun i => (P i).card)) * m := by
  classical
  let e : Deck N ≃ Σ y : Allocation N p (fun i => (P i).card), {x : Deck N // f x = y} :=
    { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
      invFun := fun z => z.2.val
      left_inv := fun x => rfl
      right_inv := by
        rintro ⟨y, x, hx⟩
        subst y
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hc : ∀ y : Allocation N p (fun i => (P i).card),
      Fintype.card {x : Deck N // f x = y} = m := by
    intro y
    rw [Fintype.card_subtype]
    exact h y
  simp [hc]

/-- **The general card identity**:
    `card (Allocation N p n) · ∏ i, (n i)! = N!`. -/
theorem allocation_card_mul (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    Fintype.card (Allocation N p (fun i => (P i).card)) *
      (Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((P i).card)) =
    Nat.factorial N := by
  classical
  have h : ∀ y : Allocation N p (fun i => (P i).card),
      (Finset.univ.filter (fun x : Deck N => obsAlloc P hP x = y)).card =
        (Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((P i).card)) := by
    intro y
    rw [← Fintype.card_subtype]
    exact card_fiber_obsAlloc P hP y
  have key := fiber_card_mul (f := obsAlloc P hP)
    ((Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((P i).card))) h
  have hcard : Fintype.card (Deck N) = Nat.factorial N := by
    rw [Fintype.card_perm]
    simp
  rw [hcard] at key
  exact key.symm

/-- The general-`n` form of the card identity, via `blockCap` (whose capacities
    are exactly `n`). -/
theorem allocation_card_mul_of_sum (n : Fin p → Nat) (hsum : (∑ i, n i) = N) :
    Fintype.card (Allocation N p n) *
      (Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial (n i)) =
    Nat.factorial N := by
  classical
  have hP : IsPartition (blockCap N p n) := blockIsPartition N p n hsum
  have hcard : ∀ i : Fin p, (blockCap N p n i).card = n i := fun i => blockCap_card N p n hsum i
  have h1 := allocation_card_mul (blockCap N p n) hP
  simp only [hcard] at h1
  exact h1

/-- **Uniform deck projection**: pushing the uniform deck law through the
    observation is the uniform law over the allocation carrier. -/
theorem uniformDeck_pushforward_eq_uniformAlloc (n : Fin p → Nat) (hsum : (∑ i, n i) = N) :
    (GSR.uniformDist (Deck N)).map (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)) =
      uniformAlloc (by
        have h' : (fun i : Fin p => (blockCap N p n i).card) = n :=
          funext fun i => blockCap_card N p n hsum i
        rw [h']
        exact hsum) := by
  classical
  have hP : IsPartition (blockCap N p n) := blockIsPartition N p n hsum
  have hsum2 : (∑ i, (blockCap N p n i).card) = N := by
    have h' : (fun i : Fin p => (blockCap N p n i).card) = n :=
      funext fun i => blockCap_card N p n hsum i
    rw [h']
    exact hsum
  have hNcard : Fintype.card (Deck N) = Nat.factorial N := by
    rw [Fintype.card_perm]
    simp
  have key : Fintype.card (Allocation N p (fun i => (blockCap N p n i).card)) *
      (Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((blockCap N p n i).card)) =
      Nat.factorial N := allocation_card_mul (blockCap N p n) hP
  letI : Nonempty (Allocation N p (fun i => (blockCap N p n i).card)) :=
    nonemptyOfSumCapacities N p (fun i => (blockCap N p n i).card) hsum2
  ext A
  have hm : Dist.mass ((GSR.uniformDist (Deck N)).map (obsAlloc (blockCap N p n) hP)) A =
      ((FiberDisintegration.fiberSet (obsAlloc (blockCap N p n) hP) A).card : Rat) /
        (Fintype.card (Deck N) : Rat) :=
    ReversibleQuotient.uniformPushforward_mass _ A
  have hmA : Dist.mass (uniformAlloc hsum2) A =
      (Fintype.card (Allocation N p (fun i => (blockCap N p n i).card)) : Rat)⁻¹ := by
    letI : Nonempty (Allocation N p (fun i => (blockCap N p n i).card)) :=
      nonemptyOfSumCapacities N p (fun i => (blockCap N p n i).card) hsum2
    change Dist.mass (GSR.uniformDist (Allocation N p (fun i => (blockCap N p n i).card))) A =
      (Fintype.card (Allocation N p (fun i => (blockCap N p n i).card)) : Rat)⁻¹
    exact GSR.mass_uniformDist A
  have hfiber : (FiberDisintegration.fiberSet (obsAlloc (blockCap N p n) hP) A).card =
      (Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((blockCap N p n i).card)) := by
    rw [FiberDisintegration.fiberSet]
    rw [← Fintype.card_subtype]
    exact card_fiber_obsAlloc (blockCap N p n) hP A
  change Dist.mass ((GSR.uniformDist (Deck N)).map (obsAlloc (blockCap N p n) hP)) A =
    Dist.mass (uniformAlloc hsum2) A
  rw [hm, hmA, hNcard, hfiber]
  have hcard0 : (Fintype.card (Allocation N p (fun i => (blockCap N p n i).card)) : Rat) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hkeyRat : (Fintype.card (Allocation N p (fun i => (blockCap N p n i).card)) : Rat) *
      ((Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((blockCap N p n i).card)) : Rat) =
      (Nat.factorial N : Rat) := by
    exact_mod_cast key
  have hM0 : ((Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((blockCap N p n i).card)) : Rat) ≠ 0 := by
    have hMpos : ((Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((blockCap N p n i).card)) : Rat) > 0 := by
      apply Finset.prod_pos
      intro i _
      positivity
    exact ne_of_gt hMpos
  rw [← hkeyRat]
  field_simp
  push_cast
  ring

/-- **Sum-of-cards for a partition**: the per-block cards sum to `N`,
because the partition's blocks are disjoint and cover the deck. -/
theorem sum_card_isPartition {p : Nat} (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    (Finset.univ : Finset (Fin p)).sum (fun i => (P i).card) = N := by
  classical
  have hcardN : (Finset.univ : Finset (Fin N)).card = N := by simp
  have hunion : (Finset.univ : Finset (Fin N)) =
      (Finset.univ : Finset (Fin p)).biUnion P := by
    ext x
    constructor
    · intro _
      obtain ⟨i, hi⟩ := hP.1 x
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
    · intro h
      exact Finset.mem_univ x
  have hdisj : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint P := by
    intro i _ j _ hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    subst y
    exact absurd (hP.2 i j x hx hy) hij
  have hcard : (Finset.univ : Finset (Fin N)).card =
      (Finset.univ : Finset (Fin p)).sum (fun i => (P i).card) := by
    rw [hunion, Finset.card_biUnion hdisj]
  exact hcard.symm.trans hcardN

/-- **General uniform deck projection**: pushing the uniform deck law through
`obsAlloc P hP` for ANY partition `P` (not only the `blockCap` specialization) is
the uniform law over the allocation carrier — the destination-allocation target
of the redistribution theory and the reference measure for the projection TV
lower bound. -/
theorem uniformDeck_pushforward_eq_uniformAlloc_isPartition
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    (GSR.uniformDist (Deck N)).map (obsAlloc P hP) =
      uniformAlloc (sum_card_isPartition P hP) := by
  classical
  letI : Nonempty (Allocation N p (fun i => (P i).card)) :=
    Allocation.nonemptyOfPartition P hP
  ext A
  have hm : Dist.mass ((GSR.uniformDist (Deck N)).map (obsAlloc P hP)) A =
      ((FiberDisintegration.fiberSet (obsAlloc P hP) A).card : Rat) /
        (Fintype.card (Deck N) : Rat) :=
    ReversibleQuotient.uniformPushforward_mass _ A
  have hmA : Dist.mass (uniformAlloc (sum_card_isPartition P hP)) A =
      (Fintype.card (Allocation N p (fun i => (P i).card)) : Rat)⁻¹ := by
    letI : Nonempty (Allocation N p (fun i => (P i).card)) :=
      Allocation.nonemptyOfPartition P hP
    change Dist.mass (GSR.uniformDist (Allocation N p (fun i => (P i).card))) A =
      (Fintype.card (Allocation N p (fun i => (P i).card)) : Rat)⁻¹
    exact GSR.mass_uniformDist A
  have hfiber : (FiberDisintegration.fiberSet (obsAlloc P hP) A).card =
      (Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((P i).card)) := by
    rw [FiberDisintegration.fiberSet]
    rw [← Fintype.card_subtype]
    exact card_fiber_obsAlloc P hP A
  have hNcard : Fintype.card (Deck N) = Nat.factorial N := by
    rw [Fintype.card_perm]
    simp
  have hkeyRat : (Fintype.card (Allocation N p (fun i => (P i).card)) : Rat) *
      ((Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((P i).card)) : Rat) =
      (Nat.factorial N : Rat) := by
    exact_mod_cast allocation_card_mul P hP
  have hM0 : ((Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((P i).card)) : Rat) ≠ 0 := by
    have hMpos : ((Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((P i).card)) : Rat) > 0 := by
      apply Finset.prod_pos
      intro i _
      positivity
    exact ne_of_gt hMpos
  change Dist.mass ((GSR.uniformDist (Deck N)).map (obsAlloc P hP)) A =
    Dist.mass (uniformAlloc (sum_card_isPartition P hP)) A
  rw [hm, hmA, hNcard, hfiber]
  rw [← hkeyRat]
  field_simp
  push_cast
  ring

/-- **Surjectivity of `obsAlloc`**: every allocation of the target capacities
is realized by some deck — the fiber over any allocation has constant
positive cardinality `∏ i, (|P i|)!` (`card_fiber_obsAlloc`), so it cannot be
empty. This discharges the `Surjective (obsAlloc P hP)` hypothesis throughout
the redistribution theory (`redistributionShell_card_mul`,
`redistributionShell_stationary_mass`, `wStarLaw_mass_shell`, and the pre/post
reset mass lemmas), so the ideal shell law and the Fisher–Yates law are
unconditional. -/
theorem obsAlloc_surj (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    Function.Surjective (obsAlloc P hP) := by
  intro A
  have hpos : 0 < Fintype.card {d : Deck N // obsAlloc P hP d = A} := by
    rw [card_fiber_obsAlloc P hP A]
    exact Finset.prod_pos (fun i _ => Nat.factorial_pos _)
  obtain ⟨d, hd⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨d, hd⟩

end Shufflemath.FiniteDeck
