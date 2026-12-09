module

public import Shufflemath.FiniteDeck.MixedPrefixBridge
public import Shufflemath.FiniteDeck.BinaryStableSort
public import Shufflemath.FiniteDeck.TerminalCertificate
public import Shufflemath.Cost
public import Shufflemath.GSR
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

-- `physicalFixedPairKernel_is_pak` needs a local `haveI` to feed the
-- `Nonempty` instance to `GSR.uniformDist`; instance synthesis needs the
-- local instance cache, so the linter's `have` preference does not apply.
set_option linter.style.haveILetI false

open MixedOptimizer

/-!
# All-start soundness of the mixed physical protocol (finish guide §2)

`MixedPrefixBridge.mixedPhysicalList_sound` and
`mixedPhysicalList_tv_lt_of_feasible` bound the total-variation distance of the
literal mixed physical protocol from the **identity deck** `d0 = 1` only.  This
module transports the bound to **every deterministic start** `d : Deck 99`,
with no reproof of the spectral or membership machinery and no weakening of
the exact product-TV scalar:

* **Every step is an action kernel.**  `physicalPileKernel` is definitionally
  `permutationActionKernel (physicalPileNoise ...)`.  The physical fixed-pair
  exchange is the two-stage pushforward (uniform position pick, then apply the
  swap permutation to the deck); the pick does not depend on the deck, so
  `Convexity.StdSimplex.map_map` collapses it to the single action kernel of
  the swap law `physicalFixedPairKernel_is_pak`.
* **The whole list folds.**  `kernelOfCosted_cons` plus
  `BinaryStableSort.comp_pak_eq_pak_conv` fold any costed list of action
  kernels into a single action kernel of the iterated convolution noise
  (`kernelOfCosted_is_pak`, `mixedPhysicalList_is_pak`).  The noise `W` is
  never made computable and its atoms are never evaluated.
* **Exact TV transport.**  The row at an arbitrary start `d` is the
  identity-start row pushed through the deck bijection
  `deckTransRight d : p ↦ p.trans d` (`pak_row_map`).  The uniform law is
  invariant under that bijection (`GSR.map_bijective_uniformDist`), and
  `Dist.tv_map_eq_injective` makes the TV to uniform **exactly equal** at the
  two starts.

The exports are `mixedPhysicalList_sound_allStarts`,
`mixedPhysicalList_tv_lt_of_feasible_allStarts`, and the combined
shape+cost+TV certificate `mixedPhysicalList_allStart_certificate`.  The
earlier identity-start exports are preserved untouched.
-/

section TransRight

variable {N : Nat}

/-- Right translation by a deck `d`: the deck bijection `p ↦ p.trans d`, with
inverse `z ↦ z.trans d.symm`. -/
noncomputable def deckTransRight (d : Deck N) : Deck N ≃ Deck N where
  toFun := fun p => p.trans d
  invFun := fun z => z.trans d.symm
  left_inv := fun z => by
    show Equiv.trans (Equiv.trans z d) d.symm = z
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]
  right_inv := fun p => by
    show Equiv.trans (Equiv.trans p d.symm) d = p
    rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]

@[simp] theorem deckTransRight_apply (d p : Deck N) : deckTransRight d p = p.trans d := rfl

end TransRight

section PakFold

variable {N : Nat}

/-- The identity kernel is the action kernel of the zero noise: the point mass
at the identity deck. -/
theorem pak_identity :
    FiniteKernel.identity =
      permutationActionKernel (Dist.pointMass (Equiv.refl (Fin N))) := by
  funext d
  show Dist.pointMass d =
    (Convexity.StdSimplex.single (Equiv.refl (Fin N))).map (fun p => Equiv.trans p d)
  rw [Convexity.StdSimplex.map_single, Equiv.refl_trans]
  rfl

/-- **The list fold.**  Any costed list whose every step is an action kernel
executes as a single action kernel (of the iterated convolution noise).  The
empty list is the action kernel of the zero noise; the cons step composes two
action kernels through `BinaryStableSort.comp_pak_eq_pak_conv`. -/
theorem kernelOfCosted_is_pak :
    ∀ {l : List (CostedKernel (Deck N))},
      (∀ op ∈ l, ∃ W : Dist (Deck N), op.step = permutationActionKernel W) →
      ∃ W : Dist (Deck N),
        ProtocolCertificate.kernelOfCosted l = permutationActionKernel W := by
  intro l
  induction l with
  | nil =>
      intro _
      exact ⟨Dist.pointMass (Equiv.refl (Fin N)), by
        rw [ProtocolCertificate.kernelOfCosted_nil]
        exact pak_identity⟩
  | cons op ops ih =>
      intro h
      obtain ⟨W, hW⟩ := h op (List.mem_cons_self (a := op) (l := ops))
      obtain ⟨W', hW'⟩ := ih (fun op' hop' => h op' (List.mem_cons_of_mem op hop'))
      refine ⟨FiniteDeck.conv W W', ?_⟩
      rw [ProtocolCertificate.kernelOfCosted_cons, hW, hW',
        BinaryStableSort.comp_pak_eq_pak_conv]

/-- The map form of the fold: a list of step kernels indexed by any type. -/
theorem kernelOfCosted_map_is_pak {ι : Type*} (l : List ι)
    (f : ι → CostedKernel (Deck N))
    (hf : ∀ i, ∃ W : Dist (Deck N), (f i).step = permutationActionKernel W) :
    ∃ W : Dist (Deck N),
      ProtocolCertificate.kernelOfCosted (l.map f) = permutationActionKernel W := by
  induction l with
  | nil =>
      exact ⟨Dist.pointMass (Equiv.refl (Fin N)), by
        rw [List.map_nil, ProtocolCertificate.kernelOfCosted_nil]
        exact pak_identity⟩
  | cons i l ih =>
      obtain ⟨W, hW⟩ := hf i
      obtain ⟨W', hW'⟩ := ih
      refine ⟨FiniteDeck.conv W W', ?_⟩
      rw [List.map_cons, ProtocolCertificate.kernelOfCosted_cons, hW, hW',
        BinaryStableSort.comp_pak_eq_pak_conv]

end PakFold

section FixedPairPak

variable {N p : Nat}

/-- **The physical fixed-pair exchange is an action kernel.**  The uniform
position pick is deck-independent, so the two-stage pushforward (pick, then
apply the swap permutation to the current deck) is the single pushforward of
the swap law through `p ↦ p.trans d`. -/
theorem physicalFixedPairKernel_is_pak (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (i j : Fin p) (k : Nat) (hij : i ≠ j) (hki : k ≤ (P i).card) (hkj : k ≤ (P j).card) :
    ∃ W : Dist (Deck N),
      physicalFixedPairKernel P hP i j k hij hki hkj = permutationActionKernel W := by
  haveI : Nonempty (physicalPick P i k × physicalPick P j k) :=
    ⟨Classical.choice (physicalPick.nonempty P i k hki),
      Classical.choice (physicalPick.nonempty P j k hkj)⟩
  refine ⟨(GSR.uniformDist (physicalPick P i k × physicalPick P j k)).map
      (fun z => physicalSwapEquiv P hP i j k hij z), ?_⟩
  funext d
  rw [permutationActionKernel_eq_map, Convexity.StdSimplex.map_map]
  rfl

end FixedPairPak

section MixedListPak

/-- Every literal mixed exchange step is an action kernel. -/
theorem mixedPhysicalExchange_is_pak (k : Nat) (hk : k ≤ 49) :
    ∃ W : Dist (Deck 99),
      (mixedPhysicalExchange k hk).step = permutationActionKernel W := by
  have hki : k ≤ (mixedPileBlock (0 : Fin 2)).card := by
    rw [mixedPileBlock_card0]; exact hk.trans (by norm_num)
  have hkj : k ≤ (mixedPileBlock (1 : Fin 2)).card := by
    rw [mixedPileBlock_card1]; exact hk
  exact physicalFixedPairKernel_is_pak mixedPileBlock mixedPileBlock_isPartition
    (0 : Fin 2) (1 : Fin 2) k (by decide) hki hkj

/-- Every literal left riffle step is an action kernel (of the pile noise). -/
theorem mixedPhysicalLeftRiffle_is_pak :
    ∃ W : Dist (Deck 99),
      mixedPhysicalLeftRiffle.step = permutationActionKernel W :=
  ⟨physicalPileNoise 99 2 mixedTwoPileCap mixedTwoPileCap_sum (0 : Fin 2) 2 (by norm_num),
    rfl⟩

/-- Every literal right riffle step is an action kernel (of the pile noise). -/
theorem mixedPhysicalRightRiffle_is_pak :
    ∃ W : Dist (Deck 99),
      mixedPhysicalRightRiffle.step = permutationActionKernel W :=
  ⟨physicalPileNoise 99 2 mixedTwoPileCap mixedTwoPileCap_sum (1 : Fin 2) 2 (by norm_num),
    rfl⟩

/-- **The literal mixed physical protocol is a single action kernel.**  The
exchange prefix folds through the map fold, each riffle block through
`kernelOfCosted_replicate` and the convolution power, and the two blocks join
through `kernelOfCosted_append` and the one-step composition law. -/
theorem mixedPhysicalList_is_pak (c : MixedCandidate) (hk : ∀ k ∈ c.seq, k ≤ 49) :
    ∃ W : Dist (Deck 99),
      ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk) = permutationActionKernel W := by
  have hex : ∃ W : Dist (Deck 99),
      ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk) = permutationActionKernel W :=
    kernelOfCosted_map_is_pak c.seq.attach
      (fun x => mixedPhysicalExchange x.val (hk x.val x.property))
      (fun x => mixedPhysicalExchange_is_pak x.val (hk x.val x.property))
  obtain ⟨We, hWe⟩ := hex
  have hL : ∃ W : Dist (Deck 99),
      ProtocolCertificate.kernelOfCosted (List.replicate c.r mixedPhysicalLeftRiffle)
        = permutationActionKernel W := by
    refine ⟨FiniteDeck.powConv (physicalPileNoise 99 2 mixedTwoPileCap
      mixedTwoPileCap_sum (0 : Fin 2) 2 (by norm_num)) c.r, ?_⟩
    have hstep : mixedPhysicalLeftRiffle.step =
        permutationActionKernel (physicalPileNoise 99 2 mixedTwoPileCap
          mixedTwoPileCap_sum (0 : Fin 2) 2 (by norm_num)) := rfl
    rw [kernelOfCosted_replicate, hstep, BinaryStableSort.compPow_pak_eq_pak_powConv]
  obtain ⟨Wl, hWl⟩ := hL
  have hR : ∃ W : Dist (Deck 99),
      ProtocolCertificate.kernelOfCosted (List.replicate c.s mixedPhysicalRightRiffle)
        = permutationActionKernel W := by
    refine ⟨FiniteDeck.powConv (physicalPileNoise 99 2 mixedTwoPileCap
      mixedTwoPileCap_sum (1 : Fin 2) 2 (by norm_num)) c.s, ?_⟩
    have hstep : mixedPhysicalRightRiffle.step =
        permutationActionKernel (physicalPileNoise 99 2 mixedTwoPileCap
          mixedTwoPileCap_sum (1 : Fin 2) 2 (by norm_num)) := rfl
    rw [kernelOfCosted_replicate, hstep, BinaryStableSort.compPow_pak_eq_pak_powConv]
  obtain ⟨Wr, hWr⟩ := hR
  rw [mixedPhysicalList_eq_exchange_append_riffle, List.append_assoc,
    kernelOfCosted_append, kernelOfCosted_append, hWe, hWl, hWr,
    BinaryStableSort.comp_pak_eq_pak_conv, BinaryStableSort.comp_pak_eq_pak_conv]
  exact ⟨FiniteDeck.conv We (FiniteDeck.conv Wl Wr), rfl⟩

end MixedListPak

section AllStartTransport

variable {N : Nat}

/-- **The row transport.**  The row of an action kernel at an arbitrary start
deck `d` is the identity-start row pushed forward through the deck bijection
`p ↦ p.trans d`: both sides are the noise law pushed through that bijection. -/
theorem pak_row_map (W : Dist (Deck N)) (d : Deck N) :
    FiniteKernel.apply (Dist.pointMass d) (permutationActionKernel W) =
      (FiniteKernel.apply (Dist.pointMass (1 : Deck N)) (permutationActionKernel W)).map
        (deckTransRight d) := by
  simp only [FiniteKernel.apply_pointMass, permutationActionKernel_eq_map]
  rw [Convexity.StdSimplex.map_map]
  -- The two pushforward functions are definitionally equal: `deckTransRight d`
  -- unfolds to `p ↦ p.trans d`, and `(p.trans 1).trans d` reduces to
  -- `p.trans d` (the `One` instance on `Perm` is the identity equivalence).
  congr 1

end AllStartTransport

section SoundnessAllStart

/-- The row of the literal mixed physical protocol at an arbitrary start is
the identity-start row pushed through the right-translation bijection. -/
theorem mixedPhysicalList_row_map (c : MixedCandidate) (hk : ∀ k ∈ c.seq, k ≤ 49)
    (d : Deck 99) :
    FiniteKernel.apply (Dist.pointMass d)
        (ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk)) =
      (FiniteKernel.apply (Dist.pointMass (1 : Deck 99))
          (ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk))).map
        (deckTransRight d) := by
  obtain ⟨W, hW⟩ := mixedPhysicalList_is_pak c hk
  rw [hW]
  exact pak_row_map W d

/-- **All-start soundness.**  The full physical protocol — the exchange prefix
followed by `c.r` left and `c.s` right riffles — drives **every** deterministic
start deck to within `mixedCertifiedBudget c` of uniform, in exact total
variation: the start is transported by the deck relabeling `p ↦ p.trans d`,
which preserves the uniform law and the TV exactly. -/
theorem mixedPhysicalList_sound_allStarts (c : MixedCandidate)
    (hk : ∀ k ∈ c.seq, k ≤ 49)
    (hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50)
    (d : Deck 99) :
    Dist.tv
      (FiniteKernel.apply (Dist.pointMass d)
        (ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk)))
      (GSR.uniformDist (Deck 99)) ≤ mixedCertifiedBudget c := by
  have h1 : Dist.tv
      (FiniteKernel.apply (Dist.pointMass d)
        (ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk)))
      (GSR.uniformDist (Deck 99))
      = Dist.tv
      (FiniteKernel.apply (Dist.pointMass (1 : Deck 99))
        (ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk)))
      (GSR.uniformDist (Deck 99)) := by
    rw [mixedPhysicalList_row_map c hk d]
    conv_lhs =>
      rw [show GSR.uniformDist (Deck 99)
          = (GSR.uniformDist (Deck 99)).map (deckTransRight d) from
        (GSR.map_bijective_uniformDist (deckTransRight d)).symm]
    exact Dist.tv_map_eq_injective _ _ _ (Equiv.injective (deckTransRight d))
  rw [h1]
  exact mixedPhysicalList_sound c hk hlegal

/-- **All-start feasibility.**  Any candidate in the mixed optimization domain
with certified budget under `1/1000` has actual total variation under `1/1000`
on its full physical protocol list, from **every** deterministic start deck. -/
theorem mixedPhysicalList_tv_lt_of_feasible_allStarts (c : MixedCandidate)
    (hk : ∀ k ∈ c.seq, k ≤ 49) (hfeas : mixedFeasibleProd c) (d : Deck 99) :
    Dist.tv
      (FiniteKernel.apply (Dist.pointMass d)
        (ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk)))
      (GSR.uniformDist (Deck 99)) < 1 / 1000 := by
  obtain ⟨hdom, hbud⟩ := hfeas
  have hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50 := by
    intro k hkm
    have hsizes : k ∈ ([24, 25, 26] : List Nat) := seq_of_mem_mixedDomain hdom k hkm
    simp at hsizes
    omega
  exact lt_of_le_of_lt (mixedPhysicalList_sound_allStarts c hk hlegal d) hbud

/-- **The all-start production certificate pair.**  For any candidate in the
production mixed domain with certified budget below `1/1000`, and for **every**
deterministic start deck `d`, the literal mixed physical protocol drives `d`
within `1/1000` of uniform at exactly the production unit cost. -/
theorem mixedPhysicalList_allStart_certificate (c : MixedCandidate)
    (hk : ∀ k ∈ c.seq, k ≤ 49) (hfeas : mixedFeasibleProd c) (d : Deck 99) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk)))
        (GSR.uniformDist (Deck 99)) < 1 / 1000
      ∧ CostedKernel.protocolCost (mixedPhysicalList c hk) = (mixedCostProd c : Rat) :=
  ⟨mixedPhysicalList_tv_lt_of_feasible_allStarts c hk hfeas d, mixedPhysicalList_cost c hk⟩

end SoundnessAllStart

end FiniteDeck
end Shufflemath