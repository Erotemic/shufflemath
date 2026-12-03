module

public import Shufflemath.FiniteDeck.TerminalCertificate
public import Shufflemath.FiniteDeck.PositionSwapCommute
public import Shufflemath.FiniteDeck.MixingBound

@[expose] public section

/-!
# Six-card, three-pile physical costed witness (guide §2)

The finite non-Commander physical certificate: `N=6`, three piles of two,
80 sampled position transpositions (including same-position no-ops) followed by
14 physical binary riffles per pile. The bound `5 * (8/9)^80 + 3/(2^14) < 1/1000`
is unconditional in the start law `μ`, hence also for every deterministic start.
-/

namespace Shufflemath
namespace FiniteDeck

/-- The six-card capacity vector: three piles of two. -/
def sixCardN : Fin 3 → Nat := fun _ => 2

theorem sixCardN_sum : (∑ i : Fin 3, sixCardN i) = 6 := by
  simp [sixCardN]

/-- The six-card terminal costed kernel list: 80 position swaps then
14 physical binary riffles per pile. -/
noncomputable def sixCardList (c : Fin 3 → Rat) (hc : ∀ i, 0 ≤ c i)
    (c_swap : Rat) (hswap : 0 ≤ c_swap) : List (CostedKernel (Deck 6)) :=
  List.replicate 80 ⟨positionSwapKernel (N := 6) (by decide : 0 < 6), c_swap, hswap⟩ ++
    physicalRiffleList 6 3 sixCardN sixCardN_sum (fun _ => 14) c hc

/-- K first, then `m` copies of K is `compPow K (m+1)`. -/
theorem comp_compPow' (K : FiniteKernel (Deck 6) (Deck 6)) (m : Nat) :
    FiniteKernel.comp K (FiniteKernel.compPow K m) = FiniteKernel.compPow K (m + 1) := by
  induction m with
  | zero => simp [FiniteKernel.compPow_succ]
  | succ m ih =>
    show FiniteKernel.comp K (FiniteKernel.compPow K (m + 1)) =
      FiniteKernel.compPow K (m + 2)
    rw [FiniteKernel.compPow_succ]
    rw [← FiniteKernel.comp_assoc]
    rw [ih]
    rfl

/-- `compList` of a replicate is the `compPow` (local restatement). -/
theorem compList_replicate' (K : FiniteKernel (Deck 6) (Deck 6)) (m : Nat) :
    compList (List.replicate m K) = FiniteKernel.compPow K m := by
  induction m with
  | zero => simp [compList]
  | succ m ih =>
    show compList (List.replicate (m + 1) K) = FiniteKernel.compPow K (m + 1)
    rw [List.replicate_succ, compList_cons, ih]
    exact comp_compPow' K m

/-- The cost of the six-card list: `80 * c_swap + 14 * (c 0 + c 1 + c 2)`. -/
theorem sixCardList_cost (c : Fin 3 → Rat) (hc : ∀ i, 0 ≤ c i)
    (c_swap : Rat) (hswap : 0 ≤ c_swap) :
    CostedKernel.protocolCost (sixCardList c hc c_swap hswap) =
      80 * c_swap + 14 * (c ⟨0, by omega⟩ + c ⟨1, by omega⟩ + c ⟨2, by omega⟩) := by
  unfold sixCardList
  rw [CostedKernel.protocolCost_append, physicalRiffleList_cost]
  simp only [CostedKernel.protocolCost, List.map_replicate, List.sum_replicate]
  have hfin : (List.finRange 3 : List (Fin 3)) = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by
    decide
  have h2 : ((List.finRange 3).map (fun i => (↑(14 : ℕ) : Rat) * c i)).sum =
      14 * (c ⟨0, by omega⟩ + c ⟨1, by omega⟩ + c ⟨2, by omega⟩) := by
    rw [hfin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  rw [h2]
  rfl

set_option maxHeartbeats 800000 in
/-- The full six-card TV certificate: for every start law `μ`, the six-card
protocol is within `5 * (8/9)^80 + 3/(2^14)` of the uniform deck law. -/
theorem sixCard_costed_witness (c : Fin 3 → Rat) (hc : ∀ i, 0 ≤ c i)
    (c_swap : Rat) (hswap : 0 ≤ c_swap) (μ : Dist (Deck 6)) :
    Dist.tv (FiniteKernel.apply μ (ProtocolCertificate.kernelOfCosted
        (sixCardList c hc c_swap hswap)))
      (GSR.uniformDist (Deck 6)) ≤ 5 * ((8 / 9 : Rat) ^ 80) + 3 / (2 ^ 14 : Rat) := by
  -- kernel of the full list
  have hcomp := kernelOfCosted_append (pre := List.replicate 80
      ⟨positionSwapKernel (N := 6) (by decide : 0 < 6), c_swap, hswap⟩)
    (post := physicalRiffleList 6 3 sixCardN sixCardN_sum (fun _ => 14) c hc)
  have hkernel_pre : ProtocolCertificate.kernelOfCosted (List.replicate 80
      ⟨positionSwapKernel (N := 6) (by decide : 0 < 6), c_swap, hswap⟩) =
      FiniteKernel.compPow (positionSwapKernel (N := 6) (by decide : 0 < 6)) 80 := by
    unfold ProtocolCertificate.kernelOfCosted
    rw [List.map_replicate]
    exact compList_replicate' _ _
  have hkernel_post : ProtocolCertificate.kernelOfCosted
      (physicalRiffleList 6 3 sixCardN sixCardN_sum (fun _ => 14) c hc) =
      physicalPileProtocol 6 3 sixCardN sixCardN_sum (fun _ => 2 ^ 14) (fun _ => by positivity) :=
    physicalRiffleList_execution 6 3 sixCardN sixCardN_sum (fun _ => 14) c hc
  have hfull : ProtocolCertificate.kernelOfCosted (sixCardList c hc c_swap hswap) =
      FiniteKernel.comp (FiniteKernel.compPow (positionSwapKernel (N := 6) (by decide : 0 < 6)) 80)
        (physicalPileProtocol 6 3 sixCardN sixCardN_sum (fun _ => 2 ^ 14) (fun _ => by positivity)) := by
    unfold sixCardList
    rw [hcomp, hkernel_pre, hkernel_post]
  have hlaw : FiniteKernel.apply μ (ProtocolCertificate.kernelOfCosted
        (sixCardList c hc c_swap hswap)) =
      FiniteKernel.apply (FiniteKernel.apply μ (FiniteKernel.compPow (positionSwapKernel (N := 6)
          (by decide : 0 < 6)) 80))
        (physicalPileProtocol 6 3 sixCardN sixCardN_sum (fun _ => 2 ^ 14) (fun _ => by positivity)) := by
    rw [hfull]
    exact (FiniteKernel.apply_comp μ _ _).symm
  rw [hlaw]
  -- section-1 terminal bound applied to the prefix law
  have hTV := physicalPileProtocol_tv_le_telescopeBound_add_marginal 6 3 sixCardN sixCardN_sum
    (fun _ => 14)
    (FiniteKernel.apply μ (FiniteKernel.compPow (positionSwapKernel (N := 6) (by decide : 0 < 6)) 80))
  -- telescope at t=14, capacities 2: choose(2,2)/2^14 * 3 = 3/2^14
  have htele : pileTelescopeBound 3 sixCardN (fun _ => 2 ^ 14) = 3 / (2 ^ 14 : Rat) := by
    unfold pileTelescopeBound
    simp [sixCardN]
    ring
  -- the marginal term
  have hmarg : FiberDisintegration.marginalLaw (obsAlloc (blockCap 6 3 sixCardN)
        (blockIsPartition 6 3 sixCardN sixCardN_sum)) =
        uniformAlloc (sum_card_isPartition (blockCap 6 3 sixCardN)
          (blockIsPartition 6 3 sixCardN sixCardN_sum)) := by
    have hu : (GSR.uniformDist (Deck 6)).map (obsAlloc (blockCap 6 3 sixCardN)
        (blockIsPartition 6 3 sixCardN sixCardN_sum)) =
        FiberDisintegration.marginalLaw (obsAlloc (blockCap 6 3 sixCardN)
          (blockIsPartition 6 3 sixCardN sixCardN_sum)) := by
      ext A
      change Dist.mass ((GSR.uniformDist (Deck 6)).map (obsAlloc (blockCap 6 3 sixCardN)
          (blockIsPartition 6 3 sixCardN sixCardN_sum))) A =
        Dist.mass (FiberDisintegration.marginalLaw (obsAlloc (blockCap 6 3 sixCardN)
          (blockIsPartition 6 3 sixCardN sixCardN_sum))) A
      rw [ReversibleQuotient.uniformPushforward_mass, FiberDisintegration.marginalLaw_mass]
    rw [← hu]
    exact uniformDeck_pushforward_eq_uniformAlloc_isPartition (blockCap 6 3 sixCardN)
      (blockIsPartition 6 3 sixCardN sixCardN_sum)
  have hmarginal : Dist.tv ((FiniteKernel.apply μ (FiniteKernel.compPow (positionSwapKernel (N := 6)
        (by decide : 0 < 6)) 80)).map (obsAlloc (blockCap 6 3 sixCardN)
        (blockIsPartition 6 3 sixCardN sixCardN_sum)))
      (FiberDisintegration.marginalLaw (obsAlloc (blockCap 6 3 sixCardN)
        (blockIsPartition 6 3 sixCardN sixCardN_sum)))
      ≤ 5 * ((8 / 9 : Rat) ^ 80) := by
    rw [hmarg]
    have hpre : (FiniteKernel.apply μ (FiniteKernel.compPow (positionSwapKernel (N := 6)
        (by decide : 0 < 6)) 80)).map (obsAlloc (blockCap 6 3 sixCardN)
        (blockIsPartition 6 3 sixCardN sixCardN_sum)) =
        FiniteKernel.run (swapKernel (N := 6) (by decide : 0 < 6)) 80
          (μ.map (obsAlloc (blockCap 6 3 sixCardN) (blockIsPartition 6 3 sixCardN sixCardN_sum))) := by
      rw [← FiniteKernel.run_compPow]
      exact positionSwapKernel_obsAlloc_run_eq (N := 6) (by decide : 0 < 6) _ _ 80 μ
    rw [hpre]
    have hbound := swapKernel_tv_run_le_min_ofAlloc (N := 6) (by decide : 0 < 6)
      (blockCap 6 3 sixCardN) (blockIsPartition 6 3 sixCardN sixCardN_sum) 80
      (μ.map (obsAlloc (blockCap 6 3 sixCardN) (blockIsPartition 6 3 sixCardN sixCardN_sum)))
    have hmin : min 1 (((6 - 1 : Nat) : Rat) * (1 - 4 / (6 : Rat) ^ 2) ^ 80) ≤ 5 * ((8 / 9 : Rat) ^ 80) := by
      have h : ((6 - 1 : Nat) : Rat) * (1 - 4 / (6 : Rat) ^ 2) ^ 80 = 5 * ((8 / 9 : Rat) ^ 80) := by
        norm_num
      rw [h]
      exact min_le_right _ _
    exact hbound.trans hmin
  -- combine
  calc Dist.tv (FiniteKernel.apply (FiniteKernel.apply μ (FiniteKernel.compPow (positionSwapKernel (N := 6)
          (by decide : 0 < 6)) 80))
        (physicalPileProtocol 6 3 sixCardN sixCardN_sum (fun _ => 2 ^ 14) (fun _ => by positivity)))
        (GSR.uniformDist (Deck 6))
        ≤ pileTelescopeBound 3 sixCardN (fun _ => 2 ^ 14) +
            Dist.tv ((FiniteKernel.apply μ (FiniteKernel.compPow (positionSwapKernel (N := 6)
              (by decide : 0 < 6)) 80)).map (obsAlloc (blockCap 6 3 sixCardN)
              (blockIsPartition 6 3 sixCardN sixCardN_sum)))
              (FiberDisintegration.marginalLaw (obsAlloc (blockCap 6 3 sixCardN)
                (blockIsPartition 6 3 sixCardN sixCardN_sum))) := hTV
    _ = 3 / (2 ^ 14 : Rat) +
          Dist.tv ((FiniteKernel.apply μ (FiniteKernel.compPow (positionSwapKernel (N := 6)
            (by decide : 0 < 6)) 80)).map (obsAlloc (blockCap 6 3 sixCardN)
            (blockIsPartition 6 3 sixCardN sixCardN_sum)))
              (FiberDisintegration.marginalLaw (obsAlloc (blockCap 6 3 sixCardN)
                (blockIsPartition 6 3 sixCardN sixCardN_sum))) := by rw [htele]
    _ ≤ 5 * ((8 / 9 : Rat) ^ 80) + 3 / (2 ^ 14 : Rat) := by
      calc 3 / (2 ^ 14 : Rat) + Dist.tv ((FiniteKernel.apply μ (FiniteKernel.compPow (positionSwapKernel (N := 6)
              (by decide : 0 < 6)) 80)).map (obsAlloc (blockCap 6 3 sixCardN)
              (blockIsPartition 6 3 sixCardN sixCardN_sum)))
              (FiberDisintegration.marginalLaw (obsAlloc (blockCap 6 3 sixCardN)
                (blockIsPartition 6 3 sixCardN sixCardN_sum)))
            = Dist.tv ((FiniteKernel.apply μ (FiniteKernel.compPow (positionSwapKernel (N := 6)
              (by decide : 0 < 6)) 80)).map (obsAlloc (blockCap 6 3 sixCardN)
              (blockIsPartition 6 3 sixCardN sixCardN_sum)))
              (FiberDisintegration.marginalLaw (obsAlloc (blockCap 6 3 sixCardN)
                (blockIsPartition 6 3 sixCardN sixCardN_sum))) + 3 / (2 ^ 14 : Rat) := by ring
          _ ≤ 5 * ((8 / 9 : Rat) ^ 80) + 3 / (2 ^ 14 : Rat) := add_le_add_left hmarginal (3 / (2 ^ 14 : Rat))

/-- The scalar bound: `5 * (8/9)^80 + 3/(2^14) < 1/1000`. -/
theorem sixCard_scalar_bound :
    5 * ((8 / 9 : Rat) ^ 80) + 3 / (2 ^ 14 : Rat) < 1 / 1000 := by
  native_decide

/-- The six-card certificate: the TV is at most the scalar bound, hence below
`1/1000` for every start law. -/
theorem sixCard_below_thousandth (c : Fin 3 → Rat) (hc : ∀ i, 0 ≤ c i)
    (c_swap : Rat) (hswap : 0 ≤ c_swap) (μ : Dist (Deck 6)) :
    Dist.tv (FiniteKernel.apply μ (ProtocolCertificate.kernelOfCosted
        (sixCardList c hc c_swap hswap)))
      (GSR.uniformDist (Deck 6)) < 1 / 1000 := by
  exact (sixCard_costed_witness c hc c_swap hswap μ).trans_lt sixCard_scalar_bound

end Shufflemath.FiniteDeck
