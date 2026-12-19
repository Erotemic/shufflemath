module

public import Shufflemath.FiniteDeck.DeterministicFixedCut
public import Shufflemath.FiniteDeck.DeterministicCutCertificate
public import Shufflemath.FiniteDeck.TerminalCertificate
public import Shufflemath.FiniteDeck.ExactTV
public import Shufflemath.FiniteDeck.PileTelescope
public import Shufflemath.FiniteDeck.PhysicalProtocol
public import Shufflemath.FiniteDeck.RifflePassOptimality
public import Shufflemath.FiniteDeck.WordRiffleEuler
public import Shufflemath.Gate6K1Bridges
public import Shufflemath.GSR
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath.FiniteDeck

/-!
# The 148-riffle deterministic family protocol for `N = 99` (P1 increment)

The canonical 187-riffle protocol (`DeterministicFixedCut.deterministic99MinimalList`,
certified at `DeterministicCutCertificate.deterministic99MinimalList_cost_and_tv`)
is bounded through the *counting* telescope `pileTelescopeBound` (`choose(n,2)/a`).
That counting bound cannot certify more riffles than 187 and cannot see any
improvement. This module replaces the loose counting step with the **exact**
per-row TV scalar `rifflePassTV s t = localTVNum s (2^t) / localTVDen s (2^t)`
(the Eulerian-descent closed form, kernel-pinned at production scale below),
obtaining the exact telescope `pileTelescopeBoundExact` and the cheaper
four-phase family protocol

    (19, 18) x 4 phases, three 25-card deterministic cuts interleaved,

i.e. 148 binary riffles total, cost `76 c0 + 72 c1 + 3 cCut` (482 s at the
reference profile). The exact scalar budget

    q3 + 4 * (rifflePassTV 50 19 + rifflePassTV 49 18) < 1/1000

is kernel-checked (`family148_collision_scalar`, via the `decide`-verified
numerator pins and `norm_num`), mirroring `final_collision_scalar` of the
187-riffle certificate. Cost 147 is infeasible under this bound (planner
ledger), so 148 is the optimum of this deterministic family.
-/

/-! ## 1. Exact row equality and exact row bound -/

/-- **Exact row equality**: the `t`-pass local riffle law on an `s`-card pile has
exact TV `rifflePassTV s t` against uniform — the Eulerian-descent closed form,
replacing the counting bound `choose(s,2)/2^t` of `localPull_tv`. -/
theorem localPull_tv_eq_rifflePassTV (s t : Nat) (hs : 0 < s) :
    Dist.tv (localPull s (2 ^ t) (by positivity)) (GSR.uniformDist (Equiv.Perm (Fin s))) =
      rifflePassTV s t := by
  unfold localPull
  simp [hs]
  unfold BinaryStableSort.pullLaw
  rw [perm_inverse_tv]
  rw [← powConv_singleRiffleLaw_eq_gsrPermutationLaw s hs t]
  exact (rifflePassTV_eq_tv s hs t).symm

/-- **Exact per-pile row bound**: the physical per-pile row at `2^t` labels is
within the exact pass TV `rifflePassTV (n i) (t i)` of the ideal row. -/
theorem physicalPileKernel_tv_le_rifflePassTV (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (t : Fin p → Nat) (i : Fin p) (hs : 0 < n i) (d : Deck N) :
    Dist.tv ((physicalPileKernel N p n hsum i (2 ^ t i) (by positivity)) d)
        ((pileIdealKernel N p n hsum i) d) ≤ rifflePassTV (n i) (t i) := by
  unfold physicalPileKernel pileIdealKernel
  rw [permutationActionKernel_eq_map, permutationActionKernel_eq_map]
  have h1 : Dist.tv
      (Convexity.StdSimplex.map (fun p => Equiv.trans p d)
        (physicalPileNoise N p n hsum i (2 ^ t i) (by positivity)))
      (Convexity.StdSimplex.map (fun p => Equiv.trans p d) (pileIdealNoise N p n hsum i))
      ≤ (physicalPileNoise N p n hsum i (2 ^ t i) (by positivity)).tv
        (pileIdealNoise N p n hsum i) :=
    Dist.tv_map_contraction _ _ _
  have hinj : Function.Injective (fun q => embedOneDeck N p n hsum i q) := by
    intro σ1 σ2 h
    exact embedOneDeck_injective_perm N p n hsum i σ1 σ2 h
  have h2 : (physicalPileNoise N p n hsum i (2 ^ t i) (by positivity)).tv
      (pileIdealNoise N p n hsum i) ≤ rifflePassTV (n i) (t i) := by
    show Dist.tv
        ((localPull (n i) (2 ^ t i) (by positivity)).map
          (fun q => embedOneDeck N p n hsum i q))
        ((GSR.uniformDist (Equiv.Perm (Fin (n i)))).map
          (fun q => embedOneDeck N p n hsum i q)) ≤ _
    rw [Dist.tv_map_eq_injective _ _ _ hinj]
    exact (localPull_tv_eq_rifflePassTV (n i) (t i) hs).le
  exact le_trans h1 h2

/-! ## 2. The exact telescope -/

/-- **Exact pile telescope bound**: the sum of the exact per-pile pass TVs
`rifflePassTV (n i) (t i)`, replacing the counting bound `choose(n i, 2) / 2^(t i)`. -/
def pileTelescopeBoundExact (p : Nat) (n : Fin p → Nat) (t : Fin p → Nat) : Rat :=
  ((List.finRange p).map (fun i => rifflePassTV (n i) (t i))).sum

/-- **Fin-2 evaluation of the exact telescope**: `pileTelescopeBoundExact 2 n t`
equals `rifflePassTV (n 0) (t 0) + (rifflePassTV (n 1) (t 1) + 0)` (the trailing
`+ 0` is the `List.sum`/`foldr` residue; `add_zero` removes it). Proved by
structural `rfl` with `n`, `t` **opaque**, so the kernel reduces `finRange 2`,
`map` and `sum` without ever unfolding the `rifflePassTV`/`localTVNum` closed
forms — whose `Finset`-sum reduction over `Nat.choose (2^t + n - 1 - ·) n` and
`2^(t·n)` is far beyond kernel budget (every route that whnf's them inline
deterministically times out). -/
theorem pileTelescopeBoundExact_finTwo (n t : Fin 2 → Nat) :
    pileTelescopeBoundExact 2 n t =
      rifflePassTV (n 0) (t 0) + (rifflePassTV (n 1) (t 1) + 0) := rfl

/-- **Physical telescope bound, exact form**: with `a_i = 2 ^ t_i`, the physical
protocol is within `∑ i, rifflePassTV (n i) (t i)` of the ideal p-pile protocol. -/
theorem physicalPileProtocol_tv_le_telescopeBoundExact_powerTwo (N p : Nat)
    (n : Fin p → Nat) (hsum : (∑ k, n k) = N) (t : Fin p → Nat) (hn : ∀ i, 0 < n i)
    (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ
        (physicalPileProtocol N p n hsum (fun i => 2 ^ t i) (fun i => by positivity)))
      (FiniteKernel.apply μ (pileIdealProtocol N p n hsum))
      ≤ pileTelescopeBoundExact p n t :=
  pileTelescope_list (List.finRange p)
    (fun i => physicalPileKernel N p n hsum i (2 ^ t i) (by positivity))
    (fun i => pileIdealKernel N p n hsum i)
    (fun i => rifflePassTV (n i) (t i))
    (fun i d => physicalPileKernel_tv_le_rifflePassTV N p n hsum t i (hn i) d)
    μ

/-! ## 3. The 148-riffle family protocol -/

/-- The per-phase binary-riffle counts of the 148-riffle family protocol:
19 left riffles, 18 right riffles, four identical phases. -/
def family99PhaseCounts : Fin 2 → Nat := fun i => if i.val = 0 then 19 else 18

theorem twoPileCap99_pos : ∀ i : Fin 2, 0 < twoPileCap99 i := by decide

/-- The 148-riffle four-phase deterministic fixed-cut family protocol:
phase `(19, 18)`, cut `25`, phase, cut, phase, cut, phase `(19, 18)`. -/
noncomputable def deterministic99Family148List (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i)
    (cCut : Rat) (hCut : 0 ≤ cCut) : List (CostedKernel (Deck 99)) :=
  let cut : CostedKernel (Deck 99) :=
    ⟨deterministicFixedCutKernel99 25 (by decide) (by decide), cCut, hCut⟩
  physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum family99PhaseCounts c hc ++ [cut] ++
    physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum family99PhaseCounts c hc ++ [cut] ++
      physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum family99PhaseCounts c hc ++ [cut] ++
        physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum family99PhaseCounts c hc

theorem deterministic99Family148List_spec (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i)
    (cCut : Rat) (hCut : 0 ≤ cCut) :
    deterministic99Family148List c hc cCut hCut =
      physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum family99PhaseCounts c hc ++
        [(⟨deterministicFixedCutKernel99 25 (by decide) (by decide), cCut, hCut⟩ :
          CostedKernel (Deck 99))] ++
      physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum family99PhaseCounts c hc ++
        [(⟨deterministicFixedCutKernel99 25 (by decide) (by decide), cCut, hCut⟩ :
          CostedKernel (Deck 99))] ++
      physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum family99PhaseCounts c hc ++
        [(⟨deterministicFixedCutKernel99 25 (by decide) (by decide), cCut, hCut⟩ :
          CostedKernel (Deck 99))] ++
      physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum family99PhaseCounts c hc := by
  show deterministic99Family148List c hc cCut hCut = _
  rfl

/-- The cost of the 148-riffle family protocol: `76 * c 0 + 72 * c 1 + 3 * cCut`. -/
theorem deterministic99Family148List_cost (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i)
    (cCut : Rat) (hCut : 0 ≤ cCut) :
    CostedKernel.protocolCost (deterministic99Family148List c hc cCut hCut) =
      76 * c 0 + 72 * c 1 + 3 * cCut := by
  unfold deterministic99Family148List
  rw [CostedKernel.protocolCost_append, CostedKernel.protocolCost_append,
    CostedKernel.protocolCost_append, CostedKernel.protocolCost_append,
    CostedKernel.protocolCost_append, CostedKernel.protocolCost_append]
  simp only [phase_list_cost]
  simp only [CostedKernel.protocolCost, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  simp [family99PhaseCounts]
  ring

theorem deterministic99Family148List_kernel_eq (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i)
    (cCut : Rat) (hCut : 0 ≤ cCut) :
    ProtocolCertificate.kernelOfCosted (deterministic99Family148List c hc cCut hCut) =
      compList [physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum
          (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity),
        deterministicFixedCutKernel99 25 (by decide) (by decide),
        physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum
          (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity),
        deterministicFixedCutKernel99 25 (by decide) (by decide),
        physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum
          (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity),
        deterministicFixedCutKernel99 25 (by decide) (by decide),
        physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum
          (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity)] := by
  rw [deterministic99Family148List_spec]
  simp [kernelOfCosted_append, physicalRiffleList_execution]

/-! ## 4. The physical-vs-ideal descent -/

/-- **Physical-vs-ideal TV bound for the 148-riffle family protocol** — the
exact-telescope leg. For every start law `μ`, the actual physical family list's
kernel lands within `4 * pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts`
total variation of the ideal-composition kernel (four `(19, 18)` phases
interleaved with the same three deterministic cuts). The bound is the per-phase
**exact** pass-TV telescope `pileTelescopeBoundExact`, composed through cut
invariance (cuts are injective permutations, so TV is preserved across each cut)
and the Dobrushin contraction of the ideal phase. The ideal-side residual (q3)
is added in `deterministic99Family148_cost_and_tv`. -/
theorem deterministic99Family148_physical_vs_ideal_tv_le (c : Fin 2 → Rat)
    (hc : ∀ i, 0 ≤ c i) (cCut : Rat) (hCut : 0 ≤ cCut) (μ : Dist (Deck 99)) :
    Dist.tv (FiniteKernel.apply μ
      (ProtocolCertificate.kernelOfCosted (deterministic99Family148List c hc cCut hCut)))
      (FiniteKernel.apply μ
        (compList [pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
          deterministicFixedCutKernel99 25 (by decide) (by decide),
          pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
          deterministicFixedCutKernel99 25 (by decide) (by decide),
          pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
          deterministicFixedCutKernel99 25 (by decide) (by decide),
          pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum]))
      ≤ 4 * pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts := by
  rw [deterministic99Family148List_kernel_eq]
  simp only [apply_compList]
  simp only [compList_nil, FiniteKernel.apply_id_left]
  -- cuts are injective deterministic kernels: TV is preserved across each cut
  have hcut : ∀ (m n : Dist (Deck 99)),
      Dist.tv (FiniteKernel.apply m (deterministicFixedCutKernel99 25 (by decide) (by decide)))
          (FiniteKernel.apply n (deterministicFixedCutKernel99 25 (by decide) (by decide)))
        = Dist.tv m n := by
    intro m n
    simp only [deterministicFixedCutKernel99, deterministicCutKernel]
    rw [FiniteKernel.apply_deterministic_eq_map, FiniteKernel.apply_deterministic_eq_map]
    exact Dist.tv_map_eq_injective m n
      (fixedCutDeck (by norm_num) (by decide) (by decide))
      (fixedCutDeck_injective (by norm_num) (by decide) (by decide))
  -- one phase step: triangle + exact row telescope + Dobrushin contraction
  have hphase : ∀ (m n : Dist (Deck 99)),
      Dist.tv (FiniteKernel.apply m (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum
          (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity)))
        (FiniteKernel.apply n (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
      ≤ pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + Dist.tv m n := by
    intro m n
    have htri := Dist.tv_triangle
      (FiniteKernel.apply m (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum
        (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity)))
      (FiniteKernel.apply m (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
      (FiniteKernel.apply n (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
    have hrow := physicalPileProtocol_tv_le_telescopeBoundExact_powerTwo
      99 2 twoPileCap99 twoPileCap99_sum family99PhaseCounts twoPileCap99_pos m
    have hcon : Dist.tv
        (FiniteKernel.apply m (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
        (FiniteKernel.apply n (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
        ≤ Dist.tv m n := by
      have h := Dobrushin.dobrushin_contraction
        (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum) m n
      have h1 : Dobrushin.dobrushinCoeff
          (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum) ≤ 1 :=
        Dobrushin.dobrushinCoeff_le_one _
      have h2 : 0 ≤ Dist.tv m n := Dist.tv_nonneg _ _
      calc Dist.tv (FiniteKernel.apply m (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (FiniteKernel.apply n (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
          ≤ Dobrushin.dobrushinCoeff (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum) * Dist.tv m n := h
        _ ≤ 1 * Dist.tv m n := by
          apply mul_le_mul_of_nonneg_right h1 h2
        _ = Dist.tv m n := by ring
    exact le_trans htri (add_le_add hrow hcon)
  -- descent: peel the four phases; cuts by invariance, phases by the exact row step
  have htotal : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) ≤ pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) := hphase _ _
  have hstep6 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) = Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) := hcut _ _
  have hstep5 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) ≤ pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) := hphase _ _
  have hstep4 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) = Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) := hcut _ _
  have hstep3 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) ≤ pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) := hphase _ _
  have hstep2 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) = Dist.tv (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) := hcut _ _
  have hstep1 : Dist.tv (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) ≤ pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + Dist.tv μ μ := hphase _ _
  calc Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
      ≤ pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) := htotal
    _ = pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) := by rw [hstep6]
    _ ≤ pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + (pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide)))) := add_le_add_right hstep5 _
    _ = pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + (pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))) := by rw [hstep4]
    _ ≤ pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + (pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + (pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))))) := add_le_add_right (add_le_add_right hstep3 _) _
    _ = pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + (pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + (pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + Dist.tv (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ family99PhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)))) := by rw [hstep2]
    _ ≤ pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + (pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + (pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + (pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + Dist.tv μ μ))) := add_le_add_right (add_le_add_right (add_le_add_right hstep1 _) _) _
    _ = 4 * pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts := by rw [Dist.tv_self]; ring

/-! ## 5. Kernel-checked exact scalar budget -/

theorem localTVNum_50_524288 : localTVNum 50 (2 ^ 19) = 45903017756739669021042604956465580604059623365796529764737083270312937908409092544463385099670795423853595887131454265753749108672409538694226180742532341312998112691152768466149485731105643118938487041344708024324569569866279937993849786753984754066051493365094422882138583807518179312741314473064196450841806241294044985674835165184000000000000 := by
  simp only [localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem localTVDen_50_524288 : localTVDen 50 (2 ^ 19) = 578896266841177424931689706911760262840509732498886132776867946774706605686622882752594356852154466824943810867759387886114252125401091255714107420396719650736684668710823195397160575286065830756768058234800888094271050242105962486608843037471730003963972548065426423853424997116473629052094653858039534107689307587237578372196515736190976000000000000 := by
  rfl

theorem localTVNum_49_262144 : localTVNum 49 (2 ^ 18) = 5856814490112799708512713199981505349272313213328318195493949915193677153907398169662747833993209933583831125942186848910115880344500656738033595523332732398531425334453245560870606625239833978643217934468830242518620709211993244544637731157852610249187853955437346365389894979088554054780200909144360640224620141457965056000 := by
  simp only [localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem localTVDen_49_262144 : localTVDen 49 (2 ^ 18) = 39227536884559552970628634003120707834945757711237155423982671550454549820308354428222171365425181601467182639124844730808373087589113968568520775785033706106917890512325119753078679928265289276218423996500840758541837384608161609008469014518784729605720622382807257769479793770472672463033455101405598023300870486097920000000000 := by
  rfl

/-- **Exact scalar budget**: `q3 + 4 * (d50(19) + d49(18)) < 1/1000` — the
kernel-checked budget closing the family protocol's TV leg. -/
theorem family148_collision_scalar :
    4 * pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts + q3 < (1 : Rat) / 1000 := by
  have h : pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts =
      rifflePassTV 50 19 + rifflePassTV 49 18 := by
    rw [pileTelescopeBoundExact_finTwo]
    have c0 : twoPileCap99 (0 : Fin 2) = 50 := rfl
    have c1 : twoPileCap99 (1 : Fin 2) = 49 := rfl
    have g0 : family99PhaseCounts (0 : Fin 2) = 19 := rfl
    have g1 : family99PhaseCounts (1 : Fin 2) = 18 := rfl
    rw [c0, c1, g0, g1, add_zero]
  rw [h]
  simp only [rifflePassTV]
  rw [localTVNum_50_524288, localTVDen_50_524288, localTVNum_49_262144,
    localTVDen_49_262144]
  norm_num [Shufflemath.q3]

/-! ## 6. The export -/

theorem deterministic99Family148_cost_and_tv (d : Deck 99) (c : Fin 2 → Rat)
    (hc : ∀ i, 0 ≤ c i) (cCut : Rat) (hCut : 0 ≤ cCut) :
    CostedKernel.protocolCost (deterministic99Family148List c hc cCut hCut) =
      76 * c 0 + 72 * c 1 + 3 * cCut ∧
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (ProtocolCertificate.kernelOfCosted (deterministic99Family148List c hc cCut hCut)))
      (GSR.uniformDist (Deck 99)) < 1 / 1000 := by
  constructor
  · exact deterministic99Family148List_cost c hc cCut hCut
  · have hphys := deterministic99Family148_physical_vs_ideal_tv_le c hc cCut hCut
      (Dist.pointMass d)
    have hideal := deterministic99IdealList_tv_le_q3 d
    exact lt_of_le_of_lt (le_trans (Dist.tv_triangle _ _ _) (add_le_add hphys hideal))
      family148_collision_scalar

end Shufflemath.FiniteDeck