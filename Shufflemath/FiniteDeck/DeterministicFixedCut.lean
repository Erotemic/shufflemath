module

public import Shufflemath.Cost
public import Shufflemath.FiniteDeck.CostCertificate
public import Shufflemath.FiniteDeck.Redistribution
public import Shufflemath.FiniteDeck.PhysicalProtocol
public import Shufflemath.GSR
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath.FiniteDeck

/-!
# Deterministic fixed-size cut/resplit (R1)

The R1 spec (`docs/planning/proof-strategies/2026-11-28-B-operational-shuffles-dealing-and-mixing.md`
§5) fixes the deterministic cross-pile operation: **not** a random subset oracle, but a
fixed position permutation swapping the fixed contiguous `k`-position blocks
`[m − k, m)` ↔ `[m, m + k)` across a two-pile split, with everything else fixed. The
concrete 99-card protocol is a **four-phase schedule** of local finite kernels separated
by three deterministic cuts, with the per-phase collision budget `1225/2^rL + 1176/2^rR`
and the ideal residual `q3` (the three-round constant of Gate 6).

This module lands, kernel- and arithmetic-side, what is concretely available in the repo:

* the ordered-deck execution map `fixedCutDeck` (a pure bijection on decks, `twoPileSwap`
  composed through each deck) and its exact laws: involution on decks, law-level involution,
  injectivity, uniform-law preservation, and TV invariance (a deterministic permutation
  injects no entropy);
* the concrete 99-card specialization `deterministicFixedCutKernel99`;
* the **costed four-phase protocol**: the two documented schedules (the minimal 187-riffle
  schedule `[(24,23),(24,23),(24,23),(23,23)]` and the uniform 188-riffle schedule
  `[(24,23),(24,23),(24,23),(24,23)]`) with exact-budget arithmetic
  (`fourPhaseCutBudget … < 1/1000`) and the explicit cost export
  (`3 * c_cut + 187 * c_riffle`).

The `q`-phase general statement (arbitrary cut sizes, pile pairs, arbitrary start decks)
and the ideal reset/cut law `U D_i H = Q_i U` are **not** fabricated here — that is the
genuinely missing Lean work (see docs/agent_handoff.md). The arithmetic layer below is
independent of that theorem and is a usable certificate for the protocol's budget.
-/

/-! ## 1. The ordered-deck deterministic fixed-size cut -/

/-- The deterministic fixed-size cut as an ordered-deck map: the deck obtained by
    applying the two-pile block-swap permutation to the deck. This is the exact
    `D_k` of the R1 spec (§5) — a fixed position permutation, not a random subset. -/
noncomputable def fixedCutDeck {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Deck N → Deck N :=
  fun d => (twoPileSwap N m k hm hk0 hk1).trans d

/-- The swap permutation is an involution, so it is also its own symm. -/
theorem twoPileSwap_trans_self {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    (twoPileSwap N m k hm hk0 hk1).trans (twoPileSwap N m k hm hk0 hk1) = Equiv.refl _ := by
  have hst : (twoPileSwap N m k hm hk0 hk1).symm = twoPileSwap N m k hm hk0 hk1 := by
    apply Equiv.ext
    intro v
    exact twoPileSwap_symm_eq N m k hm hk0 hk1 v
  have h1 : (twoPileSwap N m k hm hk0 hk1).trans (twoPileSwap N m k hm hk0 hk1).symm =
      Equiv.refl _ := Equiv.self_trans_symm _
  rw [hst] at h1
  exact h1

/-- **The deterministic cut is an involution on ordered decks** — executing the fixed
    block-swap twice restores the deck. This is the exact ordered-deck behavior of the cut;
    `twoPileSwap` itself stays deck-independent, so the involution does not depend on any
    start deck. -/
theorem fixedCutDeck_involutive {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (d : Deck N) :
    fixedCutDeck hm hk0 hk1 (fixedCutDeck hm hk0 hk1 d) = d := by
  unfold fixedCutDeck
  rw [← Equiv.trans_assoc, twoPileSwap_trans_self hm hk0 hk1, Equiv.refl_trans]

/-- The cut is injective on decks (composition with a bijection on decks). -/
theorem fixedCutDeck_injective {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Function.Injective (fixedCutDeck hm hk0 hk1) := by
  intro d1 d2 h
  unfold fixedCutDeck at h
  have h1 : (twoPileSwap N m k hm hk0 hk1).symm.trans
      ((twoPileSwap N m k hm hk0 hk1).trans d1) = d1 := by
    calc (twoPileSwap N m k hm hk0 hk1).symm.trans
            ((twoPileSwap N m k hm hk0 hk1).trans d1)
        = ((twoPileSwap N m k hm hk0 hk1).symm.trans (twoPileSwap N m k hm hk0 hk1)).trans d1 := by
          rw [← Equiv.trans_assoc]
      _ = (Equiv.refl (Fin N)).trans d1 := by rw [Equiv.symm_trans_self]
      _ = d1 := by rw [Equiv.refl_trans]
  have h2 : (twoPileSwap N m k hm hk0 hk1).symm.trans
      ((twoPileSwap N m k hm hk0 hk1).trans d2) = d2 := by
    calc (twoPileSwap N m k hm hk0 hk1).symm.trans
            ((twoPileSwap N m k hm hk0 hk1).trans d2)
        = ((twoPileSwap N m k hm hk0 hk1).symm.trans (twoPileSwap N m k hm hk0 hk1)).trans d2 := by
          rw [← Equiv.trans_assoc]
      _ = (Equiv.refl (Fin N)).trans d2 := by rw [Equiv.symm_trans_self]
      _ = d2 := by rw [Equiv.refl_trans]
  have h3 : (twoPileSwap N m k hm hk0 hk1).symm.trans
      ((twoPileSwap N m k hm hk0 hk1).trans d1) =
    (twoPileSwap N m k hm hk0 hk1).symm.trans
      ((twoPileSwap N m k hm hk0 hk1).trans d2) := by
    exact congrArg _ h
  rw [h1, h2] at h3
  exact h3

/-- The deterministic cut as a bijection on decks. -/
noncomputable def fixedCutEquiv {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Deck N ≃ Deck N :=
  Equiv.ofBijective (fixedCutDeck hm hk0 hk1)
    ⟨fixedCutDeck_injective hm hk0 hk1,
      Finite.surjective_of_injective (fixedCutDeck_injective hm hk0 hk1)⟩

/-- The deterministic fixed-size cut as an ordered-deck kernel. -/
noncomputable def deterministicCutKernel {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m)
    (hk1 : k ≤ N - m) : FiniteKernel (Deck N) (Deck N) :=
  FiniteKernel.deterministic (fixedCutDeck hm hk0 hk1)

/-- **The deterministic cut is an involution on laws.** Running the cut twice through the
    pushforward returns the starting law — the deck-level involution, stated at the law
    level so it can be applied inside multi-phase schedules and costed protocol steps. -/
theorem fixedCut_mapTwice {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (μ : Dist (Deck N)) :
    (μ.map (fixedCutDeck hm hk0 hk1)).map (fixedCutDeck hm hk0 hk1) = μ := by
  rw [Convexity.StdSimplex.map_map]
  have h : (fun d => fixedCutDeck hm hk0 hk1 (fixedCutDeck hm hk0 hk1 d)) = id := by
    funext d
    exact fixedCutDeck_involutive hm hk0 hk1 d
  rw [h]
  simp

/-! ## 2. No entropy injected: uniform preservation and TV invariance -/

/-- **The uniform law is invariant under the deterministic cut** — pushing the uniform
    deck law through a fixed bijection of the deck space gives back the uniform law. This
    is the precise content of "a deterministic permutation injects no entropy" from the
    R1 spec and is the starting point for both the exact ideal cut-law and the finite
    perturbation telescope. -/
theorem uniformDist_map_fixedCutDeck {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    (GSR.uniformDist (Deck N)).map (fixedCutDeck hm hk0 hk1) = GSR.uniformDist (Deck N) := by
  exact GSR.map_bijective_uniformDist (fixedCutEquiv hm hk0 hk1)

/-- **TV invariance under the deterministic cut.** For any start law `μ`, applying the
    deterministic fixed-size cut to the starting law does not change the TV to the uniform
    law: TV(`μ` run through `D`, uniform) = TV(`μ`, uniform). The cut injects no entropy. -/
theorem deterministicCut_tv_uniform_eq {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (μ : Dist (Deck N)) :
    Dist.tv (μ.map (fixedCutDeck hm hk0 hk1)) (GSR.uniformDist (Deck N)) =
      Dist.tv μ (GSR.uniformDist (Deck N)) := by
  have h := Dist.tv_map_eq_injective μ (GSR.uniformDist (Deck N))
    (fixedCutDeck hm hk0 hk1) (fixedCutDeck_injective hm hk0 hk1)
  rw [uniformDist_map_fixedCutDeck hm hk0 hk1] at h
  exact h

/-- The deterministic cut kernel preserves the uniform law (kernel-level form of the same
    fact, via `GSR.apply_deterministic`). -/
theorem uniformDist_apply_deterministicCutKernel {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m)
    (hk1 : k ≤ N - m) :
    FiniteKernel.apply (GSR.uniformDist (Deck N)) (deterministicCutKernel hm hk0 hk1) =
      GSR.uniformDist (Deck N) := by
  unfold deterministicCutKernel
  rw [GSR.apply_deterministic]
  exact uniformDist_map_fixedCutDeck hm hk0 hk1

/-! ## 3. The concrete 99-card deterministic fixed-size cut -/

/-- The concrete 99-card deterministic fixed-size cut: left pile size 50, right pile
    size 49, fixed `k` (with `k ≤ 49`). -/
noncomputable def deterministicFixedCutKernel99 (k : Nat) (hk0 : k ≤ 50) (hk1 : k ≤ 49) :
    FiniteKernel (Deck 99) (Deck 99) :=
  deterministicCutKernel (by norm_num) hk0 hk1

/-- The concrete 99-card cut is an involution at the law level. -/
theorem deterministicFixedCutKernel99_mapTwice (k : Nat) (hk0 : k ≤ 50) (hk1 : k ≤ 49)
    (μ : Dist (Deck 99)) :
    (μ.map (fixedCutDeck (by norm_num) hk0 hk1)).map (fixedCutDeck (by norm_num) hk0 hk1) = μ :=
  fixedCut_mapTwice (by norm_num) hk0 hk1 μ

/-- The concrete 99-card cut preserves the uniform law (kernel level). -/
theorem uniformDist_apply_deterministicFixedCutKernel99 (k : Nat) (hk0 : k ≤ 50) (hk1 : k ≤ 49) :
    FiniteKernel.apply (GSR.uniformDist (Deck 99)) (deterministicFixedCutKernel99 k hk0 hk1) =
      GSR.uniformDist (Deck 99) :=
  uniformDist_apply_deterministicCutKernel (by norm_num) hk0 hk1

/-- The concrete 99-card cut leaves TV(uniform) unchanged. -/
theorem deterministicFixedCutKernel99_tv_uniform_eq (k : Nat) (hk0 : k ≤ 50) (hk1 : k ≤ 49)
    (μ : Dist (Deck 99)) :
    Dist.tv (μ.map (fixedCutDeck (by norm_num) hk0 hk1)) (GSR.uniformDist (Deck 99)) =
      Dist.tv μ (GSR.uniformDist (Deck 99)) :=
  deterministicCut_tv_uniform_eq (by norm_num) hk0 hk1 μ

/-! ## 4. The four-phase costed protocol (scalar/arithmetic layer) -/

/-- Per-phase collision budget: `C(50,2)/2^rL + C(49,2)/2^rR`. This is the row bound
    of the per-phase finite-kernel TV given `rL` left and `rR` right riffles in the
    deterministic fixed-cut protocol (`docs/experimental_plan.md`, the four-phase table). -/
def phaseCollisionBudget (rL rR : Nat) : Rat := 1225 / 2 ^ rL + 1176 / 2 ^ rR

/-- Total riffle count of a per-phase schedule. -/
def riffleCount (phases : List (Nat × Nat)) : Nat :=
  (phases.map fun p => p.1 + p.2).sum

/-- The full four-phase collision budget of a schedule: the universal three-round
    ideal residual `q3` plus the sum of the per-phase collision budgets. -/
def fourPhaseCutBudget (phases : List (Nat × Nat)) : Rat :=
  Shufflemath.q3 + (phases.map fun p => phaseCollisionBudget p.1 p.2).sum

/-- The **minimal** four-phase schedule (187 riffle total): three `(24, 23)` phases
    and one `(23, 23)` phase. See the R1 doc + experiments/optimizer_report.py: this is
    the smallest total-riffle schedule for the collision-sum bound (each phase needs at
    least 42 riffles; the balanced allocation cannot pass at 186). -/
def fourPhaseMinimalSchedule : List (Nat × Nat) :=
  [(24, 23), (24, 23), (24, 23), (23, 23)]

/-- The uniform `(24,23)` schedule (188 riffles) — every phase identical. -/
def fourPhaseBalancedSchedule : List (Nat × Nat) :=
  [(24, 23), (24, 23), (24, 23), (24, 23)]

theorem phaseCollisionBudget_nonneg (rL rR : Nat) : 0 ≤ phaseCollisionBudget rL rR := by
  simp only [phaseCollisionBudget]
  exact add_nonneg (by positivity) (by positivity)

theorem fourPhaseCutBudget_nonneg (phases : List (Nat × Nat)) : 0 ≤ fourPhaseCutBudget phases := by
  simp only [fourPhaseCutBudget]
  apply add_nonneg q3_nonneg
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨p, _, hp⟩ := hx
  rw [← hp]
  exact phaseCollisionBudget_nonneg p.1 p.2

theorem riffleCount_fourPhaseMinimalSchedule : riffleCount fourPhaseMinimalSchedule = 187 := rfl

theorem riffleCount_fourPhaseBalancedSchedule : riffleCount fourPhaseBalancedSchedule = 188 := rfl

/-- The minimal schedule's map equals the four-term budget list. -/
theorem fourPhaseMinimalSchedule_map :
    fourPhaseMinimalSchedule.map (fun p => phaseCollisionBudget p.1 p.2) =
      [1225 / 2 ^ 24 + 1176 / 2 ^ 23, 1225 / 2 ^ 24 + 1176 / 2 ^ 23,
        1225 / 2 ^ 24 + 1176 / 2 ^ 23, 1225 / 2 ^ 23 + 1176 / 2 ^ 23] := by
  rfl

/-- The balanced schedule's map equals the four-term budget list. -/
theorem fourPhaseBalancedSchedule_map :
    fourPhaseBalancedSchedule.map (fun p => phaseCollisionBudget p.1 p.2) =
      [1225 / 2 ^ 24 + 1176 / 2 ^ 23, 1225 / 2 ^ 24 + 1176 / 2 ^ 23,
        1225 / 2 ^ 24 + 1176 / 2 ^ 23, 1225 / 2 ^ 24 + 1176 / 2 ^ 23] := by
  rfl

/-- **187-riffle schedule: budget below `1/1000`.** This is the concrete useful bound
    of the R1 deterministic fixed-size protocol (per-phase finite GSR with the three
    cuts). -/
theorem fourPhaseCutBudget_minimal_lt_thousandth :
    fourPhaseCutBudget fourPhaseMinimalSchedule < (1 : Rat) / 1000 := by
  have hsum : (fourPhaseMinimalSchedule.map (fun p => phaseCollisionBudget p.1 p.2)).sum =
      (1225 / 2 ^ 24 + 1176 / 2 ^ 23) * 3 + (1225 / 2 ^ 23 + 1176 / 2 ^ 23) := by
    rw [fourPhaseMinimalSchedule_map]
    simp only [List.sum_cons, List.sum_nil]
    ring
  unfold fourPhaseCutBudget
  rw [hsum]
  norm_num [phaseCollisionBudget, Shufflemath.q3, fourPhaseCutBudget]

/-- **188-riffle schedule: budget below `1/1000`.** -/
theorem fourPhaseCutBudget_balanced_lt_thousandth :
    fourPhaseCutBudget fourPhaseBalancedSchedule < (1 : Rat) / 1000 := by
  have hsum : (fourPhaseBalancedSchedule.map (fun p => phaseCollisionBudget p.1 p.2)).sum =
      (1225 / 2 ^ 24 + 1176 / 2 ^ 23) * 4 := by
    rw [fourPhaseBalancedSchedule_map]
    simp only [List.sum_cons, List.sum_nil]
    ring
  unfold fourPhaseCutBudget
  rw [hsum]
  norm_num [phaseCollisionBudget, Shufflemath.q3, fourPhaseCutBudget]

/-- The minimal schedule uses strictly fewer riffles — `187 < 188` — which is its
    advantage over the balanced (188-riffle) schedule. The balanced schedule has the
    tighter sufficient bound (a lower budget); see `fourPhaseCutBudget_balanced_lt_thousandth`
    and the doc's 187-vs-188 table. The two properties are independent — the doc's
    "improves the earlier 188 example by one riffle" is a riffle-count improvement. -/
theorem fourPhaseMinimal_fewer_riffles_than_balanced :
    riffleCount fourPhaseMinimalSchedule < riffleCount fourPhaseBalancedSchedule := by
  rw [riffleCount_fourPhaseMinimalSchedule, riffleCount_fourPhaseBalancedSchedule]
  norm_num

/-- The balanced schedule has the tighter sufficient budget — the exact inversion of the
    minimal schedule's advantage (fewer riffles, but a *higher* budget). -/
theorem fourPhaseCutBudget_balanced_lt_minimal :
    fourPhaseCutBudget fourPhaseBalancedSchedule < fourPhaseCutBudget fourPhaseMinimalSchedule := by
  have hsum_m : (fourPhaseMinimalSchedule.map (fun p => phaseCollisionBudget p.1 p.2)).sum =
      (1225 / 2 ^ 24 + 1176 / 2 ^ 23) * 3 + (1225 / 2 ^ 23 + 1176 / 2 ^ 23) := by
    rw [fourPhaseMinimalSchedule_map]
    simp only [List.sum_cons, List.sum_nil]
    ring
  have hsum_b : (fourPhaseBalancedSchedule.map (fun p => phaseCollisionBudget p.1 p.2)).sum =
      (1225 / 2 ^ 24 + 1176 / 2 ^ 23) * 4 := by
    rw [fourPhaseBalancedSchedule_map]
    simp only [List.sum_cons, List.sum_nil]
    ring
  unfold fourPhaseCutBudget
  rw [hsum_m, hsum_b]
  have h4 : phaseCollisionBudget 23 23 > phaseCollisionBudget 24 23 := by
    norm_num [phaseCollisionBudget]
  unfold phaseCollisionBudget at h4
  linarith [h4]

/-! ### Cost export

The abstract costed schedule of the four-phase protocol: `3` deterministic-cut steps
(one between adjacent phases) followed by `riffleCount phases` local-riffle steps. The
kernels are abstract parameters — the operational instantiation is the same per-pile
`rhoRoundFiniteCorrected` composition used by the three-exchange terminal certificate
(see `FiniteDeck.terminalBinaryProtocol`). -/

/-- The costed 4-phase deterministic fixed-size protocol (4 phases, 3 cuts). -/
def deterministicCutProtocol {α : Type*} (K_riffle K_cut : FiniteKernel α α)
    (c_riffle c_cut : Rat) (hr : 0 ≤ c_riffle) (hc : 0 ≤ c_cut)
    (phases : List (Nat × Nat)) : List (CostedKernel α) :=
  List.replicate 3 ⟨K_cut, c_cut, hc⟩ ++
    List.replicate (riffleCount phases) ⟨K_riffle, c_riffle, hr⟩

/-- **Cost export.** The total protocol cost of the 4-phase deterministic fixed-size
    protocol is `3 * c_cut + riffleCount phases * c_riffle`. -/
theorem deterministicCutProtocol_cost {α : Type*} (K_riffle K_cut : FiniteKernel α α)
    (c_riffle c_cut : Rat) (hr : 0 ≤ c_riffle) (hc : 0 ≤ c_cut) (phases : List (Nat × Nat)) :
    CostedKernel.protocolCost
        (deterministicCutProtocol K_riffle K_cut c_riffle c_cut hr hc phases) =
      3 * c_cut + riffleCount phases * c_riffle := by
  simp only [deterministicCutProtocol, CostedKernel.protocolCost, List.map_append,
    List.sum_append, List.map_replicate, List.sum_replicate]
  norm_num

/-- The concrete minimal-schedule cost: `3 * c_cut + 187 * c_riffle`. -/
theorem deterministicCutProtocol_minimal_cost {α : Type*} (K_riffle K_cut : FiniteKernel α α)
    (c_riffle c_cut : Rat) (hr : 0 ≤ c_riffle) (hc : 0 ≤ c_cut) :
    CostedKernel.protocolCost
        (deterministicCutProtocol K_riffle K_cut c_riffle c_cut hr hc fourPhaseMinimalSchedule) =
      3 * c_cut + 187 * c_riffle := by
  rw [deterministicCutProtocol_cost, riffleCount_fourPhaseMinimalSchedule]
  norm_num

/-- The concrete balanced-schedule cost: `3 * c_cut + 188 * c_riffle`. -/
theorem deterministicCutProtocol_balanced_cost {α : Type*} (K_riffle K_cut : FiniteKernel α α)
    (c_riffle c_cut : Rat) (hr : 0 ≤ c_riffle) (hc : 0 ≤ c_cut) :
    CostedKernel.protocolCost
        (deterministicCutProtocol K_riffle K_cut c_riffle c_cut hr hc fourPhaseBalancedSchedule) =
      3 * c_cut + 188 * c_riffle := by
  rw [deterministicCutProtocol_cost, riffleCount_fourPhaseBalancedSchedule]
  norm_num

/-- Cost nonnegativity. -/
theorem deterministicCutProtocol_nonneg {α : Type*} (K_riffle K_cut : FiniteKernel α α)
    (c_riffle c_cut : Rat) (hr : 0 ≤ c_riffle) (hc : 0 ≤ c_cut) (phases : List (Nat × Nat)) :
    0 ≤ CostedKernel.protocolCost
      (deterministicCutProtocol K_riffle K_cut c_riffle c_cut hr hc phases) :=
  CostedKernel.protocolCost_nonneg _

/-- **Headline: the minimal 4-phase deterministic fixed-size protocol passes the exact
    collision-sum sufficient bound `< 1/1000`.** -/
theorem deterministicFixedCut_minimal_protocol_bound :
    fourPhaseCutBudget fourPhaseMinimalSchedule < (1 : Rat) / 1000 :=
  fourPhaseCutBudget_minimal_lt_thousandth

/-! ## 5. The concrete 99-card costed protocol (operational instantiation) -/

/-- **Concrete operational instantiation.** The abstract costed 4-phase protocol, with
    the concrete 99-card cut kernel (`deterministicFixedCutKernel99 k hk0 hk1`), has the
    concrete cost `3 * c_cut + 187 * c_riffle` (minimal schedule) and
    `3 * c_cut + 188 * c_riffle` (balanced schedule). The cut is the concrete 99-card
    ordered-deck cut and the riffles are the same per-phase local riffles used by the
    three-exchange terminal certificate. -/
theorem deterministic99_minimal_protocol_cost (k : Nat) (hk0 : k ≤ 50) (hk1 : k ≤ 49)
    (c_riffle c_cut : Rat) (hr : 0 ≤ c_riffle) (hc : 0 ≤ c_cut) :
    CostedKernel.protocolCost
      (deterministicCutProtocol (deterministicFixedCutKernel99 k hk0 hk1)
        (deterministicFixedCutKernel99 k hk0 hk1) c_riffle c_cut hr hc fourPhaseMinimalSchedule)
      = 3 * c_cut + 187 * c_riffle :=
  deterministicCutProtocol_minimal_cost _ _ _ _ _ _

/-- The balanced 99-card schedule: `3 * c_cut + 188 * c_riffle`. -/
theorem deterministic99_balanced_protocol_cost (k : Nat) (hk0 : k ≤ 50) (hk1 : k ≤ 49)
    (c_riffle c_cut : Rat) (hr : 0 ≤ c_riffle) (hc : 0 ≤ c_cut) :
    CostedKernel.protocolCost
      (deterministicCutProtocol (deterministicFixedCutKernel99 k hk0 hk1)
        (deterministicFixedCutKernel99 k hk0 hk1) c_riffle c_cut hr hc fourPhaseBalancedSchedule)
      = 3 * c_cut + 188 * c_riffle :=
  deterministicCutProtocol_balanced_cost _ _ _ _ _ _

/-- The concrete 99-card protocol (minimal schedule) passes the exact
    collision-sum sufficient bound `< 1/1000` — the headline certificate of the
    R1 99-card deterministic fixed-size protocol. -/
theorem deterministic99_minimal_protocol_bound :
    fourPhaseCutBudget fourPhaseMinimalSchedule < (1 : Rat) / 1000 :=
  fourPhaseCutBudget_minimal_lt_thousandth


/-! ## 6. The canonical 187-riffle four-phase deterministic fixed-cut protocol
(R1 witness) — executable costed action list -/

/-- The 99-card two-pile capacities: left 50, right 49. -/
def twoPileCap99 : Fin 2 → Nat := fun i => if i.val = 0 then 50 else 49

theorem twoPileCap99_sum : (∑ i : Fin 2, twoPileCap99 i) = 99 := by decide

/-- The per-phase binary-riffle counts of the minimal schedule's three equal
    phases: 24 left riffles, 23 right riffles. -/
def minimalPhaseCounts : Fin 2 → Nat := fun i => if i.val = 0 then 24 else 23

/-- The per-phase binary-riffle counts of the final phase: 23 left riffles,
    23 right riffles. -/
def finalPhaseCounts : Fin 2 → Nat := fun i => 23

/-- The canonical 187-riffle four-phase deterministic fixed-cut protocol as an
    ordered costed kernel list: phase, cut, phase, cut, phase, cut, phase.
    Each phase is an ordered list of actual local binary riffles for the
    (50, 49) split; three `25`-card deterministic cuts are interleaved. -/
noncomputable def deterministic99MinimalList (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i)
    (cCut : Rat) (hCut : 0 ≤ cCut) : List (CostedKernel (Deck 99)) :=
  let cut : CostedKernel (Deck 99) :=
    ⟨deterministicFixedCutKernel99 25 (by decide) (by decide), cCut, hCut⟩
  physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum minimalPhaseCounts c hc ++ [cut] ++
    physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum minimalPhaseCounts c hc ++ [cut] ++
      physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum minimalPhaseCounts c hc ++ [cut] ++
        physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum finalPhaseCounts c hc

/-- The cost of one phase list: `(t 0) * c 0 + (t 1) * c 1`. -/
theorem phase_list_cost (t : Fin 2 → Nat) (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i) :
    CostedKernel.protocolCost
      (physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum t c hc) =
      (t 0 : Rat) * c 0 + (t 1 : Rat) * c 1 := by
  rw [physicalRiffleList_cost]
  simp [List.finRange, List.map, List.sum, twoPileCap99]

/-- The cost of the canonical minimal protocol: `95 * c 0 + 92 * c 1 + 3 * cCut`. -/
theorem deterministic99MinimalList_cost (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i)
    (cCut : Rat) (hCut : 0 ≤ cCut) :
    CostedKernel.protocolCost (deterministic99MinimalList c hc cCut hCut) =
      95 * c 0 + 92 * c 1 + 3 * cCut := by
  unfold deterministic99MinimalList
  rw [CostedKernel.protocolCost_append, CostedKernel.protocolCost_append,
    CostedKernel.protocolCost_append, CostedKernel.protocolCost_append,
    CostedKernel.protocolCost_append, CostedKernel.protocolCost_append]
  rw [phase_list_cost, phase_list_cost]
  simp only [CostedKernel.protocolCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp [minimalPhaseCounts, finalPhaseCounts]
  ring


/-- The canonical minimal protocol is exactly the spec schedule: three phases of
    `(24, 23)` binary riffles interleaved with three `25`-card deterministic cuts
    and the final `(23, 23)` phase — the R1 187-riffle witness. This is the exact
    extension equality the operator contract pins: the production list built from
    the named production helpers is identical to the explicit append of the four
    `physicalRiffleList` calls and three `deterministicFixedCutKernel99 25` singletons. -/
theorem deterministic99MinimalList_spec (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i)
    (cCut : Rat) (hCut : 0 ≤ cCut) :
    deterministic99MinimalList c hc cCut hCut =
      physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum minimalPhaseCounts c hc ++
        [(⟨deterministicFixedCutKernel99 25 (by decide) (by decide), cCut, hCut⟩ :
          CostedKernel (Deck 99))] ++
      physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum minimalPhaseCounts c hc ++
        [(⟨deterministicFixedCutKernel99 25 (by decide) (by decide), cCut, hCut⟩ :
          CostedKernel (Deck 99))] ++
      physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum minimalPhaseCounts c hc ++
        [(⟨deterministicFixedCutKernel99 25 (by decide) (by decide), cCut, hCut⟩ :
          CostedKernel (Deck 99))] ++
      physicalRiffleList 99 2 twoPileCap99 twoPileCap99_sum finalPhaseCounts c hc := by
  show deterministic99MinimalList c hc cCut hCut = _
  rfl


/-! ## The kernel-level decomposition of the canonical list -/

private theorem compList_append' {α : Type*} (xs ys : List (FiniteKernel α α)) :
    compList (xs ++ ys) = FiniteKernel.comp (compList xs) (compList ys) := by
  induction xs with
  | nil => simp [compList]
  | cons K xs ih =>
    show compList (K :: xs ++ ys) = _
    rw [List.cons_append, compList_cons, ih, ← FiniteKernel.comp_assoc]
    rfl

private theorem kernelOfCosted_append {α : Type*} (xs ys : List (CostedKernel α)) :
    ProtocolCertificate.kernelOfCosted (xs ++ ys) =
      FiniteKernel.comp (ProtocolCertificate.kernelOfCosted xs)
        (ProtocolCertificate.kernelOfCosted ys) := by
  unfold ProtocolCertificate.kernelOfCosted
  show compList (List.map CostedKernel.step (xs ++ ys)) = _
  rw [List.map_append, compList_append']

/-- The kernel-level decomposition of the canonical 187-riffle list: the actual
`kernelOfCosted` of the canonical list is the `compList` of the four phase kernels
and three deterministic cut kernels — the decomposition the R1 TV leg is built on. -/
theorem deterministic99MinimalList_kernel_eq (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i)
    (cCut : Rat) (hCut : 0 ≤ cCut) :
    ProtocolCertificate.kernelOfCosted (deterministic99MinimalList c hc cCut hCut) =
      compList [physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum
          (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity),
        deterministicFixedCutKernel99 25 (by decide) (by decide),
        physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum
          (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity),
        deterministicFixedCutKernel99 25 (by decide) (by decide),
        physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum
          (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity),
        deterministicFixedCutKernel99 25 (by decide) (by decide),
        physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum
          (fun i => 2 ^ finalPhaseCounts i) (fun i => by positivity)] := by
  rw [deterministic99MinimalList_spec]
  simp [kernelOfCosted_append, physicalRiffleList_execution]

/-! ## The physical-vs-ideal TV leg of the R1 four-phase protocol -/

/-- **Physical-vs-ideal TV bound for the canonical 187-riffle protocol** — the
telescope leg of the R1 TV bound. For every start law `μ`, the actual physical
canonical list's kernel (`kernelOfCosted (deterministic99MinimalList …)`) lands
within `3 * pileTelescopeBound … minimal + pileTelescopeBound … final` total
variation of the ideal-composition kernel (three minimal `(24,23)` phases and
one final `(23,23)` phase interleaved with the same three deterministic cuts).

The bound is the per-phase physical-vs-ideal telescope (`pileTelescopeBound`) of
the three minimal phases plus the final phase, composed through the cut
invariance — cuts are injective permutations, so the TV is preserved across each
cut. The ideal-side residual (the q3 constant) is **not** included here; see
`DeterministicCutCertificate.deterministic99MinimalList_cost_and_tv`, which
composes this telescope with the ideal q3 residual and the exact scalar budget to
close the canonical-list TV < 1/1000. -/
theorem deterministic99MinimalList_physical_vs_ideal_tv_le (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i)
    (cCut : Rat) (hCut : 0 ≤ cCut)
    (μ : Dist (Deck 99)) :
    Dist.tv (FiniteKernel.apply μ
      (ProtocolCertificate.kernelOfCosted (deterministic99MinimalList c hc cCut hCut)))
      (FiniteKernel.apply μ
        (compList [pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
          deterministicFixedCutKernel99 25 (by decide) (by decide),
          pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
          deterministicFixedCutKernel99 25 (by decide) (by decide),
          pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
          deterministicFixedCutKernel99 25 (by decide) (by decide),
          pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum]))
      ≤ 3 * pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i)
          + pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ finalPhaseCounts i) := by
  rw [deterministic99MinimalList_kernel_eq]
  simp only [apply_compList]
  simp only [compList_nil, FiniteKernel.apply_id_left]
  -- cut invariance helper
  have hcut_invariance : ∀ (m n : Dist (Deck 99)),
      Dist.tv (FiniteKernel.apply m (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply n (deterministicFixedCutKernel99 25 (by decide) (by decide))) = Dist.tv m n := by
    intro m n
    simp only [deterministicFixedCutKernel99, deterministicCutKernel]
    rw [FiniteKernel.apply_deterministic_eq_map, FiniteKernel.apply_deterministic_eq_map]
    exact Dist.tv_map_eq_injective m n
      (fixedCutDeck (by norm_num) (by decide) (by decide))
      (fixedCutDeck_injective (by norm_num) (by decide) (by decide))
  -- physical phase bound helper
  have hphysPhase : ∀ (m : Dist (Deck 99)),
      Dist.tv (FiniteKernel.apply m (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply m (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
      ≤ pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i) :=
    fun m => physicalPileProtocol_tv_le_telescopeBound_powerTwo
      99 2 twoPileCap99 twoPileCap99_sum minimalPhaseCounts m
  have hcontractLemma : ∀ (m n : Dist (Deck 99)),
      Dist.tv (FiniteKernel.apply m (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (FiniteKernel.apply n (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) ≤ Dist.tv m n := by
    intro m n
    have hcon := Dobrushin.dobrushin_contraction (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum) m n
    have h1 : Dobrushin.dobrushinCoeff (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum) ≤ 1 := Dobrushin.dobrushinCoeff_le_one _
    have h2 : Dist.tv m n ≥ 0 := Dist.tv_nonneg _ _
    calc Dist.tv (FiniteKernel.apply m (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (FiniteKernel.apply n (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
        ≤ Dobrushin.dobrushinCoeff (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum) * Dist.tv m n := hcon
      _ ≤ 1 * Dist.tv m n := by
        apply mul_le_mul_of_nonneg_right h1 h2
      _ = Dist.tv m n := by ring
  -- 1. Final phase split
  have hlast : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ finalPhaseCounts i) (fun i => by positivity)))
      (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
      ≤ pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ finalPhaseCounts i) :=
    physicalPileProtocol_tv_le_telescopeBound_powerTwo
      99 2 twoPileCap99 twoPileCap99_sum finalPhaseCounts (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide)))
  have hcontract : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
      (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) ≤ Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) :=
    hcontractLemma _ _
  have htri := Dist.tv_triangle
    (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ finalPhaseCounts i) (fun i => by positivity)))
    (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
    (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
  have htotal : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ finalPhaseCounts i) (fun i => by positivity)))
      (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
      ≤ pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ finalPhaseCounts i)
      + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) :=
    le_trans htri (add_le_add hlast hcontract)
  -- 2. Descent m6 -> m1
  have hm6' : (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) = FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide)) := rfl
  have hn6' : (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) = FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide)) := rfl
  have hstep6 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) = Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) := by
    rw [hm6', hn6']
    exact hcut_invariance _ _
  have hm5' : (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) = FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity)) := rfl
  have hn5' : (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) = FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum) := rfl
  have hstep5 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) ≤
      pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i)
      + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) := by
    rw [hm5', hn5']
    have htri5 := Dist.tv_triangle
      (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity)))
      (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
      (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
    exact le_trans htri5 (add_le_add (hphysPhase _) (hcontractLemma _ _))
  have hm4' : (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) = FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide)) := rfl
  have hn4' : (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) = FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide)) := rfl
  have hstep4 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) = Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) := by
    rw [hm4', hn4']
    exact hcut_invariance _ _
  have hm3' : (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) = FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity)) := rfl
  have hn3' : (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) = FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum) := rfl
  have hstep3 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) ≤
      pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i)
      + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) := by
    rw [hm3', hn3']
    have htri3 := Dist.tv_triangle
      (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity)))
      (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
      (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
    exact le_trans htri3 (add_le_add (hphysPhase _) (hcontractLemma _ _))
  have hm2' : (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) = FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide)) := rfl
  have hn2' : (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) = FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide)) := rfl
  have hstep2 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) = Dist.tv (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) := by
    rw [hm2', hn2']
    exact hcut_invariance _ _
  have hstep1 : Dist.tv (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) ≤
      pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i) :=
    hphysPhase μ
  -- 3. Assemble chain
  have hchain : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) ≤
      3 * pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i) := by
    have h6 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) ≤
        pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i)
        + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) := le_trans (le_of_eq hstep6) hstep5
    have h4 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) ≤
        pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i)
        + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) := le_trans (le_of_eq hstep4) hstep3
    have h2 : Dist.tv (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) ≤
        pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i) :=
      le_trans (le_of_eq hstep2) hstep1
    calc Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide)))
        ≤ pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i)
            + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) := h6
      _ ≤ pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i)
            + (pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i)
              + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide)))) := by
        exact add_le_add_right h4 _
      _ ≤ pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i)
            + (pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i)
              + pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i)) := by
        exact add_le_add_right (add_le_add_right h2 _) _
      _ = 3 * pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i) := by ring
  -- 4. Final assembly
  calc Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ finalPhaseCounts i) (fun i => by positivity))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
      ≤ pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ finalPhaseCounts i)
        + Dist.tv (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ minimalPhaseCounts i) (fun i => by positivity))) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply (μ) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum)) (deterministicFixedCutKernel99 25 (by decide) (by decide))) := htotal
    _ ≤ pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ finalPhaseCounts i)
        + 3 * pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i) :=
      add_le_add_right hchain _
    _ = 3 * pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i)
        + pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ finalPhaseCounts i) := by ring
end Shufflemath.FiniteDeck
