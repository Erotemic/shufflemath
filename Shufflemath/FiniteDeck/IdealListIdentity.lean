module

public import Shufflemath.FiniteDeck.FiberTransposition
public import Shufflemath.TotalVariation

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open Classical

variable {N p : Nat}

/-!
# Generic ideal cut-list identity (semantic-acceptance §2, bullet 2)

The semantic acceptance standard requires, for a partition `P` with deck
observation `O`, uniform fiber law `U`, ideal reset `H = O;U`, deterministic
fixed-position swaps `D`, and allocation-level independent uniform subset
exchanges `Q`:

* `U;D;H = Q;U`, and for a finite list of cuts (including varying legal pairs
  and sizes) `H;D1;H;...;Dq;H = O;Q1;...;Qq;U`, with the empty list equal to
  `H`;
* a corresponding finite-kernel perturbation bound from an arbitrary start law
  in which the `D` steps contribute zero error, with no premise saying the
  allocation or deck is already uniform.

This module proves the arbitrary-list identity by induction over the list of
legal fixed-position picks.  The derivation is exactly the one recorded in the
independent completion review (`2026-12-05-independent-completion-review-
345139a.md`, "R1 generic ideal list"): compose the existing observation square
`H;D;O = O;Q` (`fixedPositionSwap_afterReset_obs_square`) with the reset
decomposition `H = O;U` (`sourceIdealResetKernel_eq_obs_fiberLaw` below) and
reassociate.  No new counting, C2-orbit theorem, or HandSecrecy transport is
needed — the earlier "research residue" attribution of this identity was
incorrect and is superseded by this module.

## Why intermediate resets cannot be deleted

The observation square equates `H;D;O` with `O;Q` for ONE pick: the reset
`H` re-randomizes the deck within the fiber of its current allocation before
the swap, and the observation `O` re-reads the allocation after it.  Deleting
an intermediate reset would apply the next swap to a deck whose allocation has
not been re-observed; the merged map `D_{q} ∘ ... ∘ D_{1}` is in general not a
single legal fixed-pair pick (the picked position sets may overlap or fail the
size constraints jointly), so the square cannot be applied to the merged map.
The interleaved form `H;D1;H;...;Dq;H` is the form for which the square
composes; the operational 99-card certificate uses exactly this interleaved
schedule.

## Zero error from the D steps

Each swap kernel is a deterministic deck bijection, so pushing any law through
it preserves total variation (`cutListSwapKernel_tv_eq`): the physical cut
steps contribute zero TV error, and all perturbation in the operational
certificate comes from the riffle phases (bounded by the collision budgets),
as instantiated by `deterministic99MinimalList_physical_vs_ideal_tv_le`.
-/

/-- A legal fixed-position cut pick: a pile pair `(i, j)` with `i ≠ j`, a size
`k`, and the chosen position subsets.  A list of these allows heterogeneous
piles, sizes, and picks, exactly as in the operational protocol. -/
structure CutPick (P : Fin p → Finset (Fin N)) where
  i : Fin p
  j : Fin p
  k : Nat
  hij : i ≠ j
  hki : k ≤ (P i).card
  hkj : k ≤ (P j).card
  z : physicalPick P i k × physicalPick P j k

/-- The deterministic deck-level swap kernel of a cut pick. -/
noncomputable def cutPickSwapKernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (c : CutPick P) : FiniteKernel (Deck N) (Deck N) :=
  FiniteKernel.deterministic
    (fun d : Deck N => (physicalSwapEquiv P hP c.i c.j c.k c.hij c.z).trans d)

/-- The allocation-level independent uniform `k`-subset exchange of a cut pick. -/
noncomputable def cutPickExchKernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (c : CutPick P) :
    FiniteKernel (Allocation N p fun i => (P i).card)
      (Allocation N p fun i => (P i).card) :=
  fun A => fixedPairKernel A c.i c.j c.k c.hij c.hki c.hkj

/-- The deck-level allocation observation kernel. -/
noncomputable def obsAllocKernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    FiniteKernel (Deck N) (Allocation N p fun i => (P i).card) :=
  FiniteKernel.deterministic (obsAlloc P hP)

/-- The allocation-level uniform fiber law. -/
noncomputable def fiberLawKernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    FiniteKernel (Allocation N p fun i => (P i).card) (Deck N) :=
  FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP)

/-- The ideal cut-list kernel `H;D1;H;D2;...;Dq;H` (q swaps, q+1 resets),
recursively: the empty list is the reset `H` itself. -/
noncomputable def idealCutListKernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    List (CutPick P) → FiniteKernel (Deck N) (Deck N)
  | [] => sourceIdealResetKernel P hP
  | c :: cs =>
      FiniteKernel.comp (sourceIdealResetKernel P hP)
        (FiniteKernel.comp (cutPickSwapKernel P hP c) (idealCutListKernel P hP cs))

/-- The allocation-level exchange middle `Q1;...;Qq` of a cut list. -/
noncomputable def exchangeMidKernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    List (CutPick P) →
      FiniteKernel (Allocation N p fun i => (P i).card)
        (Allocation N p fun i => (P i).card)
  | [] => FiniteKernel.identity
  | c :: cs =>
      FiniteKernel.comp (cutPickExchKernel P hP c) (exchangeMidKernel P hP cs)

/-- The physical cut-step list `D1;...;Dq` (no resets) — the executed cut
steps, each an exact deck bijection. -/
noncomputable def cutListSwapKernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    List (CutPick P) → FiniteKernel (Deck N) (Deck N)
  | [] => FiniteKernel.identity
  | c :: cs =>
      FiniteKernel.comp (cutPickSwapKernel P hP c) (cutListSwapKernel P hP cs)

/-- **The reset decomposition.**  The source ideal reset is the deck
observation followed by the uniform fiber law: `H = O;U`.  This is the
initial-reset half of the standard's bullet. -/
theorem sourceIdealResetKernel_eq_obs_fiberLaw
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    sourceIdealResetKernel P hP =
      FiniteKernel.comp (obsAllocKernel P hP) (fiberLawKernel P hP) := by
  funext e
  calc FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP) (obsAlloc P hP e)
      = FiniteKernel.apply (Dist.pointMass (obsAlloc P hP e))
          (FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP)) :=
        (FiniteKernel.apply_pointMass _ _).symm
    _ = FiniteKernel.comp (obsAllocKernel P hP)
          (FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP)) e := by
        show FiniteKernel.apply (Dist.pointMass (obsAlloc P hP e))
            (FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP)) =
          ((obsAllocKernel P hP e).map
            (FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP))).join
        rfl

/-- **The observation square for a cut pick** — the existing square
`fixedPositionSwap_afterReset_obs_square` restated at the `CutPick` interface:
`H;D;O = O;Q`. -/
theorem cutPick_obs_square (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (c : CutPick P) :
    FiniteKernel.comp
        (FiniteKernel.comp (sourceIdealResetKernel P hP) (cutPickSwapKernel P hP c))
        (obsAllocKernel P hP) =
      FiniteKernel.comp (obsAllocKernel P hP) (cutPickExchKernel P hP c) := by
  have h := fixedPositionSwap_afterReset_obs_square P hP c.i c.j c.k c.hij c.hki c.hkj c.z
  exact h

/-- **R1 fiber-cut-reset cancellation.**  For an arbitrary partition `P` and cut
pick `c`, pushing a uniform fiber sample through the swap and then the source
reset equals the allocation-level exchange followed by the fiber law:

`(U;D);H = Q;U`.

This is the associativity cancellation behind the R1 closure.  It says the
reset `H = O;U` commutes past the swap at the cost of replacing the
deterministic deck swap `D` by the allocation-level exchange `Q`, using
`U;O = I` (the uniform fiber law is a left inverse of observation).  No new
combinatorics: it is the observation square `cutPick_obs_square`
reassociated with `sourceIdealResetKernel_eq_obs_fiberLaw` and
`FiberDisintegration.fiberLaw_recovers`. -/
theorem fiber_cut_reset (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (c : CutPick P) :
    FiniteKernel.comp (FiniteKernel.comp (fiberLawKernel P hP) (cutPickSwapKernel P hP c))
      (sourceIdealResetKernel P hP) =
    FiniteKernel.comp (cutPickExchKernel P hP c) (fiberLawKernel P hP) := by
  let U := fiberLawKernel P hP
  let O := obsAllocKernel P hP
  let H := sourceIdealResetKernel P hP
  let D := cutPickSwapKernel P hP c
  let Q := cutPickExchKernel P hP c
  have hH : H = FiniteKernel.comp O U := sourceIdealResetKernel_eq_obs_fiberLaw P hP
  have hUO : FiniteKernel.comp U O = FiniteKernel.identity :=
    FiberDisintegration.fiberLaw_recovers (obsAlloc P hP) (obsAlloc_surj P hP)
  have hUH : FiniteKernel.comp U H = U := by
    rw [hH, ← FiniteKernel.comp_assoc, hUO, FiniteKernel.comp_id_left]
  have hsquare : FiniteKernel.comp (FiniteKernel.comp H D) O = FiniteKernel.comp O Q :=
    cutPick_obs_square P hP c
  have hUDO : FiniteKernel.comp (FiniteKernel.comp U D) O = Q := by
    calc
      _ = FiniteKernel.comp U (FiniteKernel.comp D O) := FiniteKernel.comp_assoc _ _ _
      _ = FiniteKernel.comp (FiniteKernel.comp U H) (FiniteKernel.comp D O) := by rw [hUH]
      _ = FiniteKernel.comp U (FiniteKernel.comp (FiniteKernel.comp H D) O) := by
        simp only [FiniteKernel.comp_assoc]
      _ = FiniteKernel.comp U (FiniteKernel.comp O Q) := by rw [hsquare]
      _ = Q := by rw [← FiniteKernel.comp_assoc, hUO, FiniteKernel.comp_id_left]
  change FiniteKernel.comp (FiniteKernel.comp U D) H = FiniteKernel.comp Q U
  rw [hH, ← FiniteKernel.comp_assoc, hUDO]

/-- **The generic ideal cut-list identity.**  For every finite list of legal
fixed-position picks (heterogeneous piles, sizes, and subsets allowed),

`H;D1;H;D2;...;Dq;H = O;Q1;...;Qq;U`,

with the empty list equal to `H = O;U`.  No premise says the allocation or the
deck is already uniform. -/
theorem idealCutListKernel_eq_obs_exchangeMid_fiberLaw
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P) (cs : List (CutPick P)) :
    idealCutListKernel P hP cs =
      FiniteKernel.comp (obsAllocKernel P hP)
        (FiniteKernel.comp (exchangeMidKernel P hP cs) (fiberLawKernel P hP)) := by
  induction cs with
  | nil =>
    simp only [idealCutListKernel, exchangeMidKernel, FiniteKernel.comp_id_left]
    exact sourceIdealResetKernel_eq_obs_fiberLaw P hP
  | cons c cs ih =>
    simp only [idealCutListKernel, exchangeMidKernel]
    rw [ih]
    rw [← FiniteKernel.comp_assoc]
    rw [← FiniteKernel.comp_assoc]
    rw [cutPick_obs_square P hP c]
    simp only [FiniteKernel.comp_assoc]

/-- Applying a cut-pick swap kernel is the deck pushforward along the swap
bijection. -/
theorem cutPickSwapKernel_apply_eq_map (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (c : CutPick P) (μ : Dist (Deck N)) :
    FiniteKernel.apply μ (cutPickSwapKernel P hP c) =
      μ.map (fun d : Deck N =>
        (physicalSwapEquiv P hP c.i c.j c.k c.hij c.z).trans d) := by
  simp only [cutPickSwapKernel, FiniteKernel.apply_deterministic_eq_map]

/-- **Zero error from the D steps (single pick).**  The swap kernel is a deck
bijection, so it preserves total variation between any two laws. -/
theorem cutPickSwapKernel_tv_eq (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (c : CutPick P) (μ ν : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (cutPickSwapKernel P hP c))
      (FiniteKernel.apply ν (cutPickSwapKernel P hP c)) = Dist.tv μ ν := by
  rw [cutPickSwapKernel_apply_eq_map P hP c, cutPickSwapKernel_apply_eq_map P hP c]
  refine Dist.tv_map_eq_injective _ _ _ ?_
  intro d1 d2 h
  dsimp only at h
  have hxy : ∀ x : Fin N, d1 x = d2 x := by
    intro x
    have hy := DFunLike.congr_fun h ((physicalSwapEquiv P hP c.i c.j c.k c.hij c.z).symm x)
    have h1 : (physicalSwapEquiv P hP c.i c.j c.k c.hij c.z).trans d1
        ((physicalSwapEquiv P hP c.i c.j c.k c.hij c.z).symm x) =
      d1 ((physicalSwapEquiv P hP c.i c.j c.k c.hij c.z)
        ((physicalSwapEquiv P hP c.i c.j c.k c.hij c.z).symm x)) := rfl
    have h2 : (physicalSwapEquiv P hP c.i c.j c.k c.hij c.z).trans d2
        ((physicalSwapEquiv P hP c.i c.j c.k c.hij c.z).symm x) =
      d2 ((physicalSwapEquiv P hP c.i c.j c.k c.hij c.z)
        ((physicalSwapEquiv P hP c.i c.j c.k c.hij c.z).symm x)) := rfl
    rw [h1, h2] at hy
    rw [Equiv.apply_symm_apply] at hy
    exact hy
  exact Equiv.ext hxy

/-- **Zero error from the D steps (list).**  Executing any finite list of
legal cut picks as deterministic deck bijections preserves total variation
between any two laws: the physical cut steps contribute zero TV error, and all
perturbation in an operational certificate comes from the stochastic phases. -/
theorem cutListSwapKernel_tv_eq (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (cs : List (CutPick P)) :
    ∀ (μ ν : Dist (Deck N)),
      Dist.tv (FiniteKernel.apply μ (cutListSwapKernel P hP cs))
        (FiniteKernel.apply ν (cutListSwapKernel P hP cs)) = Dist.tv μ ν := by
  induction cs with
  | nil =>
    intro μ ν
    simp only [cutListSwapKernel, FiniteKernel.apply_id_left]
  | cons c cs ih =>
    intro μ ν
    simp only [cutListSwapKernel]
    rw [← FiniteKernel.apply_comp, ← FiniteKernel.apply_comp]
    rw [ih (FiniteKernel.apply μ (cutPickSwapKernel P hP c))
        (FiniteKernel.apply ν (cutPickSwapKernel P hP c))]
    exact cutPickSwapKernel_tv_eq P hP c _ _

/-- **Generic arbitrary-start telescope (WO3/3.2).**  For any start law μ on
`Deck N`, the ideal reset-interleaved cut list `H;D1;H;…;Dq;H` transports μ
exactly as the allocation-level observation-exchange-fiber map
`O; Q1; …; Qq; U`.  Paired with `cutListSwapKernel_tv_eq` — the D steps
contribute zero TV error — this is the arbitrary `(P, N, list, μ)`
physical-vs-ideal comparison underlying the concrete
`deterministic99MinimalList_physical_vs_ideal_tv_le` certificate. -/
theorem idealCutListKernel_apply_eq_obs_exchangeMid_fiberLaw
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P) (cs : List (CutPick P))
    (μ : Dist (Deck N)) :
    FiniteKernel.apply μ (idealCutListKernel P hP cs) =
      FiniteKernel.apply μ
        (FiniteKernel.comp (obsAllocKernel P hP)
          (FiniteKernel.comp (exchangeMidKernel P hP cs) (fiberLawKernel P hP))) := by
  rw [idealCutListKernel_eq_obs_exchangeMid_fiberLaw P hP cs]

end FiniteDeck
end Shufflemath
