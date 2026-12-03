module

public import Shufflemath.BernoulliLaplaceGeneral
public import Shufflemath.Finite
public import Shufflemath.Perturbation
public import Mathlib.Data.List.Basic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck
namespace MixedChain

/-!
# Mixed-k state-carrying exact reduced chain (task 4.1)

This module lands the **state-carrying exact reduced-chain propagation** for the
general mixed-exchange optimizer (`docs/planning/final-repository-acceptance.md`,
OPTIMIZER-MIXED row; task 4.1):

* `ChainSpec` — the global admissibility certificate for one chain: the deck
  parameters, the pile split, and the special-card total, together with the
  basic bounds (`0 < m < N`, `r ≤ N`).  The exchange size deliberately lives in
  the per-step `ChainStep`, so **every step of the chain shares ONE macrostate
  space** `BLState N m r` (the composability requirement).
* `ChainStep` — one exchange step: an exchange size that fits in both piles
  (`0 < k ≤ m`, `k ≤ N - m`).
* `stepKernel` — the per-step **macro** kernel: the certified
  `BernoulliLaplaceGeneral.blExchangeKernel` of a single exchange step.  At the
  macrostate level this is EXACT, not a heuristic: the macro kernel is the
  certified reduction of the microscopic subset-exchange kernel, per
  `g4MacroIntertwining` (`uniformCountFiberMembership ⊳ subsetExchangeMembershipKernel =
  blExchangeKernel ⊳ uniformCountFiberMembership`, proved in
  `Shufflemath/FiniteDeck/BLRefinement.lean`) — every factor of the mixed chain
  is this certified kernel, so the chain inherits the exactness.  The C1
  histogram quotient (`HistogramKernel`/`FixedPairExchange` machinery) is the
  microscopic-level realization of this reduction; it is cited here as the
  certification authority rather than re-derived, exactly the reuse pattern the
  task specifies.
* `kernel` — the ordered mixed-k kernel: the composition, in execution order,
  of the macro kernels of every step (`identity` on the empty chain,
  `comp` of the head step with the tail kernel).  `kernel_eq_compList` shows it
  is literally `compList (seq.map (stepKernel spec))`, so the existing
  telescope machinery (`Perturbation.apply_compList`, `compList_telescope_*`)
  applies to it verbatim.
* `law` — the state-carrying propagated law.  `law_nil` / `law_cons` certify the
  no-restart property: the law after the chain is computed by carrying the
  intermediate law into the remaining steps, with no fresh reset and no
  stationarity assumption between exchanges.  `mass_law_cons` makes the
  carried law explicit as a mass formula, and `law_single` / `kernel_single`
  certify the one-step exactness: the one-step chain is the certified macro
  kernel itself.

The executable enumeration over the full production domain and the reduced-chain
cost integration are the production Python evaluator
(`experiments/optimizer_mixed_search.py`, task 4.4); this module is the certified
semantics behind it.
-/

/-- The global admissibility certificate for a mixed-k chain.  Note that the
exchange size `k` is deliberately NOT here — it lives in the per-step
`ChainStep` — so all steps of the chain share ONE macrostate space
`BLState N m r`. -/
structure ChainSpec (N m r : Nat) where
  /-- `0 < m` (the left pile is nonempty). -/
  h0m : 0 < m
  /-- `m < N` (the right pile is nonempty). -/
  hmn : m < N
  /-- The deck holds the `r` special cards. -/
  hrN : r ≤ N

/-- One exchange step of a mixed-k chain: an exchange size that fits in both
piles. -/
structure ChainStep (N m r : Nat) where
  /-- The exchange size. -/
  k : Nat
  /-- `0 < k`. -/
  hk0 : 0 < k
  /-- `k ≤ m` (the exchange fits in the left pile). -/
  hkm : k ≤ m
  /-- `k ≤ N - m` (the exchange fits in the right pile). -/
  hknm : k ≤ N - m

namespace ChainStep

variable {N m r : Nat}

/-- The admissibility certificate for one step, built from the global spec. -/
noncomputable def admissible (spec : ChainSpec N m r) (s : ChainStep N m r) :
    BernoulliLaplaceGeneral.ExchangeAdmissible where
  N := N
  m := m
  r := r
  k := s.k
  h0m := spec.h0m
  hmn := spec.hmn
  hrN := spec.hrN
  hk0 := s.hk0
  hkm := s.hkm
  hknm := s.hknm

end ChainStep

namespace ChainSpec

variable {N m r : Nat}

/-- The per-step macro kernel of one chain step: the certified
`blExchangeKernel` for that step.  This is the reduction factor certified by
`g4MacroIntertwining` — the microscopic subset-exchange kernel transported
through the uniform count-fiber law — specialized to this step's exchange
size. -/
noncomputable def stepKernel (spec : ChainSpec N m r) (s : ChainStep N m r) :
    FiniteKernel (BernoulliLaplaceGeneral.BLState N m r) (BernoulliLaplaceGeneral.BLState N m r) :=
  BernoulliLaplaceGeneral.blExchangeKernel (s.admissible spec)

/-- The ordered mixed-k kernel: the composition, in execution order, of the
macro kernels of every step.  `[]` maps to the identity kernel; `s :: rest`
maps to `comp (stepKernel spec s) (kernel spec rest)` — the head step runs
first, then the tail. -/
noncomputable def kernel (spec : ChainSpec N m r) :
    List (ChainStep N m r) →
      FiniteKernel (BernoulliLaplaceGeneral.BLState N m r) (BernoulliLaplaceGeneral.BLState N m r)
  | [] => FiniteKernel.identity
  | (s :: rest) => FiniteKernel.comp (stepKernel spec s) (kernel spec rest)

/-- The state-carrying propagated law: apply the chain kernel to the initial
law `μ`.  No fresh reset and no stationarity assumption between exchanges — the
intermediate law is carried verbatim into the remaining steps. -/
noncomputable def law (spec : ChainSpec N m r) (seq : List (ChainStep N m r))
    (μ : Dist (BernoulliLaplaceGeneral.BLState N m r)) :
    Dist (BernoulliLaplaceGeneral.BLState N m r) :=
  FiniteKernel.apply μ (kernel spec seq)

/-! ### Structural properties -/

/-- The empty chain is the identity kernel. -/
theorem kernel_nil (spec : ChainSpec N m r) :
    kernel spec [] = FiniteKernel.identity := rfl

/-- One step of a nonempty chain composes the step kernel with the tail kernel. -/
theorem kernel_cons (spec : ChainSpec N m r) (s : ChainStep N m r) (rest : List (ChainStep N m r)) :
    kernel spec (s :: rest) = FiniteKernel.comp (stepKernel spec s) (kernel spec rest) := rfl

/-- The one-step chain is exactly the certified per-step macro kernel. -/
theorem kernel_single (spec : ChainSpec N m r) (s : ChainStep N m r) :
    kernel spec [s] = stepKernel spec s := by
  simp only [kernel_cons, kernel_nil]
  exact FiniteKernel.comp_id_right (stepKernel spec s)

/-- The mixed-k kernel is literally the execution-order composition of the
per-step macro kernels (`compList`, matching the telescope convention in
`Shufflemath.Perturbation`): the head step runs first, then the tail. -/
theorem kernel_eq_compList (spec : ChainSpec N m r) (seq : List (ChainStep N m r)) :
    kernel spec seq =
      compList (seq.map (fun s => stepKernel spec s)) := by
  induction seq with
  | nil => rfl
  | cons s rest ih =>
    rw [kernel_cons, ih, List.map_cons]
    exact (Shufflemath.compList_cons _ _).symm

/-! ### Propagation laws (the no-restart / state-carrying theorems) -/

/-- The empty chain propagates the initial law unchanged. -/
theorem law_nil (spec : ChainSpec N m r) (μ : Dist (BernoulliLaplaceGeneral.BLState N m r)) :
    law spec [] μ = μ := by
  simp only [law, kernel_nil]
  exact FiniteKernel.apply_id_left μ

/-- **State-carrying / no-restart.**  The law after a nonempty chain is the
tail chain applied to the intermediate law after the head step — the
intermediate law is carried verbatim, not reset and not assumed stationary. -/
theorem law_cons (spec : ChainSpec N m r) (s : ChainStep N m r)
    (rest : List (ChainStep N m r)) (μ : Dist (BernoulliLaplaceGeneral.BLState N m r)) :
    law spec (s :: rest) μ =
      FiniteKernel.apply (FiniteKernel.apply μ (stepKernel spec s)) (kernel spec rest) := by
  simp only [law, kernel_cons]
  rw [← FiniteKernel.apply_comp]

/-- The one-step chain applies the certified macro kernel to the initial law. -/
theorem law_single (spec : ChainSpec N m r) (s : ChainStep N m r)
    (μ : Dist (BernoulliLaplaceGeneral.BLState N m r)) :
    law spec [s] μ = FiniteKernel.apply μ (stepKernel spec s) := by
  show FiniteKernel.apply μ (kernel spec [s]) = FiniteKernel.apply μ (stepKernel spec s)
  rw [kernel_single]

/-- **The state-carrying mass formula.**  The mass of the propagated law after
a nonempty chain is the intermediate-law-weighted sum of the tail kernel's row
masses: the carried state appears explicitly as the input of the tail chain. -/
theorem mass_law_cons (spec : ChainSpec N m r) (s : ChainStep N m r)
    (rest : List (ChainStep N m r)) (μ : Dist (BernoulliLaplaceGeneral.BLState N m r))
    (y : BernoulliLaplaceGeneral.BLState N m r) :
    Dist.mass (law spec (s :: rest) μ) y =
      Finset.sum Finset.univ (fun x =>
        Dist.mass (FiniteKernel.apply μ (stepKernel spec s)) x *
          Dist.mass (kernel spec rest x) y) := by
  rw [law_cons]
  exact FiniteKernel.apply_mass _ _ _

end ChainSpec
end MixedChain
end FiniteDeck
end Shufflemath
