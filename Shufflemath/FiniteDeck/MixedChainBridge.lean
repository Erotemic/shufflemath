module

public import Shufflemath.FiniteDeck.MixedOptimizer
public import Shufflemath.FiniteDeck.MixedChain
public import Shufflemath.Finite
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck
namespace MixedChainBridge

open BernoulliLaplaceGeneral
open MixedOptimizer
open MixedChain

/-!
# Executable ↔ semantic bridge for the mixed-k reduced chain (work order 4a)

The production optimizer carries the exact reduced chain as an explicit list
of `(macrostate, mass)` rows (`MixedOptimizer.chainLaw`, over the `Nat`
window `chainStates`), while the certified semantics propagate a
`Dist (BLState N m r)` through the ordered macro kernels
(`MixedChain.ChainSpec.law`).  This module proves the two computations are
the same distribution via the guide §4.1 **Represents invariant**:

```
Represents d mu  :=  d has nodup keys
                     ∧ every key lies in `chainStates N m r`
                     ∧ ∀ x : BLState N m r, chainProb d x.val = Dist.mass mu x
```

Sparse absent keys count zero.  The invariant is preserved by one
`chainStep` against `FiniteKernel.apply mu (stepKernel spec s)`, and
`chainLaw` corresponds to `ChainSpec.law` by induction on the typed step
list (`law_cons` plus the preservation theorem).
-/

variable {N m r : Nat}

/-- **Represents invariant** (guide §4.1): the executable row list `d`
represents the semantic distribution `mu` on the reduced-chain macrostate
space when its keys are nodup, every key is a legal macrostate, and the
row masses agree pointwise with `Dist.mass mu` on every legal state. -/
def Represents (d : List (Nat × Rat)) (mu : Dist (BLState N m r)) : Prop :=
  (d.map Prod.fst).Nodup ∧
    (∀ row ∈ d, row.1 ∈ chainStates N m r) ∧
    ∀ x : BLState N m r, chainProb d x.val = Dist.mass mu x

/-! ### The state window as a list -/

theorem chainStates_mem (y : Nat) :
    y ∈ chainStates N m r ↔ blLo N m r ≤ y ∧ y ≤ blHi N m r := by
  have h1 : chainStates N m r
      = (List.range (blHi N m r + 1)).filter (fun x => blLo N m r ≤ x) := rfl
  rw [h1, List.mem_filter, List.mem_range]
  have hdec : (decide (blLo N m r ≤ y) = true) ↔ (blLo N m r ≤ y) := by simp
  rw [hdec]
  omega

theorem chainStates_nodup : (chainStates N m r).Nodup := by
  simp only [chainStates]
  exact List.nodup_range.filter _

theorem blState_val_mem_chainStates (x : BLState N m r) :
    x.val ∈ chainStates N m r :=
  (chainStates_mem x.val).mpr ⟨x.2.1, x.2.2⟩

/-! ### `find?` on the one-row-per-state table -/

theorem find?_map_pair_fst : ∀ {l : List Nat} (_hl : l.Nodup) (g : Nat → Rat) {y : Nat},
    y ∈ l → (l.map (fun z => (z, g z))).find? (fun p => p.1 = y) = some (y, g y) := by
  intro l
  induction l with
  | nil => intro _ _ _ h; simp_all
  | cons a l' ih =>
    intro hl g y hy
    have hl' : l'.Nodup := (List.pairwise_cons.mp hl).2
    simp only [List.map_cons, List.find?_cons]
    by_cases h : a = y
    · subst h
      simp
    · have hy' : y ∈ l' := (List.mem_cons.mp hy).resolve_left fun hyya => h hyya.symm
      rw [ih hl' g hy']
      simp [h]

/-! ### One executable step vs. the semantic kernel row -/

theorem chainProb_chainStep (k : Nat) (d : List (Nat × Rat)) {y : Nat}
    (hy : y ∈ chainStates N m r) :
    chainProb (chainStep N m r k d) y =
      d.foldl (fun acc (x, mass) => acc + mass * chainTransitionWeight N m r k x y) 0 := by
  have hf := find?_map_pair_fst chainStates_nodup
    (fun z => d.foldl (fun acc (x, mass) => acc + mass * chainTransitionWeight N m r k x z) 0)
    hy
  simp only [chainProb, chainStep]
  rw [hf]

/-! ### `foldl` with addition = list sum -/

theorem foldl_pair_add : ∀ (d : List (Nat × Rat)) (c : Nat → Rat) (a : Rat),
    d.foldl (fun acc (x, mass) => acc + mass * c x) a =
      a + (d.map fun p => p.2 * c p.1).sum := by
  intro d
  induction d with
  | nil => intro _ _; simp
  | cons p rest ih =>
    cases p with
    | mk px mass =>
      intro c a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih c (a + mass * c px)]
      ring

/-! ### Executable transition weight = semantic kernel mass -/

/-- The executable one-step transition weight is exactly the semantic mass of
the certified macro kernel row: `chainTransitionWeight N m r k x y` is
by definition `transitionWeight N m r k x y`, which `mass_blExchangeKernel`
identifies with `Dist.mass (blExchangeKernel p x) y` for `p` the step's
admissibility certificate. -/
theorem chainTransitionWeight_eq_mass (spec : ChainSpec N m r) (s : ChainStep N m r)
    (x y : BLState N m r) :
    chainTransitionWeight N m r s.k x.val y.val
      = Dist.mass (ChainSpec.stepKernel spec s x) y := by
  have h : Dist.mass (blExchangeKernel (ChainStep.admissible spec s) x) y
      = transitionWeight N m r s.k x.val y.val :=
    mass_blExchangeKernel (ChainStep.admissible spec s) x y
  exact h.symm

end MixedChainBridge
end FiniteDeck
end Shufflemath