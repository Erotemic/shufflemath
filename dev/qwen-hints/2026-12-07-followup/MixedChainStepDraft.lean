/-
Uncompiled operator proof sketch, based on HEAD 51574673c4a3.
Do not import this into Shufflemath as a trusted proof or use an admission.
Elaborate one theorem at a time, move verified lemmas into MixedChainBridge,
and keep the existing Represents definition and actual chainStep/chainLaw.
Names and tactics may need repair against the pinned Mathlib; the statements
are intentional. The list induction avoids constructing dependent list maps.
-/
import Shufflemath.FiniteDeck.MixedChainBridge

open scoped BigOperators
open Shufflemath Shufflemath.FiniteDeck
open Shufflemath.BernoulliLaplaceGeneral
open Shufflemath.FiniteDeck.MixedOptimizer
open Shufflemath.FiniteDeck.MixedChain
open Shufflemath.FiniteDeck.MixedChainBridge

namespace MixedChainStepDraft
variable {N m r : Nat}

-- 1. Establish these lookup identities before touching the kernel.
theorem lookup_cons (a : Nat × Rat) (d : List (Nat × Rat)) (y : Nat) :
    chainProb (a :: d) y = if a.1 = y then a.2 else chainProb d y := by
  cases a with
  | mk k w =>
    by_cases h : k = y <;> simp [chainProb, List.find?_cons, h]

theorem lookup_absent (d : List (Nat × Rat)) (y : Nat)
    (h : y ∉ d.map Prod.fst) : chainProb d y = 0 := by
  induction d with
  | nil => rfl
  | cons a rest ih =>
    have hne : a.1 ≠ y := by
      intro he
      apply h
      simp [he]
    have hrest : y ∉ rest.map Prod.fst := by
      intro hy
      apply h
      simp [hy]
    rw [lookup_cons, if_neg hne, ih hrest]

-- 2. Main mathematical bottleneck: a sparse list sum equals the full sum.
-- Every key is legal and unique; zero-valued rows and absent keys are fine.
theorem sparse_sum (d : List (Nat × Rat))
    (hnd : (d.map Prod.fst).Nodup)
    (hlegal : ∀ row ∈ d, row.1 ∈ chainStates N m r)
    (c : Nat → Rat) :
    (d.map (fun p => p.2 * c p.1)).sum =
      ∑ x : BLState N m r, chainProb d x.val * c x.val := by
  classical
  induction d with
  | nil => simp [chainProb]
  | cons a rest ih =>
    have hn : a.1 ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
      simpa only [List.map_cons, List.nodup_cons] using hnd
    have hl : ∀ row ∈ rest, row.1 ∈ chainStates N m r := by
      intro row hr
      exact hlegal row (List.mem_cons_of_mem _ hr)
    let x0 : BLState N m r := ⟨a.1, (chainStates_mem a.1).mp
      (hlegal a (by simp))⟩
    have hz : chainProb rest a.1 = 0 := lookup_absent rest a.1 hn.1
    have hpoint (x : BLState N m r) :
        chainProb (a :: rest) x.val * c x.val =
          chainProb rest x.val * c x.val +
            (if x = x0 then a.2 * c a.1 else 0) := by
      rw [lookup_cons]
      by_cases hx : x = x0
      · subst x
        change (if a.1 = a.1 then a.2 else chainProb rest a.1) * c a.1 =
          chainProb rest a.1 * c a.1 + (if x0 = x0 then a.2 * c a.1 else 0)
        simp [hz]
      · have hne : a.1 ≠ x.val := by
          intro he
          apply hx
          exact Subtype.ext he.symm
        simp [hne, hx]
    have hs : (∑ x : BLState N m r, (if x = x0 then a.2 * c a.1 else 0)) =
        a.2 * c a.1 := by simp
    calc
      _ = a.2 * c a.1 + (rest.map (fun p => p.2 * c p.1)).sum := rfl
      _ = a.2 * c a.1 + ∑ x : BLState N m r, chainProb rest x.val * c x.val := by
        rw [ih hn.2 hl]
      _ = ∑ x : BLState N m r, chainProb (a :: rest) x.val * c x.val := by
        rw [Finset.sum_congr rfl (fun x _ => hpoint x), Finset.sum_add_distrib, hs]
        ring

-- 3. Once sparse_sum compiles, the one-step bridge is mostly rewriting.
theorem represents_step (spec : ChainSpec N m r) (s : ChainStep N m r)
    (d : List (Nat × Rat)) (mu : Dist (BLState N m r)) (h : Represents d mu) :
    Represents (chainStep N m r s.k d) (FiniteKernel.apply mu (ChainSpec.stepKernel spec s)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [chainStep, List.map_map, Function.comp_def] using
      (chainStates_nodup : (chainStates N m r).Nodup)
  · intro row hr
    unfold chainStep at hr
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hr
    rw [← he]
    exact hy
  · intro y
    rw [chainProb_chainStep s.k d (blState_val_mem_chainStates y), foldl_pair_add, zero_add]
    rw [sparse_sum d h.1 h.2.1 (fun x => chainTransitionWeight N m r s.k x y.val)]
    rw [FiniteKernel.apply_mass]
    apply Finset.sum_congr rfl
    intro x _
    rw [h.2.2 x, chainTransitionWeight_eq_mass spec s x y]

-- 4. Lift from one step to the actual production list recurrence.
theorem represents_law (spec : ChainSpec N m r) (seq : List (ChainStep N m r))
    (d : List (Nat × Rat)) (mu : Dist (BLState N m r)) (h : Represents d mu) :
    Represents (chainLaw N m r (seq.map ChainStep.k) d) (ChainSpec.law spec seq mu) := by
  induction seq generalizing d mu with
  | nil => simpa [chainLaw, ChainSpec.law_nil] using h
  | cons s rest ih =>
    rw [List.map_cons, chainLaw, ChainSpec.law_cons]
    exact ih _ _ (represents_step spec s d mu h)

end MixedChainStepDraft
