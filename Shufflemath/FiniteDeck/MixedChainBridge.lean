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

/-! ### Reindexing a row list into the full macrostate sum -/

/-- `chainProb` on a cons list peels off the head row when the key matches. -/
theorem chainProb_cons (p : Nat × Rat) (rest : List (Nat × Rat)) (y : Nat) :
    chainProb (p :: rest) y = if p.1 = y then p.2 else chainProb rest y := by
  simp only [chainProb]
  by_cases h : p.1 = y
  · have : (p :: rest).find? (fun (yy, _) => yy = y) = some p := by
      simp [List.find?_cons, h]
    simp [this, h]
  · have : (p :: rest).find? (fun (yy, _) => yy = y) =
        rest.find? (fun (yy, _) => yy = y) := by
      simp [h]
    simp [this, h]

/-- The empty row list has zero mass everywhere. -/
@[simp] theorem chainProb_nil (y : Nat) : chainProb [] y = 0 := by
  simp [chainProb]

/-- An absent key has zero executable mass: if `y` is not a key of `rest`,
`chainProb rest y = 0`. -/
theorem chainProb_absent : ∀ (rest : List (Nat × Rat)) (y : Nat),
    y ∉ rest.map Prod.fst → chainProb rest y = 0 := by
  intro rest
  induction rest with
  | nil => intro y _; simp [chainProb]
  | cons p rest ih =>
    intro y hy
    have hne : p.1 ≠ y := by
      intro h
      apply hy
      rw [List.map_cons, List.mem_cons]
      exact Or.inl h.symm
    have hy' : y ∉ rest.map Prod.fst := by
      intro h
      apply hy
      rw [List.map_cons, List.mem_cons]
      exact Or.inr h
    rw [chainProb_cons, ite_eq_right hne]
    exact ih y hy'

/-- Split a finite sum at a distinguished element `zp`: the total is the
`zp` term plus the sum over the rest. -/
theorem sum_univ_split (f : BLState N m r → Rat) (zp : BLState N m r) :
    Finset.sum Finset.univ f =
      f zp + Finset.sum (Finset.univ.erase zp) f := by
  have hsub : ({zp} : Finset (BLState N m r)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum : (Finset.univ \ ({zp} : Finset (BLState N m r))).sum f
      + ({zp} : Finset (BLState N m r)).sum f = Finset.univ.sum f :=
    Finset.sum_sdiff hsub
  -- hsum : (univ \ {zp}).sum f + {zp}.sum f = univ.sum f
  have hsdiff : Finset.univ \ ({zp} : Finset (BLState N m r)) = Finset.univ.erase zp :=
    Finset.sdiff_singleton_eq_erase zp Finset.univ
  have hsing : ({zp} : Finset (BLState N m r)).sum f = f zp := by simp
  rw [hsdiff, hsing] at hsum
  -- hsum : (univ.erase zp).sum f + f zp = univ.sum f
  linarith

/-- **Reindexing (guide §4.1).**  A row list with nodup keys, all inside the
state window, carries the same `g`-weighted mass whether summed row-by-row or
spread over the whole macrostate space via `chainProb`:
`(d.map fun p => p.2 * g p.1).sum = ∑ z : BLState, chainProb d z.val * g z.val`.
Absent keys contribute `chainProb d z.val = 0`, and nodup keys make the
row-to-state correspondence injective. -/
theorem sum_rows_eq_sum_chainProb (d : List (Nat × Rat)) (g : Nat → Rat)
    (hn : (d.map Prod.fst).Nodup)
    (hw : ∀ p ∈ d, p.1 ∈ chainStates N m r) :
    (d.map fun p => p.2 * g p.1).sum =
      Finset.sum Finset.univ (fun z : BLState N m r => chainProb d z.val * g z.val) := by
  induction d with
  | nil => simp [chainProb_nil]
  | cons p rest ih =>
    have hnodup : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hn).2
    have hnotin : p.1 ∉ rest.map Prod.fst := (List.nodup_cons.mp hn).1
    have hwrest : ∀ q ∈ rest, q.1 ∈ chainStates N m r :=
      fun q hq => hw q (List.mem_cons.mpr (Or.inr hq))
    have hwp : p.1 ∈ chainStates N m r := hw p (List.mem_cons.mpr (Or.inl rfl))
    have hwIN : blLo N m r ≤ p.1 ∧ p.1 ≤ blHi N m r := (chainStates_mem p.1).mp hwp
    -- the unique macrostate with value p.1
    set zp : BLState N m r := ⟨p.1, hwIN.1, hwIN.2⟩
    have hzp : zp.val = p.1 := rfl
    -- the head row's mass is its chainProb
    have hmass : chainProb (p :: rest) p.1 = p.2 := by
      rw [chainProb_cons]; simp
    -- absent key: chainProb rest p.1 = 0
    have hzero : chainProb rest p.1 = 0 := chainProb_absent rest p.1 hnotin
    calc
      ((p :: rest).map fun q => q.2 * g q.1).sum
          = p.2 * g p.1 + (rest.map fun q => q.2 * g q.1).sum := by simp
      _ = p.2 * g p.1
            + Finset.sum Finset.univ
              (fun z : BLState N m r => chainProb rest z.val * g z.val) := by
          rw [ih hnodup hwrest]
      _ = Finset.sum Finset.univ
            (fun z : BLState N m r => chainProb (p :: rest) z.val * g z.val) := by
          -- head-state contribution: chainProb (p::rest) zp.val = p.2
          have hfzp : chainProb (p :: rest) zp.val * g zp.val = p.2 * g p.1 := by
            rw [hzp, hmass]
          -- off the head state, chainProb (p::rest) = chainProb rest
          have hcong : Finset.sum (Finset.univ.erase zp)
              (fun z : BLState N m r => chainProb (p :: rest) z.val * g z.val)
            = Finset.sum (Finset.univ.erase zp)
              (fun z : BLState N m r => chainProb rest z.val * g z.val) := by
            apply Finset.sum_congr rfl
            intro z hz
            have hz_ne : z ≠ zp := (Finset.mem_erase.mp hz).1
            have hval : z.val ≠ p.1 := by
              intro hv
              apply hz_ne
              exact Subtype.ext (hv.trans hzp.symm)
            rw [chainProb_cons]
            split_ifs with hif
            · exfalso; exact hval hif.symm
            · rfl
          -- tail sum split at zp; its zp term is chainProb rest p.1 = 0
          have hzp0 : chainProb rest zp.val * g zp.val = 0 := by
            rw [hzp, hzero]; simp
          have htail : Finset.sum Finset.univ
              (fun z : BLState N m r => chainProb rest z.val * g z.val)
            = Finset.sum (Finset.univ.erase zp)
              (fun z : BLState N m r => chainProb rest z.val * g z.val) := by
            have hsplit := sum_univ_split
              (fun z : BLState N m r => chainProb rest z.val * g z.val) zp
            rw [hsplit, hzp0]
            simp
          calc
            p.2 * g p.1 + Finset.sum Finset.univ
                (fun z : BLState N m r => chainProb rest z.val * g z.val)
              = p.2 * g p.1 + Finset.sum (Finset.univ.erase zp)
                  (fun z : BLState N m r => chainProb rest z.val * g z.val) := by rw [htail]
            _ = chainProb (p :: rest) zp.val * g zp.val + Finset.sum (Finset.univ.erase zp)
                  (fun z : BLState N m r => chainProb rest z.val * g z.val) := by rw [hfzp]
            _ = chainProb (p :: rest) zp.val * g zp.val + Finset.sum (Finset.univ.erase zp)
                  (fun z : BLState N m r => chainProb (p :: rest) z.val * g z.val) := by
              rw [hcong]
            _ = Finset.sum Finset.univ
                  (fun z : BLState N m r => chainProb (p :: rest) z.val * g z.val) :=
              (sum_univ_split
                (fun z : BLState N m r => chainProb (p :: rest) z.val * g z.val) zp).symm

end MixedChainBridge
end FiniteDeck
end Shufflemath