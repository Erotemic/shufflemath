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
      simp [h]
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

/-! ### One executable step preserves `Represents` -/

/-- Mapping `y ↦ (y, f y)` and taking first projections is the identity. -/
theorem map_fst_pair {α : Type*} (l : List α) (f : α → Rat) :
    (l.map (fun y => (y, f y))).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons a l' ih => simp [List.map_cons, ih]

/-- Pointwise agreement on the list's elements gives equal maps. -/
theorem map_congr_of_mem {α β : Type*} (l : List α) (f g : α → β)
    (h : ∀ x ∈ l, f x = g x) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l' ih =>
    simp only [List.map_cons]
    congr 1
    · exact h a (List.mem_cons.mpr (Or.inl rfl))
    · exact ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))

/-- The executable step produces exactly one row per legal macrostate: its
keys are the whole window `chainStates N m r`. -/
theorem chainStep_keys (k : Nat) (d : List (Nat × Rat)) :
    (chainStep N m r k d).map Prod.fst = chainStates N m r := by
  rw [chainStep]
  exact map_fst_pair _ _

theorem chainStep_nodup (k : Nat) (d : List (Nat × Rat)) :
    ((chainStep N m r k d).map Prod.fst).Nodup := by
  rw [chainStep_keys]
  exact chainStates_nodup

theorem chainStep_window (k : Nat) (d : List (Nat × Rat)) :
    ∀ row ∈ chainStep N m r k d, row.1 ∈ chainStates N m r := by
  intro row hrow
  simp only [chainStep, List.mem_map] at hrow
  rcases hrow with ⟨y, hy, rfl⟩
  exact hy

/-- **Preservation of the Represents invariant (guide §4.1).**  One
executable exchange step against the row list `d` corresponds to pushing the
represented distribution `mu` through the certified macro kernel
`ChainSpec.stepKernel spec s`: the stepped list again represents, now
`FiniteKernel.apply mu (stepKernel spec s)`. -/
theorem chainStep_preserves_Represents (spec : ChainSpec N m r) (s : ChainStep N m r)
    (d : List (Nat × Rat)) (mu : Dist (BLState N m r))
    (h : Represents d mu) :
    Represents (chainStep N m r s.k d)
      (FiniteKernel.apply mu (ChainSpec.stepKernel spec s)) := by
  refine ⟨chainStep_nodup s.k d, chainStep_window s.k d, ?_⟩
  intro x
  set K := ChainSpec.stepKernel spec s
  -- Kernel-row mass at `x`, extended by `0` off the legal window so it is
  -- total on `Nat`; rows and `BLState` values all lie inside the window.
  set g : Nat → Rat := fun z =>
    if hz : blLo N m r ≤ z ∧ z ≤ blHi N m r then
      Dist.mass (K ⟨z, hz.1, hz.2⟩) x
    else 0
  -- On legal rows the extension equals the executable transition weight.
  have hg_row : ∀ p ∈ d, g p.1 = chainTransitionWeight N m r s.k p.1 x.val := by
    intro p hp
    have hwin := (chainStates_mem p.1).mp (h.2.1 p hp)
    simp only [g]
    rw [dite_eq_left hwin]
    exact (chainTransitionWeight_eq_mass spec s ⟨p.1, hwin.1, hwin.2⟩ x).symm
  -- On legal states the extension equals the certified kernel-row mass.
  have hg_state : ∀ z : BLState N m r, g z.val = Dist.mass (K z) x := by
    intro z
    have hwin := (chainStates_mem z.val).mp (blState_val_mem_chainStates z)
    simp only [g]
    rw [dite_eq_left hwin]
    have hsub : (⟨z.val, hwin.1, hwin.2⟩ : BLState N m r) = z := Subtype.ext rfl
    rw [hsub]
  calc
    chainProb (chainStep N m r s.k d) x.val
      = d.foldl (fun acc (y, mass) =>
          acc + mass * chainTransitionWeight N m r s.k y x.val) 0 :=
        chainProb_chainStep s.k d (blState_val_mem_chainStates x)
    _ = (d.map fun p => p.2 * chainTransitionWeight N m r s.k p.1 x.val).sum := by
        have hf := foldl_pair_add d (fun z => chainTransitionWeight N m r s.k z x.val) 0
        simpa using hf
    _ = (d.map fun p => p.2 * g p.1).sum := by
        congr 1
        exact map_congr_of_mem d
          (fun p => p.2 * chainTransitionWeight N m r s.k p.1 x.val)
          (fun p => p.2 * g p.1)
          (fun p hp => by rw [hg_row p hp])
    _ = Finset.sum Finset.univ
          (fun z : BLState N m r => chainProb d z.val * g z.val) :=
        sum_rows_eq_sum_chainProb d g h.1 h.2.1
    _ = Finset.sum Finset.univ
          (fun z : BLState N m r => Dist.mass mu z * Dist.mass (K z) x) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [h.2.2 z, hg_state z]
    _ = Dist.mass (FiniteKernel.apply mu K) x :=
        (FiniteKernel.apply_mass mu K x).symm

/-! ### `chainLaw` corresponds to `ChainSpec.law` by typed-list induction -/

/-- **Chain-law correspondence (guide §4.1).**  For a typed step list, the
executable row-list iteration `chainLaw` over the exchange sizes `s.k`
represents the semantic propagated law `ChainSpec.law`: if `d` represents
`mu`, then `chainLaw` over `steps.map ChainStep.k` represents
`ChainSpec.law spec steps mu`. -/
theorem chainLaw_represents (spec : ChainSpec N m r) :
    ∀ (steps : List (ChainStep N m r)) (d : List (Nat × Rat))
      (mu : Dist (BLState N m r)),
      Represents d mu →
      Represents (chainLaw N m r (steps.map ChainStep.k) d)
        (ChainSpec.law spec steps mu) := by
  intro steps
  induction steps with
  | nil =>
    intro d mu h
    have e1 : (List.map ChainStep.k ([] : List (ChainStep N m r))) = [] := rfl
    have e2 : chainLaw N m r [] d = d := rfl
    have e3 : ChainSpec.law spec [] mu = mu := ChainSpec.law_nil spec mu
    rw [e1, e2, e3]
    exact h
  | cons s rest ih =>
    intro d mu h
    -- one executable step = one semantic kernel application
    have hstep : Represents (chainStep N m r s.k d)
        (FiniteKernel.apply mu (ChainSpec.stepKernel spec s)) :=
      chainStep_preserves_Represents spec s d mu h
    -- the tail chain from the intermediate law (induction hypothesis)
    have hrec := ih (chainStep N m r s.k d)
      (FiniteKernel.apply mu (ChainSpec.stepKernel spec s)) hstep
    -- executable side: one step of `chainLaw` over the mapped list
    have hexec : chainLaw N m r ((s :: rest).map ChainStep.k) d
        = chainLaw N m r (rest.map ChainStep.k) (chainStep N m r s.k d) := by
      simp only [List.map_cons, chainLaw]
    -- semantic side: state-carrying `law_cons`, tail law as an application
    have hsem : ChainSpec.law spec (s :: rest) mu
        = ChainSpec.law spec rest
          (FiniteKernel.apply mu (ChainSpec.stepKernel spec s)) := by
      rw [ChainSpec.law_cons]
      rfl
    rw [hexec, hsem]
    exact hrec

/-! ### Typed step lists from candidate exchange sequences (guide §4.1) -/

/-- The typed `ChainStep` list built from a candidate exchange sequence,
 given a per-size legality witness `0 < k ∧ k ≤ m ∧ k ≤ N - m`.  This is the
 typed companion of `MixedCandidate.seq` used by the semantic bridge. -/
def chainStepsOf (seq : List Nat)
    (hlegal : ∀ k ∈ seq, 0 < k ∧ k ≤ m ∧ k ≤ N - m) :
    List (ChainStep N m r) :=
  List.pmap (fun k hk =>
    { k := k, hk0 := hk.1, hkm := hk.2.1, hknm := hk.2.2 })
    seq hlegal

/-- Once a row list has keys exactly the window, any `chainLaw` iteration over
 it again has keys exactly the window: the first executable step already
 covers `chainStates N m r` (independently of the input), and later steps
 preserve that. -/
theorem chainLaw_keys_window :
    ∀ (rest : List Nat) (e : List (Nat × Rat)),
      (e.map Prod.fst = chainStates N m r) →
      ((chainLaw N m r rest e).map Prod.fst = chainStates N m r) := by
  intro rest
  induction rest with
  | nil => intro e he; exact he
  | cons k rest ih =>
    intro e _he
    have h1 : chainLaw N m r (k :: rest) e
        = chainLaw N m r rest (chainStep N m r k e) := rfl
    rw [h1]
    exact ih (chainStep N m r k e) (chainStep_keys k e)

/-- **Keys of the executable candidate law (guide §4.1, subtask 4.1).**  The
 row list `chainLaw N m r seq [(m, 1)]` of a candidate exchange sequence has
 nodup keys lying in the state window: for a nonempty sequence the keys are
 the whole window, and for the empty sequence they are the legal start `m`. -/
theorem chainLaw_seq_keys (seq : List Nat) (hm : m ∈ chainStates N m r) :
    ((chainLaw N m r seq [(m, (1 : Rat))]).map Prod.fst).Nodup ∧
      (∀ row ∈ chainLaw N m r seq [(m, (1 : Rat))], row.1 ∈ chainStates N m r) := by
  cases seq with
  | nil =>
    have h0 : chainLaw N m r [] [(m, (1 : Rat))] = [(m, (1 : Rat))] := rfl
    rw [h0]
    constructor
    · simp
    · intro row hrow
      simp at hrow
      subst hrow
      exact hm
  | cons k rest =>
    have h1 : chainLaw N m r (k :: rest) [(m, (1 : Rat))]
        = chainLaw N m r rest (chainStep N m r k [(m, (1 : Rat))]) := rfl
    have hwin : (chainLaw N m r rest (chainStep N m r k [(m, (1 : Rat))])).map Prod.fst
        = chainStates N m r :=
      chainLaw_keys_window rest (chainStep N m r k [(m, (1 : Rat))])
        (chainStep_keys k [(m, (1 : Rat))])
    rw [h1]
    constructor
    · rw [hwin]; exact chainStates_nodup
    · intro row hrow
      have hmem : row.1 ∈ (chainLaw N m r rest (chainStep N m r k [(m, (1 : Rat))])).map Prod.fst :=
        List.mem_map_of_mem hrow
      rw [hwin] at hmem
      exact hmem

/-! ### Exact TV correspondence scaffolding (guide §4.1, tail) -/

/-- `foldl` accumulating `f` from `0` is the list sum of `f`. -/
theorem foldl_add_eq_sum (l : List Nat) (f : Nat → Rat) :
    l.foldl (fun acc y => acc + f y) 0 = (l.map f).sum := by
  have key : ∀ (l : List Nat) (acc : Rat),
      l.foldl (fun acc y => acc + f y) acc = acc + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l' ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (acc + f a)]
      ring
  simpa using key l 0

/-- The executable window list, as a Finset, is exactly the macrostate
interval `stateFinset`. -/
theorem chainStates_toFinset :
    (chainStates N m r).toFinset = stateFinset N m r := by
  ext y
  simp only [List.mem_toFinset, chainStates_mem, stateFinset, Finset.mem_Icc]

/-! ### Legality of the deterministic start (guide §4.1 start fix) -/

/-- The deterministic start `m` used by `reducedChainTV` is a legal
macrostate exactly when `m ≤ r`: the window's upper bound is `min m r`,
while the lower bound `max (r - (N - m)) 0 ≤ m` follows automatically
from `r ≤ N`. The Commander original-owner case `r = m` is therefore
always legal; a general wrapper needs the explicit guard `m ≤ r` (or an
explicitly legal start), which the exact TV correspondence carries as the
hypothesis `m ∈ chainStates N m r`. The executable arithmetic and the
closed acceptance pins are untouched. -/
theorem start_mem_chainStates_iff (spec : ChainSpec N m r) :
    m ∈ chainStates N m r ↔ m ≤ r := by
  rw [chainStates_mem]
  constructor
  · rintro ⟨-, hhi⟩
    rw [blHi_def] at hhi
    exact le_trans hhi (Nat.min_le_right m r)
  · intro hmr
    have hrN := spec.hrN
    refine ⟨?lo, ?hi⟩
    · rw [blLo_def, max_le_iff]
      constructor
      · omega
      · exact Nat.zero_le m
    · rw [blHi_def]
      exact Nat.le_min.mpr ⟨Nat.le_refl m, hmr⟩

/-- The deterministic start `x = m` (when legal) is represented by the
one-row executable law `[(m, 1)]` as the semantic point mass. -/
theorem represents_pointMass_single (hm : m ∈ chainStates N m r) :
    Represents [(m, (1 : Rat))]
      (Dist.pointMass (⟨m, (chainStates_mem m).mp hm⟩ : BLState N m r)) := by
  refine ⟨?nodup, ?keys, ?pointwise⟩
  · simp
  · intro row hrow
    simp at hrow
    subst hrow
    exact hm
  · intro x
    let z : BLState N m r := ⟨m, (chainStates_mem m).mp hm⟩
    have hzv : z.val = m := rfl
    have hmu : Dist.mass (Dist.pointMass z) x = if x = z then 1 else 0 := by simp
    rw [hmu]
    by_cases h : m = x.val
    · have hxe : x = z := Subtype.ext (by rw [hzv]; exact h.symm)
      rw [hxe, hzv]
      simp [chainProb]
    · have hxn : x ≠ z := by
        intro hc
        apply h
        rw [hc, hzv]
      simp [chainProb, h, hxn]

/-- The executable law of `steps` represents the semantic propagated law
from the deterministic start, so their masses agree pointwise. -/
theorem chainLaw_mass_eq (spec : ChainSpec N m r) (steps : List (ChainStep N m r))
    (hm : m ∈ chainStates N m r) (x : BLState N m r) :
    chainProb (chainLaw N m r (steps.map ChainStep.k) [(m, (1 : Rat))]) x.val =
      Dist.mass (ChainSpec.law spec steps
        (Dist.pointMass (⟨m, (chainStates_mem m).mp hm⟩ : BLState N m r))) x :=
  (chainLaw_represents spec steps [(m, (1 : Rat))]
    (Dist.pointMass (⟨m, (chainStates_mem m).mp hm⟩ : BLState N m r))
    (represents_pointMass_single hm)).2.2 x

/-- **Exact TV correspondence (scalar form).** The executable reduced-chain
total variation of a typed step list equals half the `L1` distance, summed
over the whole macrostate space, between the semantic propagated law from
the legal deterministic start `m` and the hypergeometric stationary mass.
This is the re-indexed body of `Dist.tv` against `blStationaryDist`; any
`ExchangeAdmissible` with the same `N m r` packages the right-hand sum as
a genuine `Dist`. -/
theorem reducedChainTV_eq_half_abs_sum (spec : ChainSpec N m r)
    (steps : List (ChainStep N m r)) (hm : m ∈ chainStates N m r) :
    reducedChainTV N m r (steps.map ChainStep.k) =
      (1 / 2 : Rat) *
        Finset.sum Finset.univ (fun x : BLState N m r =>
          |Dist.mass (ChainSpec.law spec steps
              (Dist.pointMass (⟨m, (chainStates_mem m).mp hm⟩ : BLState N m r))) x
            - blStationary N m r x|) := by
  have hmass : ∀ x : BLState N m r,
      chainProb (chainLaw N m r (steps.map ChainStep.k) [(m, (1 : Rat))]) x.val =
        Dist.mass (ChainSpec.law spec steps
          (Dist.pointMass (⟨m, (chainStates_mem m).mp hm⟩ : BLState N m r))) x :=
    fun x => chainLaw_mass_eq spec steps hm x
  have hstat : ∀ x : BLState N m r,
      chainStationary N m r x.val = blStationary N m r x := fun _ => rfl
  have hreindex :
      ((chainStates N m r).foldl
          (fun acc y => acc + |chainProb (chainLaw N m r (steps.map ChainStep.k) [(m, (1 : Rat))]) y
            - chainStationary N m r y|) 0)
      = Finset.sum Finset.univ (fun x : BLState N m r =>
          |chainProb (chainLaw N m r (steps.map ChainStep.k) [(m, (1 : Rat))]) x.val
            - chainStationary N m r x.val|) := by
    rw [foldl_add_eq_sum, (List.sum_toFinset _ chainStates_nodup).symm, chainStates_toFinset]
    symm
    apply Finset.sum_bij (fun (x : BLState N m r) (_ : x ∈ Finset.univ) => x.val)
    · intro x _
      simp only [stateFinset, Finset.mem_Icc]
      exact ⟨x.2.1, x.2.2⟩
    · intro x1 _ x2 _ h12
      exact Subtype.coe_injective h12
    · intro z hz
      simp only [stateFinset, Finset.mem_Icc] at hz
      exact ⟨⟨z, hz⟩, Fintype.complete _, rfl⟩
    · intro x _
      rfl
  have hpt : Finset.sum Finset.univ (fun x : BLState N m r =>
      |chainProb (chainLaw N m r (steps.map ChainStep.k) [(m, (1 : Rat))]) x.val
        - chainStationary N m r x.val|)
      = Finset.sum Finset.univ (fun x : BLState N m r =>
        |Dist.mass (ChainSpec.law spec steps
            (Dist.pointMass (⟨m, (chainStates_mem m).mp hm⟩ : BLState N m r))) x
          - blStationary N m r x|) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hmass x, hstat x]
  calc
    reducedChainTV N m r (steps.map ChainStep.k)
    _ = ((chainStates N m r).foldl
          (fun acc y => acc + |chainProb (chainLaw N m r (steps.map ChainStep.k) [(m, (1 : Rat))]) y
            - chainStationary N m r y|) 0) / 2 := by simp [reducedChainTV]
    _ = (Finset.sum Finset.univ (fun x : BLState N m r =>
          |chainProb (chainLaw N m r (steps.map ChainStep.k) [(m, (1 : Rat))]) x.val
            - chainStationary N m r x.val|)) / 2 := by rw [hreindex]
    _ = (Finset.sum Finset.univ (fun x : BLState N m r =>
          |Dist.mass (ChainSpec.law spec steps
              (Dist.pointMass (⟨m, (chainStates_mem m).mp hm⟩ : BLState N m r))) x
            - blStationary N m r x|)) / 2 := by rw [hpt]
    _ = (1 / 2 : Rat) * Finset.sum Finset.univ (fun x : BLState N m r =>
          |Dist.mass (ChainSpec.law spec steps
              (Dist.pointMass (⟨m, (chainStates_mem m).mp hm⟩ : BLState N m r))) x
            - blStationary N m r x|) := by ring

end MixedChainBridge
end FiniteDeck
end Shufflemath