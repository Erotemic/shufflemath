module

public import Mathlib.Tactic

public import Shufflemath.FiniteDeck.GeneralOptimizer

public meta import Shufflemath.FiniteDeck.GeneralOptimizer

/-!
# Executable general search: zero-exchange removal and the two-pile instance

This module turns the repaired arbitrary-pile optimizer of
`Shufflemath/FiniteDeck/GeneralOptimizer.lean` into an **executable search** on
a genuinely nontrivial manageable non-Commander domain (operator review
2026-12-11 §3):

1. **Zero-exchange removal** (`gen_zeroRemove`): every exchange schedule has a
   zero-free subsequence realizing the same histogram-table law, of no greater
   length.  At exchange size `0` the profile enumeration is the single zero
   profile, the exchange update is the identity on tables, and the row merge
   only appends fresh keys — so a zero step acts as the identity on the table
   law.  Under nonnegative costs this is a proven search reduction: zero steps
   are removable without changing the certified budget's histogram term.

2. **The two-pile six-card instance** (`n = (3, 3)`, `maxLen = 8`, `maxK = 1`,
   `maxR = 14`, `eps = 1/1000`): the reduced search domain pairs zero-free
   sequences of length `≤ 8` over the two-pile alphabet with the riffle vectors
   whose pile telescope passes the cutoff — `3066` candidates, executable by
   the generic production fold.  Every feasible full-domain candidate
   (`19{,}660{,}725` candidates) has a reduced-domain feasible competitor of no
   greater declared cost (`twoPile_reduce`), so the fold's selection is optimal
   over the **full** operational domain (`twoPile_selected`), and the selected
   candidate's literal physical kernel drives the deck from every start to
   total variation below `1/1000` via the certified-budget soundness theorem —
   same candidate, same operational semantics throughout.

The reduction uses only proven structure: zero-step removal preserves the table
law (hence the certified budget, whose telescope part depends only on the
riffle counts), and the histogram TV is nonnegative (it is the total variation
of the certificate's distribution run, `gen_histTV_cert_eq` + `Dist.tv_nonneg`),
so feasibility forces the telescope below the cutoff.  No prefix is pruned for
having a large current TV, and the astronomical raw domains are not enumerated.
-/

set_option linter.style.haveILetI false

@[expose]
public section

open Shufflemath
open Shufflemath.FiniteDeck
open Shufflemath.FiniteDeck.GeneralOptimizer

namespace Shufflemath
namespace FiniteDeck

section ZeroRemoval

variable {p c : Nat}

/-- At exchange size 0, the profile enumeration is the single zero profile. -/
theorem genEnumProfilesAux_zero (m : Nat) :
    genEnumProfilesAux 0 m = [fun _ : Fin m => (0 : Fin 1)] := by
  induction m with
  | zero =>
      have h1 : genEnumProfilesAux 0 0 = [Fin.elim0] := rfl
      rw [h1]
      congr 1
      funext i
      exact absurd i.isLt (Nat.not_lt_zero _)
  | succ m' ih =>
      have h1 : ([fun _ : Fin m' => (0 : Fin 1)] : List (Fin m' → Fin 1)).flatMap
          (fun f => (List.finRange 1).map fun v => genExtendProfile f v)
          = [genExtendProfile (fun _ : Fin m' => (0 : Fin 1)) (0 : Fin 1)] := by
        rfl
      have h2 : genEnumProfilesAux 0 (m' + 1)
          = (genEnumProfilesAux 0 m').flatMap
            (fun f => (List.finRange 1).map fun v => genExtendProfile f v) := rfl
      rw [h2, ih, h1]
      congr 1
      funext i
      rw [genExtendProfile_apply]
      split <;> rfl

/-- At exchange size 0, the bounded-profile list is the single zero profile. -/
theorem genExecProfilesList_zero (src : Fin c → Nat) :
    genExecProfilesList src 0 = [fun _ : Fin c => (0 : Fin 1)] := by
  have h3 : genExecProfilesList src 0
      = (genEnumProfilesAux 0 c).filter
        (fun a => decide ((∑ h, (a h).val = 0 ∧ ∀ h, (a h).val ≤ src h))) := rfl
  rw [h3, genEnumProfilesAux_zero]
  simp

/-- The zero-profile exchange update is the identity on tables. -/
theorem genExecUpdate_zero (H : Fin p → Fin c → Nat) (i j : Fin p) :
    genExecUpdate H i j (fun _ => (0 : Fin 1)) (fun _ => (0 :Fin 1)) = H := by
  funext l
  funext h
  by_cases hli : l = i
  · simp [genExecUpdate, hli]
  · by_cases hlj : l = j
    · subst hlj
      simp [genExecUpdate, hli]
    · simp [genExecUpdate, hli, hlj]

/-- At exchange size 0 the step's row list is the single identity row. -/
theorem genExecStepRowPairs_zero (H : Fin p → Fin c → Nat) (w : Rat) (i j : Fin p) :
    genExecStepRowPairs H w i j 0
      = [((H, w) : (Fin p → Fin c → Nat) × Rat)] := by
  simp only [genExecStepRowPairs, genExecProfilesList_zero]
  have hprod : ([fun _ : Fin c => (0 : Fin 1)] : List (BoundedProfile c 0)).product
      ([fun _ : Fin c => (0 : Fin 1)] : List (BoundedProfile c 0))
      = [(((fun _ : Fin c => (0 : Fin 1)), (fun _ : Fin c => (0 : Fin 1))) :
          (BoundedProfile c 0) × (BoundedProfile c 0))] := by
    simp [List.product]
  rw [hprod, List.map_singleton]
  congr 1
  refine Prod.ext ?_ ?_
  · exact genExecUpdate_zero H i j
  · simp [genExecNumerator, genExecDenom]

/-- A fresh-key row appends to the table. -/
theorem genExecMergeRow_append (row : (Fin p → Fin c → Nat) × Rat)
    (d : List ((Fin p → Fin c → Nat) × Rat))
    (hnd : row.1 ∉ d.map Prod.fst) :
    genExecMergeRow row d = d ++ [row] := by
  induction d with
  | nil => rfl
  | cons r rs ih =>
      have hnot : ¬(r.1 = row.1) := by
        intro h
        have hmem : row.1 ∈ (r :: rs).map Prod.fst := by
          rw [List.map_cons, List.mem_cons]
          exact Or.inl h.symm
        exact hnd hmem
      have hrs : row.1 ∉ rs.map Prod.fst := by
        intro h
        have hmem : row.1 ∈ (r :: rs).map Prod.fst := by
          rw [List.map_cons, List.mem_cons]
          exact Or.inr h
        exact hnd hmem
      simp only [genExecMergeRow, List.cons_append]
      rw [ite_eq_right hnot, ih hrs]

/-- A singleton merge appends. -/
theorem genExecMergeAll_singleton_append (row : (Fin p → Fin c → Nat) × Rat)
    (d : List ((Fin p → Fin c → Nat) × Rat))
    (hnd : row.1 ∉ d.map Prod.fst) :
    genExecMergeAll [row] d = d ++ [row] := by
  have h : genExecMergeAll [row] d = genExecMergeRow row d := by
    simp only [genExecMergeAll, List.foldl_cons, List.foldl_nil]
  rw [h, genExecMergeRow_append row d hnd]

/-- Zero-step fold: every row is fresh, so the fold just appends. -/
theorem genExecStepRows_zero_aux (i j : Fin p)
    (ls : List ((Fin p → Fin c → Nat) × Rat)) :
    ∀ (acc : List ((Fin p → Fin c → Nat) × Rat)),
      (acc.map Prod.fst).Nodup →
      (ls.map Prod.fst).Nodup →
      (∀ x ∈ ls, x.1 ∉ acc.map Prod.fst) →
      List.foldl (fun (a : List ((Fin p → Fin c → Nat) × Rat))
          (row : (Fin p → Fin c → Nat) × Rat) =>
          genExecMergeAll (genExecStepRowPairs row.1 row.2 i j 0) a) acc ls
      = acc ++ ls := by
  induction ls with
  | nil => intro _ _ _ _; simp
  | cons t s ih =>
      intro acc hacc hls hdisj
      have hpair : genExecStepRowPairs t.1 t.2 i j 0 = [(t.1, t.2)] :=
        genExecStepRowPairs_zero t.1 t.2 i j
      have hnd : t.1 ∉ acc.map Prod.fst :=
        hdisj t (List.mem_cons.mpr (Or.inl rfl))
      have hstep : List.foldl (fun (a : List ((Fin p → Fin c → Nat) × Rat))
          (row : (Fin p → Fin c → Nat) × Rat) =>
          genExecMergeAll (genExecStepRowPairs row.1 row.2 i j 0) a) acc (t :: s)
        = List.foldl (fun (a : List ((Fin p → Fin c → Nat) × Rat))
            (row : (Fin p → Fin c → Nat) × Rat) =>
            genExecMergeAll (genExecStepRowPairs row.1 row.2 i j 0) a)
          (acc ++ [(t.1, t.2)]) s := by
        rw [List.foldl_cons, hpair,
          genExecMergeAll_singleton_append (t.1, t.2) acc hnd]
      rw [hstep]
      have hacc' : ((acc ++ [(t.1, t.2)]).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_singleton]
        refine List.Nodup.append hacc (List.nodup_singleton _) ?_
        simp only [List.disjoint_left, List.mem_singleton]
        intro x hx hxe
        exact hnd (hxe ▸ hx)
      have hnots : t.1 ∉ s.map Prod.fst := (List.nodup_cons.mp hls).1
      have hls' : (s.map Prod.fst).Nodup := (List.nodup_cons.mp hls).2
      have hdisj' : ∀ x ∈ s, x.1 ∉ (acc ++ [(t.1, t.2)]).map Prod.fst := by
        intro x hx hxin
        have hmap : (acc ++ [(t.1, t.2)]).map Prod.fst
            = acc.map Prod.fst ++ [t.1] := by
          rw [List.map_append, List.map_singleton]
        rw [hmap] at hxin
        rcases List.mem_append.mp hxin with h1 | h2
        · exact hdisj x (List.mem_cons.mpr (Or.inr hx)) h1
        · have hxe : x.1 = t.1 := List.mem_singleton.mp h2
          exact hnots (by rw [← hxe]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)
      have hrec := ih (acc ++ [(t.1, t.2)]) hacc' hls' hdisj'
      rw [hrec, List.append_assoc, List.singleton_append]

/-- A zero-exchange step acts as the identity on the table law. -/
theorem genExecStepRows_zero (d : List ((Fin p → Fin c → Nat) × Rat)) (i j : Fin p)
    (hnd : (d.map Prod.fst).Nodup) :
    genExecStepRows d i j 0 = d := by
  have h := genExecStepRows_zero_aux i j d [] List.nodup_nil hnd
    (fun _ _ hxin => List.not_mem_nil hxin)
  show List.foldl (fun (a : List ((Fin p → Fin c → Nat) × Rat))
      (row : (Fin p → Fin c → Nat) × Rat) =>
      genExecMergeAll (genExecStepRowPairs row.1 row.2 i j 0) a) [] d = d
  rw [h]
  simp

/-- A leading zero-exchange step is removable from the schedule. -/
theorem genExecTableLaw_cons_zero (n : Fin p → Nat)
    (t : Fin p × Fin p × Nat) (s : List (Fin p × Fin p × Nat))
    (d : List ((Fin p → Fin c → Nat) × Rat))
    (hk : t.2.2 = 0) (hnd : (d.map Prod.fst).Nodup) :
    genExecTableLaw n (t :: s) d = genExecTableLaw n s d := by
  have hrow : (if _h : genStepLegal n t = true then
        genExecStepRows d t.1 t.2.1 t.2.2 else d) = d := by
    by_cases hleg : genStepLegal n t = true
    · rw [dite_eq_left hleg, hk, genExecStepRows_zero d t.1 t.2.1 hnd]
    · rw [dite_eq_right hleg]
  simp only [genExecTableLaw, List.foldl_cons, hrow]

/-- **Zero-exchange removal**: every exchange schedule has a zero-free
subsequence realizing the same table law, of no greater length. -/
theorem gen_zeroRemove (n : Fin p → Nat) :
    ∀ (seq : List (Fin p × Fin p × Nat))
      (d : List ((Fin p → Fin c → Nat) × Rat)),
      (d.map Prod.fst).Nodup →
      ∃ seq', (∀ t ∈ seq', t ∈ seq ∧ t.2.2 ≠ 0) ∧
        genExecTableLaw n seq' d = genExecTableLaw n seq d ∧
        seq'.length ≤ seq.length := by
  intro seq
  induction seq with
  | nil =>
      intro d _
      exact ⟨[], by simp⟩
  | cons t s ih =>
      intro d hnd
      by_cases hk : t.2.2 = 0
      · have hlaw : genExecTableLaw n (t :: s) d = genExecTableLaw n s d :=
          genExecTableLaw_cons_zero n t s d hk hnd
        obtain ⟨seq'', hmem, hlaw', hlen⟩ := ih d hnd
        refine ⟨seq'', ?_, ?_, ?_⟩
        · intro x hx
          have hxm := hmem x hx
          exact ⟨List.mem_cons.mpr (Or.inr hxm.1), hxm.2⟩
        · exact hlaw'.trans hlaw.symm
        · exact Nat.le_trans hlen (Nat.le_succ _)
      · have hndm : ((if _h : genStepLegal n t = true then
              genExecStepRows d t.1 t.2.1 t.2.2 else d).map Prod.fst).Nodup := by
          split
          · exact gen_execStepRows_nodup d t.1 t.2.1 t.2.2
          · exact hnd
        obtain ⟨seq'', hmem, hlaw', hlen⟩ := ih _ hndm
        refine ⟨t :: seq'', ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨List.mem_cons.mpr (Or.inl rfl), hk⟩
          · have hxm := hmem x hx'
            exact ⟨List.mem_cons.mpr (Or.inr hxm.1), hxm.2⟩
        · simp only [genExecTableLaw, List.foldl_cons]
          exact hlaw'
        · rw [List.length_cons, List.length_cons]
          exact Nat.add_le_add_right hlen 1

end ZeroRemoval

section HistTVCongr

theorem genHistTVExec_congr {cfg : GenConfig} (t0 : Fin cfg.p → Fin cfg.c → Nat)
    {seq seq' : List (Fin cfg.p × Fin cfg.p × Nat)}
    (h : genExecTableLaw cfg.n seq [(t0, 1)] = genExecTableLaw cfg.n seq' [(t0, 1)]) :
    genHistTVExec cfg t0 seq = genHistTVExec cfg t0 seq' := by
  have hgoal : (let d := genExecTableLaw cfg.n seq [(t0, 1)];
      (1 / 2 : Rat) * ((d.map (fun row => |row.2 - genStatMass cfg row.1|)).sum
        + 1 - (d.map (fun row => genStatMass cfg row.1)).sum))
      = (let d := genExecTableLaw cfg.n seq' [(t0, 1)];
      (1 / 2 : Rat) * ((d.map (fun row => |row.2 - genStatMass cfg row.1|)).sum
        + 1 - (d.map (fun row => genStatMass cfg row.1)).sum)) := by
    rw [h]
  exact hgoal

end HistTVCongr

/-! ## The two-pile six-card executable selection instance -/

section TwoPile

/-- Two piles of three: `n = (3, 3)`, `N = 6`. -/
def twoPileN : Fin 2 → Nat := fun _ => 3

/-- The diagonal start table for the two-pile configuration. -/
def twoPileT0 : Fin 2 → Fin 2 → Nat := fun i j => if i = j then 3 else 0

/-- The two-block coloring `x ↦ x / 3` of the six cards. -/
def twoPileColor : Fin 6 → Fin 2 := fun x => ⟨x.val / 3, by omega⟩

@[reducible]
def twoPileGenConfig : GenConfig :=
  { N := 6, p := 2, n := twoPileN, c := 2, color := twoPileColor,
    hsum := by native_decide }

/-- **Frame pin**: the two-pile configuration with the diagonal start table
passes the soundness frame check. -/
theorem twoPile_frame : genFrameBool twoPileGenConfig twoPileT0 = true := by
  native_decide

/-- The near-optimal candidate: eight `(0,1,1)` exchanges and thirteen riffles
per pile (declared cost `8 + 26 = 34`, the oracle-confirmed optimum). -/
def twoPileCand : GenCandidate 2 :=
  { seq := List.replicate 8 ((0 : Fin 2), (1 : Fin 2), 1), r := fun _ => 13 }

theorem twoPile_cand_feasible :
    genFeasible twoPileGenConfig twoPileT0 8 1 14 (1 / 1000) twoPileCand := by
  native_decide

/-- **Budget pin**: `3/4096 + 7291/95659380 = 79210519/97955205120`. -/
theorem twoPile_cand_budget_pin :
    genCertifiedBudget twoPileGenConfig twoPileT0 twoPileCand
      = 79210519 / 97955205120 := by
  native_decide

theorem twoPile_cand_cost : genCost twoPileCand = 34 := by
  native_decide

/-- **Histogram TV nonnegativity** at the two-pile instance: the executable
histogram term is the total variation of the certificate's distribution run
(`gen_histTV_cert_eq`), hence nonnegative by `Dist.tv_nonneg`. -/
theorem twoPile_histTV_nonneg (seq : List (Fin 2 × Fin 2 × Nat)) :
    0 ≤ genHistTVExec twoPileGenConfig twoPileT0 seq := by
  have hsum6 : (∑ i : Fin 2, twoPileN i) = 6 := by native_decide
  have hsz : ∀ j : Fin 2, genColorCount twoPileGenConfig j = twoPileN j := by
    intro j
    fin_cases j <;> native_decide
  have hdiag : ∀ i j : Fin 2, twoPileT0 i j = if i = j then twoPileN i else 0 := by
    intro i j
    simp [twoPileT0, twoPileN]
  classical
  set_option linter.style.haveILetI false in
  letI hNE : Nonempty (Allocation 6 2 (fun i => (blockCap 6 2 twoPileN i).card)) :=
    nonemptyOfSumCapacities 6 2 (fun i => (blockCap 6 2 twoPileN i).card)
      (blockCapSum 6 2 twoPileN hsum6)
  set_option linter.style.haveILetI false in
  letI hFI : Fintype (@GenericQuotient.ReachObs
      (Allocation 6 2 (fun i => (blockCap 6 2 twoPileN i).card))
      (Fin 2 × Fin 2 → Int)
      (signedHist (obsAlloc (blockCap 6 2 twoPileN)
        (blockIsPartition 6 2 twoPileN hsum6) (Equiv.refl (Fin 6))).val)) :=
    Fintype.ofSurjective
      (histObserve 6 2 2 (fun i => (blockCap 6 2 twoPileN i).card)
        (obsAlloc (blockCap 6 2 twoPileN)
          (blockIsPartition 6 2 twoPileN hsum6) (Equiv.refl (Fin 6))).val)
      (GenericQuotient.observe_surjective
        (signedHist (obsAlloc (blockCap 6 2 twoPileN)
          (blockIsPartition 6 2 twoPileN hsum6) (Equiv.refl (Fin 6))).val))
  set_option linter.style.haveILetI false in
  letI hDEQ : DecidableEq (@GenericQuotient.ReachObs
      (Allocation 6 2 (fun i => (blockCap 6 2 twoPileN i).card))
      (Fin 2 × Fin 2 → Int)
      (signedHist (obsAlloc (blockCap 6 2 twoPileN)
        (blockIsPartition 6 2 twoPileN hsum6) (Equiv.refl (Fin 6))).val)) :=
    fun a b => Classical.propDecidable (a = b)
  have hbridge := gen_histTV_cert_eq 6 2 twoPileN hsum6 twoPileColor twoPileT0
    (Equiv.refl (Fin 6)) seq hsz hdiag
  show 0 ≤ genHistTVExec { N := 6, p := 2, n := twoPileN, c := 2, color := twoPileColor, hsum := hsum6 } twoPileT0 seq
  rw [← hbridge]
  exact Dist.tv_nonneg _ _

/-- The zero-free legal-step alphabet at the two-pile cutoff. -/
def twoPileNZ : List (Fin 2 × Fin 2 × Nat) :=
  (genLegalTriples twoPileN 1).filter (fun t => t.2.2 ≠ 0)

/-- The riffle vectors passing the telescope cutoff `genTelescope < 1/1000`. -/
def twoPileRVs : List (Fin 2 → Nat) :=
  (genRiffleVecs 2 14).filter (fun r => genTelescope twoPileN r < 1 / 1000)

/-- The **reduced search domain**: zero-free sequences of length ≤ 8 over the
two-pile alphabet, paired with the telescope-passing riffle vectors.  Every
feasible full-domain candidate has a reduced-domain competitor of no greater
cost (`twoPile_reduce`). -/
def twoPileReduced : List (GenCandidate 2) :=
  (genSeqs twoPileNZ 8).flatMap fun seq => twoPileRVs.map fun r => { seq := seq, r := r }

theorem twoPile_nz_length : twoPileNZ.length = 2 := by native_decide

theorem twoPile_rvs_length : twoPileRVs.length = 6 := by native_decide

theorem twoPile_reduced_length : twoPileReduced.length = 3066 := by native_decide

/-- A riffle vector bounded by 14 whose telescope passes the cutoff is in the
reduced riffle list. -/
theorem twoPile_rv_of_telescope (r : Fin 2 → Nat) (hr : ∀ i, r i ≤ 14)
    (ht : genTelescope twoPileN r < 1 / 1000) : r ∈ twoPileRVs :=
  List.mem_filter.mpr ⟨genRiffleVecs_mem 2 14 hr, decide_eq_true_iff.mpr ht⟩

/-- The near-optimal candidate lies in the reduced domain. -/
theorem twoPile_cand_reduced : twoPileCand ∈ twoPileReduced := by
  refine List.mem_flatMap.mpr ⟨List.replicate 8 ((0 : Fin 2), (1 : Fin 2), 1), ?_, ?_⟩
  · refine genSeqs_mem twoPileNZ ?_ ?_
    · simp
    · intro t ht
      rw [List.mem_replicate] at ht
      obtain ⟨_, e⟩ := ht
      subst e
      refine List.mem_filter.mpr
        ⟨genLegalTriples_mem twoPileN 1 _ (by decide) (by decide), by decide⟩
  · refine List.mem_map.mpr ⟨fun _ => 13,
      twoPile_rv_of_telescope (fun _ => 13) (fun _ => by omega) (by native_decide), rfl⟩

/-- **Search reduction**: every feasible full-domain candidate at the two-pile
cutoff has a reduced-domain feasible competitor of no greater declared cost.
Zero-exchange steps are removed (`gen_zeroRemove`, law-preserving hence
budget-preserving), and the riffle telescope stays below the cutoff because
the histogram TV is nonnegative. -/
theorem twoPile_reduce (c : GenCandidate 2)
    (hc : genFeasible twoPileGenConfig twoPileT0 8 1 14 (1 / 1000) c) :
    ∃ c' ∈ twoPileReduced, genFeasible twoPileGenConfig twoPileT0 8 1 14 (1 / 1000) c' ∧
      genCost c' ≤ genCost c := by
  obtain ⟨seq', hmem', hlaw, hlen⟩ :=
    gen_zeroRemove twoPileN c.seq [(twoPileT0, 1)] (List.nodup_singleton _)
  have hlaw' : genExecTableLaw twoPileGenConfig.n seq' [(twoPileT0, 1)]
      = genExecTableLaw twoPileGenConfig.n c.seq [(twoPileT0, 1)] := hlaw
  refine ⟨{ seq := seq', r := c.r }, ?_, ?_, ?_⟩
  · refine List.mem_flatMap.mpr ⟨seq', ?_, ?_⟩
    · refine genSeqs_mem twoPileNZ (Nat.le_trans hlen hc.2.1) ?_
      intro t ht
      have hmc := hmem' t ht
      exact List.mem_filter.mpr
        ⟨genLegalTriples_mem twoPileN 1 t ((hc.2.2.1 t hmc.1).1) ((hc.2.2.1 t hmc.1).2),
          decide_eq_true_iff.mpr hmc.2⟩
    · refine List.mem_map.mpr ⟨c.r, twoPile_rv_of_telescope c.r hc.2.2.2.1 ?_, rfl⟩
      have hb := hc.2.2.2.2
      simp only [genCertifiedBudget] at hb
      linarith [twoPile_histTV_nonneg c.seq]
  · refine ⟨hc.1, Nat.le_trans hlen hc.2.1, ?_, hc.2.2.2.1, ?_⟩
    · intro t ht
      have ht' : t ∈ seq' := ht
      have hmc := hmem' t ht'
      exact ⟨(hc.2.2.1 t hmc.1).1, (hc.2.2.1 t hmc.1).2⟩
    · have hbc : genCertifiedBudget twoPileGenConfig twoPileT0 { seq := seq', r := c.r }
          = genCertifiedBudget twoPileGenConfig twoPileT0 c := by
        show genTelescope twoPileN c.r
            + genHistTVExec twoPileGenConfig twoPileT0 seq'
          = genTelescope twoPileN c.r + genHistTVExec twoPileGenConfig twoPileT0 c.seq
        rw [genHistTVExec_congr (cfg := twoPileGenConfig) twoPileT0 hlaw']
      rw [hbc]
      exact hc.2.2.2.2
  · show seq'.length + ((List.finRange 2).map (fun i => c.r i)).sum
      ≤ c.seq.length + ((List.finRange 2).map (fun i => c.r i)).sum
    exact Nat.add_le_add hlen (Nat.le_refl _)

/-- **Executable selection at the two-pile instance**: the generic production
fold over the reduced domain returns a certified feasible candidate that is
optimal over the FULL operational domain and whose literal physical kernel is
below `1/1000` total variation from every start deck. -/
theorem twoPile_selected :
    ∃ c, gBest genBetter (genFeasible twoPileGenConfig twoPileT0 8 1 14 (1 / 1000))
        twoPileReduced = some c ∧
      genFeasible twoPileGenConfig twoPileT0 8 1 14 (1 / 1000) c ∧
      (∀ b ∈ genDomain twoPileGenConfig 8 1 14,
        genFeasible twoPileGenConfig twoPileT0 8 1 14 (1 / 1000) b →
        genCost c ≤ genCost b) ∧
      ∀ d0 : Shufflemath.FiniteDeck.Deck 6,
        Dist.tv (FiniteKernel.apply (Dist.pointMass d0)
          (genPhysicalKernel twoPileGenConfig c))
          (GSR.uniformDist (Shufflemath.FiniteDeck.Deck 6)) < 1 / 1000 := by
  obtain ⟨c, hc⟩ :=
    MixedOptimizer.exists_some_of_mem_feasible genBetter
      (genFeasible twoPileGenConfig twoPileT0 8 1 14 (1 / 1000)) twoPileReduced
      twoPileCand twoPile_cand_reduced twoPile_cand_feasible
  have hspec := MixedOptimizer.gFolds_spec genBetter genCost
    (fun _ _ h => genBetter_le h) (fun _ _ h => genBetter_not_le h)
    (genFeasible twoPileGenConfig twoPileT0 8 1 14 (1 / 1000)) twoPileReduced
    none (fun _ h => by cases h) c hc
  refine ⟨c, hc, hspec.2.1, ?_, ?_⟩
  · intro b hb hfb
    obtain ⟨c', hc'red, hc'feas, hcost⟩ := twoPile_reduce b hfb
    have h5 : c' ∈ none.toList ++ twoPileReduced := by
      rw [Option.toList_none, List.nil_append]
      exact hc'red
    exact (hspec.2.2 c' h5 hc'feas).trans hcost
  · intro d0
    exact gen_feasible_tv_lt twoPileGenConfig twoPileT0 d0 c hspec.2.1

end TwoPile

end FiniteDeck
end Shufflemath
