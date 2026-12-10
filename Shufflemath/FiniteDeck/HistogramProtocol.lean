module

public import Mathlib.Tactic

public import Shufflemath.FiniteDeck.ExecutableProfile
public import Shufflemath.FiniteDeck.MultivariateVandermonde

-- `map_sum_eq_univ_sum` and `execStepRows_represents_step` register a local
-- `Fintype` instance for the reachable histogram quotient via `Fintype.ofSurjective
-- (histObserve ...)` (the established `histStationary_reversible` pattern); it is a
-- genuine instance needed by `FiniteKernel.apply_mass` / `Dist.map_mass_eq_univ_fiber`,
-- so the haveILetI style linter is a false positive here.
set_option linter.style.haveILetI false

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

/-!
# The executable histogram protocol evaluator (guide §3a)

This module is the **executable reduced histogram evaluator** of the finish plan's
§3a residue: a List-carried sparse table law, a merge-aggregated fixed-pair step,
and the **semantic correspondence** that identifies the executable one-step image
with the semantic quotient-kernel pushforward at every reachable histogram point.

The design follows `experiments/histogram_protocol.py` exactly:

* a **row** is a destination table with its exact rational mass;
* a **step** enumerates the bounded profile pairs of each source row
  (`execProfiles`), computes the exact landing-set mass `execQuotientMass`
  (the integer binomial numerator over the two-pile denominator read off the
  source's own row sums), and aggregates the masses **by destination key** —
  mass from repeated destination keys is summed, never discarded
  (`execMergeRow` / `execMergeAll`);
* `tableProb` reads the mass a sparse law assigns to a reachable point, mirroring
  `MixedChainBridge`'s `find?`-based `chainProb`;
* the **table law** of an ordered schedule is the fold of one-step updates
  (`execTableLaw` / `tableLaw`), and `RepresentsTables` is the guide's
  `MixedChainBridge.Represents` pattern for sparse table maps: nodup keys, every
  key a legal (feasible) table, and pointwise equality with the semantic law.

The semantic bridge routes through `ExecutableProfile.execQuotientMass_eq_fixedPairQuotient_mass`
(the executable landing-set mass is the fixed-pair quotient kernel's destination row
mass), so the one-step preservation is the `apply_mass` row decomposition reindexed by
the legal table equivalence `tableObs` / `tableOf`.

The schedule-level correspondence (that `RepresentsTables` is preserved along a whole
ordered schedule) and the stationary-margin cast are the next focused patch; this
module lands the evaluator and its one-step semantic correspondence.
-/

variable {N p c : Nat} {n : Fin p → Nat} {color : Fin N → Fin c}

/-! ## The observation carrier and the sparse-law row type -/

-- The reachable-histogram observation type of the finite-deck campaign: the image
-- of `signedHist color` on the allocation carrier.  A `local notation`, not an
-- `abbrev`: a section-variable `abbrev` used bare cannot have its implicit
-- arguments synthesized at the use site, while the notation expands to a type
-- that syntactically mentions `N p c n color`, so those section variables are
-- auto-included into every declaration that uses it.
local notation "HistObs" =>
  @GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color)

-- A sparse table-law row: a destination table together with its exact rational
-- mass (same `local notation` rationale as `HistObs`).
local notation "TableRow" => (Fin p → Fin c → Nat) × Rat

/-! ## The legal-table equivalence: `tableObs` and `tableOf` -/

/-- The reachable observation point of a feasible table: the feasible-table
inhabitant `feasibleTable_reachableHist`.  Its value is the table in signed
coordinates, independent of the feasibility proof (any two such inhabitants are
equal by `Subtype.ext`). -/
noncomputable def tableObs {T : Fin p → Fin c → Nat} (hT : tableFeasible color n T) :
    HistObs :=
  feasibleTable_reachableHist n color T hT.2 hT.1

/-- The value of `tableObs hT` is the table in signed coordinates. -/
theorem tableObs_val {T : Fin p → Fin c → Nat} (hT : tableFeasible color n T) :
    (tableObs hT).val = fun z => (T z.1 z.2 : Int) := rfl

/-- The table read off a reachable observation point: the nonnegative signed
histogram in Nat coordinates. -/
def tableOf (x : HistObs) : Fin p → Fin c → Nat :=
  fun i j => (x.val (i, j)).toNat

/-- Every reachable observation point reads off to a feasible table. -/
theorem tableFeasible_tableOf (x : HistObs) : tableFeasible color n (tableOf x) :=
  tableFeasible_of_reachObs x

/-- Casting the read-off table back to signed coordinates recovers the observation's
value: the signed histogram is a cast of a Nat, hence nonnegative. -/
theorem cast_tableOf_eq_val (x : HistObs) :
    (fun z => ((tableOf x z.1 z.2 : Nat) : Int)) = x.val := by
  funext z
  obtain ⟨A, hA⟩ := x.property
  have hnn : 0 ≤ x.val z := by
    rw [← hA, signedHist]
    exact Int.natCast_nonneg _
  show (((tableOf x z.1 z.2 : Nat) : Int)) = x.val z
  exact Int.toNat_of_nonneg hnn

/-- `tableOf` is a left inverse of `tableObs` on feasible tables. -/
theorem tableOf_tableObs {T : Fin p → Fin c → Nat} (hT : tableFeasible color n T) :
    tableOf (tableObs hT) = T := by
  funext i j
  show ((tableObs hT).val (i, j)).toNat = T i j
  rw [tableObs_val]
  show (T i j : Int).toNat = T i j
  exact Int.toNat_natCast (T i j)

/-- `tableObs` is a left inverse of `tableOf`: every reachable point is the
observation of its read-off table. -/
theorem tableObs_tableOf (x : HistObs) : tableObs (tableFeasible_tableOf x) = x := by
  refine Subtype.ext ?_
  show (tableObs (tableFeasible_tableOf x)).val = x.val
  rw [tableObs_val]
  exact cast_tableOf_eq_val x

/-- `tableOf` is injective: reachable points are determined by their tables. -/
theorem tableOf_injective : Function.Injective (tableOf (color := color) (n := n)) := by
  intro x₁ x₂ h
  calc x₁ = tableObs (tableFeasible_tableOf x₁) := (tableObs_tableOf x₁).symm
    _ = tableObs (tableFeasible_tableOf x₂) := by
        refine Subtype.ext ?_
        rw [tableObs_val, tableObs_val, h]
    _ = x₂ := tableObs_tableOf x₂

/-- The feasible-table witness is the observation of its realizing allocation. -/
theorem feasibleTable_reachableHist_eq_histObserve {T : Fin p → Fin c → Nat}
    (hT : tableFeasible color n T) :
    feasibleTable_reachableHist n color T hT.2 hT.1 =
      histObserve N p c n color (feasibleAlloc n color T hT.2 hT.1) := by
  apply Subtype.ext
  show (fun z => (T z.1 z.2 : Int)) = signedHist color (feasibleAlloc n color T hT.2 hT.1)
  exact (feasibleAlloc_signedHist n color T hT.2 hT.1).symm

/-! ## The executable step: destinations and rows -/

/-- The destination tables of a fixed-pair step: the image of the bounded profile
product under the executable update. -/
def execDestinations (H : Fin p → Fin c → Nat) (i j : Fin p) (k : Nat) :
    Finset (Fin p → Fin c → Nat) :=
  ((execProfiles (H i) k).product (execProfiles (H j) k)).image
    (fun ab => execUpdate H i j ab.1 ab.2)

/-- The executable step rows of a source table with mass `w`: one row per
destination table, keyed by the destination, with mass `w * execQuotientMass`.
The destination keys are distinct (an image), so the row list has nodup keys.
`noncomputable` because it lists the destination finset (`Finset.toList`). -/
noncomputable def execStepRowOf (H : Fin p → Fin c → Nat) (w : Rat) (i j : Fin p) (k : Nat) :
    List TableRow :=
  (execDestinations H i j k).toList.map
    (fun T => (T, w * execQuotientMass H i j k T))

/-! ## Merge aggregation and the sparse-law readers -/

/-- Merge a row into a sparse law list, summing the mass on a repeated destination
key (never discarding mass) — the `out[new_table] = out.get(new_table, 0) + w`
aggregation of `histogram_protocol`. -/
def execMergeRow (row : TableRow) (d : List TableRow) : List TableRow :=
  match d with
  | [] => [row]
  | r :: rs => if r.1 = row.1 then (r.1, r.2 + row.2) :: rs else r :: execMergeRow row rs

/-- Merge every row of `ps` into the sparse law `d`. -/
def execMergeAll (ps d : List TableRow) : List TableRow :=
  ps.foldl (fun acc row => execMergeRow row acc) d

/-- The mass a sparse law assigns to a reachable observation point `x` (default
`0`), mirroring `MixedChainBridge.chainProb`'s `find?` reader. -/
def tableProb (d : List TableRow) (x : HistObs) : Rat :=
  match d.find? (fun row => row.1 = tableOf x) with
  | some row => row.2
  | none => 0

/-- The mass a sparse law list `ps` assigns to `x`, summed over repeated keys. -/
def psMassSum (ps : List TableRow) (x : HistObs) : Rat :=
  (ps.map (fun row => if row.1 = tableOf x then row.2 else 0)).sum

/-- One fixed-pair step applied to a sparse law: every source row's destination
rows are merged in. -/
noncomputable def execStepRows (d : List TableRow) (i j : Fin p) (k : Nat) : List TableRow :=
  List.foldl (fun acc row => execMergeAll (execStepRowOf row.1 row.2 i j k) acc) [] d

/-! ## The typed step and the schedule laws -/

/-- A typed fixed-pair step: pile indices, exchange size, and the legal side
conditions (distinct piles, size within both capacities). -/
structure TableStep (n : Fin p → Nat) where
  i : Fin p
  j : Fin p
  k : Nat
  hij : i ≠ j
  hki : k ≤ n i
  hkj : k ≤ n j

/-- The executable table law after an ordered list of steps. -/
noncomputable def execTableLaw (steps : List (TableStep n)) (d : List TableRow) : List TableRow :=
  steps.foldl (fun d s => execStepRows d s.i s.j s.k) d

/-- The semantic table law after an ordered list of steps: the fold of the
fixed-pair quotient kernel applications. -/
noncomputable def tableLaw (steps : List (TableStep n)) (mu : Dist HistObs) : Dist HistObs :=
  steps.foldl (fun mu s =>
    FiniteKernel.apply mu (fixedPairQuotient color s.i s.j s.k s.hij s.hki s.hkj)) mu

/-- The guide's `MixedChainBridge.Represents` pattern for sparse table maps:
nodup destination keys, every key a legal (feasible) table, and pointwise
equality with the semantic law at every reachable point. -/
def RepresentsTables (d : List TableRow) (mu : Dist HistObs) : Prop :=
  (d.map Prod.fst).Nodup ∧ (∀ row ∈ d, tableFeasible color n row.1) ∧
    ∀ x, tableProb d x = Dist.mass mu x

/-! ## Merge correctness -/

theorem execMergeRow_nil (row : TableRow) : execMergeRow row [] = [row] := rfl

theorem tableProb_nil (x : HistObs) : tableProb [] x = 0 := by
  simp [tableProb]

/-- The `find?` reader on a cons list, mirroring `MixedChainBridge.chainProb_cons`. -/
theorem tableProb_cons (q : TableRow) (rest : List TableRow) (x : HistObs) :
    tableProb (q :: rest) x = if q.1 = tableOf x then q.2 else tableProb rest x := by
  simp only [tableProb]
  by_cases h : q.1 = tableOf x
  · have hfind : (q :: rest).find? (fun row => row.1 = tableOf x) = some q := by
      simp [h]
    simp [hfind, h]
  · have hfind : (q :: rest).find? (fun row => row.1 = tableOf x) =
        rest.find? (fun row => row.1 = tableOf x) := by
      simp [h]
    simp [hfind, h]

/-- Merging a row shifts `tableProb` by exactly the row's mass on a matching key. -/
theorem execMergeRow_tableProb (row : TableRow) (d : List TableRow) (x : HistObs) :
    tableProb (execMergeRow row d) x = tableProb d x + (if row.1 = tableOf x then row.2 else 0) := by
  induction d with
  | nil =>
    simp [execMergeRow, tableProb_cons, tableProb_nil]
  | cons r rs ih =>
    by_cases hmatch : r.1 = row.1
    · -- matching head key: the merge folds `row.2` into `r.2`
      have hmerge : execMergeRow row (r :: rs) = (r.1, r.2 + row.2) :: rs := by
        simp [execMergeRow, hmatch]
      by_cases hx : r.1 = tableOf x
      · have hrw : row.1 = tableOf x := hmatch.symm.trans hx
        have hL : tableProb ((r.1, r.2 + row.2) :: rs) x = r.2 + row.2 := by
          simp [tableProb_cons, hx]
        have hR : tableProb (r :: rs) x = r.2 := by
          simp [tableProb_cons, hx]
        have hRite : (if row.1 = tableOf x then row.2 else 0) = row.2 := by
          simp [hrw]
        simp [hmerge, hL, hR, hRite]
      · have hrw : row.1 ≠ tableOf x := fun hcon => hx (hmatch.trans hcon)
        have hL : tableProb ((r.1, r.2 + row.2) :: rs) x = tableProb rs x := by
          simp [tableProb_cons, hx]
        have hR : tableProb (r :: rs) x = tableProb rs x := by
          simp [tableProb_cons, hx]
        have hRite : (if row.1 = tableOf x then row.2 else 0) = 0 := by
          simp [hrw]
        simp [hmerge, hL, hR, hRite]
    · -- non-matching head key: the merge recurses on the tail
      have hmerge : execMergeRow row (r :: rs) = r :: execMergeRow row rs := by
        simp [execMergeRow, hmatch]
      by_cases hx : r.1 = tableOf x
      · have hrw : row.1 ≠ tableOf x := fun hcon => hmatch (hx.trans hcon.symm)
        have hL : tableProb (r :: execMergeRow row rs) x = r.2 := by
          simp [tableProb_cons, hx]
        have hR : tableProb (r :: rs) x = r.2 := by
          simp [tableProb_cons, hx]
        have hRite : (if row.1 = tableOf x then row.2 else 0) = 0 := by
          simp [hrw]
        simp [hmerge, hL, hR, hRite]
      · have hL : tableProb (r :: execMergeRow row rs) x = tableProb (execMergeRow row rs) x := by
          simp [tableProb_cons, hx]
        have hR : tableProb (r :: rs) x = tableProb rs x := by
          simp [tableProb_cons, hx]
        simp [hmerge, hL, hR, ih]

/-- Merging a list of rows shifts `tableProb` by the list's mass on the key. -/
theorem execMergeAll_tableProb (ps d : List TableRow) (x : HistObs) :
    tableProb (execMergeAll ps d) x = tableProb d x + psMassSum ps x := by
  induction ps generalizing d with
  | nil =>
    simp [execMergeAll, psMassSum, tableProb]
  | cons row ps' ih =>
    have hfold : execMergeAll (row :: ps') d = execMergeAll ps' (execMergeRow row d) := by
      simp [execMergeAll]
    rw [hfold, ih (execMergeRow row d), execMergeRow_tableProb]
    simp only [psMassSum, List.map_cons, List.sum_cons]
    ring

/-! ## The sparse-law zero reader and the step-row mass -/

theorem tableProb_eq_zero (d : List TableRow) (x : HistObs)
    (h : ∀ row ∈ d, row.1 ≠ tableOf x) : tableProb d x = 0 := by
  simp only [tableProb]
  rw [List.find?_eq_none.mpr]
  intro row hrow
  simp [h row hrow]

/-- The executable quotient mass vanishes off the destination image. -/
theorem execQuotientMass_eq_zero_of_notMem (H : Fin p → Fin c → Nat) (i j : Fin p) (k : Nat)
    (T : Fin p → Fin c → Nat) (hT : T ∉ execDestinations H i j k) :
    execQuotientMass H i j k T = 0 := by
  simp only [execQuotientMass]
  have hempty : execLandingSet H i j k T = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ab hab
    have habm := Finset.mem_filter.mp hab
    have hupd : execUpdate H i j ab.1 ab.2 = T := habm.2
    exact hT (Finset.mem_image.mpr ⟨ab, habm.1, hupd⟩)
  rw [hempty]
  simp

/-- A list keyed by distinct tables collapses an `ite`-mass map to the single
matching term. -/
theorem list_sum_ite_key (l : List (Fin p → Fin c → Nat)) (b : Fin p → Fin c → Nat)
    (m : (Fin p → Fin c → Nat) → Rat) (hl : l.Nodup) :
    (l.map (fun T => if T = b then m T else 0)).sum = if b ∈ l then m b else 0 := by
  induction l with
  | nil => simp
  | cons a l' ih =>
    have hna : a ∉ l' := (List.nodup_cons.mp hl).1
    have hl' : l'.Nodup := (List.nodup_cons.mp hl).2
    have hrec := ih hl'
    simp only [List.map_cons, List.sum_cons]
    rw [hrec]
    by_cases hab : a = b
    · have hbl : b ∉ l' := by intro hcon; apply hna; rw [hab]; exact hcon
      simp [hab, hbl]
    · have hba : b ≠ a := fun hcon => hab hcon.symm
      simp [hab, hba]

/-- The mass a source row's step-row list assigns to `x` is `w * execQuotientMass`. -/
theorem execStepRowOf_psMassSum (H : Fin p → Fin c → Nat) (w : Rat) (i j : Fin p) (k : Nat)
    (x : HistObs) :
    psMassSum (execStepRowOf H w i j k) x = w * execQuotientMass H i j k (tableOf x) := by
  simp only [execStepRowOf, psMassSum]
  rw [List.map_map]
  have hcomp : (fun row => if row.1 = tableOf x then row.2 else 0) ∘
      (fun T => (T, w * execQuotientMass H i j k T))
      = fun T => if T = tableOf x then w * execQuotientMass H i j k T else 0 := by
    funext T
    simp
  rw [hcomp]
  have hnodup : (execDestinations H i j k).toList.Nodup := Finset.nodup_toList _
  rw [list_sum_ite_key _ _ _ hnodup]
  by_cases hmem : tableOf x ∈ execDestinations H i j k
  · simp [hmem, Finset.mem_toList]
  · have hQ : execQuotientMass H i j k (tableOf x) = 0 :=
      execQuotientMass_eq_zero_of_notMem H i j k (tableOf x) hmem
    simp [hmem, Finset.mem_toList, hQ]

/-! ## The one-step pointwise identity (fold induction) -/

theorem tableProb_execStepRows_foldl (d₀ d : List TableRow) (i j : Fin p) (k : Nat)
    (x : HistObs) :
    tableProb (List.foldl (fun acc row => execMergeAll (execStepRowOf row.1 row.2 i j k) acc) d₀ d) x =
      tableProb d₀ x + (d.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
  induction d generalizing d₀ with
  | nil => simp
  | cons row rec ih =>
    have hrec := ih (execMergeAll (execStepRowOf row.1 row.2 i j k) d₀)
    calc
      tableProb (List.foldl (fun acc row => execMergeAll (execStepRowOf row.1 row.2 i j k) acc) d₀ (row :: rec)) x
        = tableProb (List.foldl (fun acc row => execMergeAll (execStepRowOf row.1 row.2 i j k) acc)
            (execMergeAll (execStepRowOf row.1 row.2 i j k) d₀) rec) x := by rfl
      _ = tableProb (execMergeAll (execStepRowOf row.1 row.2 i j k) d₀) x
          + (rec.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := hrec
      _ = tableProb d₀ x + psMassSum (execStepRowOf row.1 row.2 i j k) x
          + (rec.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
            rw [execMergeAll_tableProb]
      _ = tableProb d₀ x + row.2 * execQuotientMass row.1 i j k (tableOf x)
          + (rec.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
            rw [execStepRowOf_psMassSum]
      _ = tableProb d₀ x
          + ((row :: rec).map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
            simp only [List.map_cons, List.sum_cons]
            ring

/-- The pointwise mass of a one-step image. -/
theorem tableProb_execStepRows (d : List TableRow) (i j : Fin p) (k : Nat) (x : HistObs) :
    tableProb (execStepRows d i j k) x =
      (d.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
  have h := tableProb_execStepRows_foldl [] d i j k x
  simpa [execStepRows, tableProb] using h

/-! ## The row-mass bridge and the semantic one-step correspondence -/

/-- The executable landing-set mass at the read-off table is the fixed-pair
quotient kernel's row mass at the observation of the feasible source. -/
theorem execQuotientMass_eq_mass_tableObs (S : Fin p → Fin c → Nat)
    (hS : tableFeasible color n S) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j) (x : HistObs) :
    execQuotientMass S i j k (tableOf x) =
      Dist.mass (fixedPairQuotient color i j k hij hki hkj (tableObs hS)) x := by
  have hrow := execQuotientMass_eq_fixedPairQuotient_mass color
    (feasibleAlloc n color S hS.2 hS.1) i j k hij hki hkj S (tableOf x)
    (congrFun (feasibleAlloc_signedHist n color S hS.2 hS.1)) x (cast_tableOf_eq_val x).symm
  rw [← feasibleTable_reachableHist_eq_histObserve hS] at hrow
  exact hrow

/-- The semantic side of the one-step identity: the `tableProb`-weighted kernel-row
sum equals the reindexed destination sum.  Proved by induction on the sparse law;
the head source contributes its row mass via the bridge and the tail by the
induction hypothesis. -/
theorem map_sum_eq_univ_sum (d : List TableRow) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j)
    [FI : Fintype HistObs] [DEQ : DecidableEq HistObs]
    (hd : (d.map Prod.fst).Nodup) (hkey : ∀ row ∈ d, tableFeasible color n row.1)
    (x : HistObs) :
    (d.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum =
      ∑ y ∈ (Finset.univ : Finset HistObs),
        tableProb d y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x := by
  classical
  induction d with
  | nil => simp [tableProb]
  | cons S rec ih =>
    have hSfeas : tableFeasible color n S.1 := hkey S (by simp)
    have hnodup : (rec.map Prod.fst).Nodup := (List.nodup_cons.mp hd).2
    have hkeyrec : ∀ row ∈ rec, tableFeasible color n row.1 :=
      fun row hrow => hkey row (List.mem_cons_of_mem S hrow)
    have hbridge : execQuotientMass S.1 i j k (tableOf x) =
        Dist.mass (fixedPairQuotient color i j k hij hki hkj (tableObs hSfeas)) x :=
      execQuotientMass_eq_mass_tableObs S.1 hSfeas i j k hij hki hkj x
    have hzero : tableProb rec (tableObs hSfeas) = 0 := by
      apply tableProb_eq_zero rec (tableObs hSfeas)
      intro row hrow hcon
      have hne : S.1 ∉ rec.map Prod.fst := (List.nodup_cons.mp hd).1
      have hmem : S.1 ∈ rec.map Prod.fst :=
        List.mem_map.mpr ⟨row, hrow, by rw [hcon, tableOf_tableObs hSfeas]⟩
      exact hne hmem
    have hcons : ∀ y : HistObs,
        tableProb (S :: rec) y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x =
        (if y = tableObs hSfeas then
            S.2 * Dist.mass (fixedPairQuotient color i j k hij hki hkj (tableObs hSfeas)) x
          else 0) + tableProb rec y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x := by
      intro y
      by_cases hy : y = tableObs hSfeas
      · have hty : tableOf y = S.1 := by rw [hy, tableOf_tableObs hSfeas]
        have htp : tableProb (S :: rec) y = S.2 := by
          rw [tableProb_cons, ite_eq_left hty.symm]
        have htprec : tableProb rec y = 0 := by
          rw [hy]; exact hzero
        rw [htp, htprec]
        simp [hy]
      · have hty : S.1 ≠ tableOf y := by
          intro hcon
          apply hy
          apply tableOf_injective
          rw [tableOf_tableObs hSfeas]
          exact hcon.symm
        have htp : tableProb (S :: rec) y = tableProb rec y := by
          rw [tableProb_cons, ite_eq_right hty]
        rw [htp]
        simp [hy]
    calc
      ((S :: rec).map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum
        = S.2 * execQuotientMass S.1 i j k (tableOf x)
            + (rec.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
          simp [List.map_cons, List.sum_cons]
      _ = S.2 * Dist.mass (fixedPairQuotient color i j k hij hki hkj (tableObs hSfeas)) x
          + (rec.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
          rw [hbridge]
      _ = S.2 * Dist.mass (fixedPairQuotient color i j k hij hki hkj (tableObs hSfeas)) x
          + ∑ y ∈ (Finset.univ : Finset HistObs),
            tableProb rec y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x := by
          rw [ih hnodup hkeyrec]
      _ = ∑ y ∈ (Finset.univ : Finset HistObs),
          tableProb (S :: rec) y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x := by
          have h1 : ∑ y ∈ (Finset.univ : Finset HistObs),
              tableProb (S :: rec) y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x
              = ∑ y ∈ (Finset.univ : Finset HistObs),
                ((if y = tableObs hSfeas then
                    S.2 * Dist.mass (fixedPairQuotient color i j k hij hki hkj (tableObs hSfeas)) x
                  else 0) +
                  tableProb rec y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x) := by
            refine Finset.sum_congr rfl ?_
            intro y _
            exact hcons y
          rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp

/-- **Semantic one-step correspondence**: the executable one-step image's mass at
a reachable point equals the semantic kernel-pushforward mass, for any law the
sparse list represents. -/
theorem execStepRows_represents_step (d : List TableRow) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j)
    [FI : Fintype HistObs] [DEQ : DecidableEq HistObs]
    (mu : Dist HistObs) (hrep : ∀ x, tableProb d x = Dist.mass mu x)
    (hd : (d.map Prod.fst).Nodup) (hkey : ∀ row ∈ d, tableFeasible color n row.1)
    (x : HistObs) :
    tableProb (execStepRows d i j k) x =
      Dist.mass (FiniteKernel.apply mu (fixedPairQuotient color i j k hij hki hkj)) x := by
  classical
  rw [tableProb_execStepRows, map_sum_eq_univ_sum d i j k hij hki hkj hd hkey]
  have hsumeq : ∑ y ∈ (Finset.univ : Finset HistObs),
      tableProb d y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x
      = ∑ y ∈ (Finset.univ : Finset HistObs),
        Dist.mass mu y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x := by
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [hrep y]
  rw [hsumeq, ← FiniteKernel.apply_mass]

/-! ## Preservation of the `RepresentsTables` invariants: nodup keys -/

/-- The keys a merge can introduce: keys of the source list or the merged
row's own key. -/
theorem execMergeRow_keys_subset (row : TableRow) (d : List TableRow) :
    ∀ x ∈ (execMergeRow row d).map Prod.fst, x ∈ d.map Prod.fst ∨ x = row.1 := by
  induction d with
  | nil =>
      intro x hx
      simp [execMergeRow] at hx
      exact Or.inr hx
  | cons r rs ih =>
      intro x hx
      by_cases h : r.1 = row.1
      · have hred : execMergeRow row (r :: rs) = (r.1, r.2 + row.2) :: rs := by
          simp [execMergeRow, h]
        rw [hred] at hx
        simp only [List.map_cons] at hx
        rcases List.mem_cons.mp hx with hx' | hx''
        · exact Or.inr (hx'.trans h)
        · exact Or.inl (List.mem_cons.mpr (Or.inr hx''))
      · have hred : execMergeRow row (r :: rs) = r :: execMergeRow row rs := by
          simp [execMergeRow, h]
        rw [hred] at hx
        simp only [List.map_cons] at hx
        rcases List.mem_cons.mp hx with hx' | hx''
        · exact Or.inl (List.mem_cons.mpr (Or.inl hx'))
        · rcases ih x hx'' with hkin | hkeq
          · exact Or.inl (List.mem_cons.mpr (Or.inr hkin))
          · exact Or.inr hkeq

/-- Merging a row into a nodup-key sparse list preserves nodup keys. -/
theorem execMergeRow_nodup (row : TableRow) (d : List TableRow)
    (hd : (d.map Prod.fst).Nodup) :
    ((execMergeRow row d).map Prod.fst).Nodup := by
  induction d with
  | nil => simp [execMergeRow]
  | cons r rs ih =>
      by_cases h : r.1 = row.1
      · have hred : execMergeRow row (r :: rs) = (r.1, r.2 + row.2) :: rs := by
          simp [execMergeRow, h]
        rw [hred]
        simpa [List.map_cons] using hd
      · have hred : execMergeRow row (r :: rs) = r :: execMergeRow row rs := by
          simp [execMergeRow, h]
        rw [hred, List.map_cons]
        refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp hd).2⟩
        intro hxmem
        rcases execMergeRow_keys_subset row rs _ hxmem with hkin | hkeq
        · exact (List.nodup_cons.mp hd).1 hkin
        · exact h hkeq

/-- Merging a whole row list into a nodup-key sparse list preserves nodup keys. -/
theorem execMergeAll_nodup (ps d : List TableRow)
    (hd : (d.map Prod.fst).Nodup) :
    ((execMergeAll ps d).map Prod.fst).Nodup := by
  induction ps generalizing d with
  | nil => simpa [execMergeAll] using hd
  | cons q qs ih =>
      have hq : ((execMergeRow q d).map Prod.fst).Nodup := execMergeRow_nodup q d hd
      simpa [execMergeAll, List.foldl_cons] using ih (execMergeRow q d) hq

/-- One executable step never introduces a repeated destination key: the merge
aggregation sums masses on repeated keys instead of discarding them. -/
theorem execStepRows_nodup (d : List TableRow) (i j : Fin p) (k : Nat) :
    ((execStepRows d i j k).map Prod.fst).Nodup := by
  have aux : ∀ (ls : List TableRow) (acc : List TableRow),
      (acc.map Prod.fst).Nodup →
      ((List.foldl (fun (a : List TableRow) (row : TableRow) => execMergeAll (execStepRowOf row.1 row.2 i j k) a) acc ls).map Prod.fst).Nodup := by
    intro ls
    induction ls with
    | nil => intro acc hacc; simpa using hacc
    | cons q qs ihq =>
        intro acc hacc
        have hq : ((execMergeAll (execStepRowOf q.1 q.2 i j k) acc).map Prod.fst).Nodup :=
          execMergeAll_nodup (execStepRowOf q.1 q.2 i j k) acc hacc
        simp only [List.foldl_cons]
        exact ihq _ hq
  induction d with
  | nil => simp [execStepRows]
  | cons S rs ih =>
      have hS : ((execMergeAll (execStepRowOf S.1 S.2 i j k) []).map Prod.fst).Nodup :=
        execMergeAll_nodup (execStepRowOf S.1 S.2 i j k) [] (by simp)
      simp only [execStepRows, List.foldl_cons]
      exact aux rs _ hS

/-! ## Preservation of the `RepresentsTables` invariants: feasible keys -/

/-- A merged row keeps a feasible key: every key of `execMergeRow row d` is
either `row.1` itself or a key already present in `d`, so feasibility of `row`
plus feasibility of every source key gives feasibility of every merged key. -/
theorem execMergeRow_feasible (row : TableRow) (d : List TableRow)
    (hrow : tableFeasible color n row.1)
    (hd : ∀ s ∈ d, tableFeasible color n s.1) :
    ∀ r ∈ execMergeRow row d, tableFeasible color n r.1 := by
  intro r hr
  have hkey : r.1 ∈ (execMergeRow row d).map Prod.fst := List.mem_map.mpr ⟨r, hr, rfl⟩
  rcases execMergeRow_keys_subset row d r.1 hkey with hkin | hkeq
  · rcases List.mem_map.mp hkin with ⟨s, hs, hs1⟩
    rw [← hs1]
    exact hd s hs
  · rw [hkeq]
    exact hrow

/-- Merging feasible rows into a feasible sparse law keeps every key feasible. -/
theorem execMergeAll_feasible (ps : List TableRow) :
    ∀ (d : List TableRow), (∀ row ∈ ps, tableFeasible color n row.1) →
      (∀ row ∈ d, tableFeasible color n row.1) →
      ∀ row ∈ execMergeAll ps d, tableFeasible color n row.1 := by
  induction ps with
  | nil => intro d _ hd; simpa [execMergeAll] using hd
  | cons q qs ih =>
      intro d hps hd
      have hq : ∀ row ∈ execMergeRow q d, tableFeasible color n row.1 :=
        execMergeRow_feasible q d (hps q (List.mem_cons.mpr (Or.inl rfl))) hd
      have hfold : execMergeAll (q :: qs) d = execMergeAll qs (execMergeRow q d) := by
        simp [execMergeAll, List.foldl_cons]
      rw [hfold]
      exact ih (execMergeRow q d) (fun s hs => hps s (List.mem_cons.mpr (Or.inr hs))) hq

/-- Every destination row of one executable step has a feasible key: the keys
are the image of the bounded profile product under `execUpdate`, and
`execUpdate_tableFeasible` preserves feasibility for profile pairs bounded by
the source row. -/
theorem execStepRowOf_feasible (H : Fin p → Fin c → Nat) (w : Rat) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (hH : tableFeasible color n H) :
    ∀ row ∈ execStepRowOf H w i j k, tableFeasible color n row.1 := by
  intro row hrow
  simp only [execStepRowOf, List.mem_map] at hrow
  rcases hrow with ⟨T, hT, rfl⟩
  have hTmem : T ∈ execDestinations H i j k := Finset.mem_toList.mp hT
  simp only [execDestinations, Finset.mem_image] at hTmem
  rcases hTmem with ⟨ab, hab, hTab⟩
  obtain ⟨hai, haj⟩ := Finset.mem_product.mp hab
  have hfe : tableFeasible color n T := by
    rw [← hTab]
    exact execUpdate_tableFeasible H i j hij hH hai haj
  exact hfe

/-- **Feasible keys survive one executable step**: if every source key of `d`
is feasible, then every key of `execStepRows d i j k` is feasible.  Together
with `execStepRows_nodup` this is the inductive half of the schedule-level
`RepresentsTables` bridge. -/
theorem execStepRows_feasible (d : List TableRow) (i j : Fin p) (k : Nat)
    (hij : i ≠ j)
    (hd : ∀ row ∈ d, tableFeasible color n row.1) :
    ∀ row ∈ execStepRows d i j k, tableFeasible color n row.1 := by
  have aux : ∀ (ls : List TableRow) (acc : List TableRow),
      (∀ row ∈ acc, tableFeasible color n row.1) →
      (∀ row ∈ ls, tableFeasible color n row.1) →
      (∀ row ∈ List.foldl (fun (a : List TableRow) (row : TableRow) =>
          execMergeAll (execStepRowOf row.1 row.2 i j k) a) acc ls,
        tableFeasible color n row.1) := by
    intro ls
    induction ls with
    | nil => intro acc hacc _; simp only [List.foldl_nil]; exact hacc
    | cons q qs ihq =>
        intro acc hacc hls
        have hq : ∀ row ∈ execMergeAll (execStepRowOf q.1 q.2 i j k) acc,
            tableFeasible color n row.1 :=
          execMergeAll_feasible (execStepRowOf q.1 q.2 i j k) acc
            (execStepRowOf_feasible q.1 q.2 i j k hij (hls q (List.mem_cons.mpr (Or.inl rfl))))
            hacc
        simp only [List.foldl_cons]
        exact ihq _ hq (fun s hs => hls s (List.mem_cons.mpr (Or.inr hs)))
  exact aux d [] (by simp) hd

/-! ## Schedule-level correspondence -/

/-- **Schedule-level `RepresentsTables`**: an ordered list of typed fixed-pair
steps carries a representing sparse list to a representing sparse list — the
executable schedule law `execTableLaw` mirrors the semantic schedule law
`tableLaw` at every reachable point, keeping nodup feasible keys at every
intermediate stage (nodup and feasibility are preserved by each step, and the
one-step mass correspondence is iterated).  This is the induction that turns
the one-step semantic bridge into a whole-protocol correspondence. -/
theorem execTableLaw_represents (steps : List (TableStep n))
    [FI : Fintype HistObs] [DEQ : DecidableEq HistObs] :
    ∀ (d : List TableRow) (mu : Dist HistObs),
      RepresentsTables d mu →
      RepresentsTables (execTableLaw steps d) (tableLaw steps mu) := by
  induction steps with
  | nil => intro d mu hrep; simpa [execTableLaw, tableLaw] using hrep
  | cons s ss ih =>
      intro d mu hrep
      have hstep : RepresentsTables (execStepRows d s.i s.j s.k)
          (FiniteKernel.apply mu (fixedPairQuotient color s.i s.j s.k s.hij s.hki s.hkj)) :=
        ⟨execStepRows_nodup d s.i s.j s.k,
         execStepRows_feasible d s.i s.j s.k s.hij hrep.2.1,
         fun x => execStepRows_represents_step d s.i s.j s.k s.hij s.hki s.hkj mu
           hrep.2.2 hrep.1 hrep.2.1 x⟩
      have hfoldE : execTableLaw (s :: ss) d = execTableLaw ss (execStepRows d s.i s.j s.k) := by
        simp [execTableLaw, List.foldl_cons]
      have hfoldL : tableLaw (s :: ss) mu = tableLaw ss
          (FiniteKernel.apply mu (fixedPairQuotient color s.i s.j s.k s.hij s.hki s.hkj)) := by
        simp [tableLaw, List.foldl_cons]
      rw [hfoldE, hfoldL]
      exact ih _ _ hstep

/-! ## Point-mass base case -/

/-- **Point-mass base case** of the schedule correspondence: the one-row sparse
law `[(T, 1)]` on a feasible table `T` represents the point mass at `T`'s
reachable observation `tableObs hT`.  Together with `execTableLaw_represents`
this starts every schedule induction from an original-owner diagonal table
(the §3b witness's start state). -/
theorem representsTables_pointMass {T : Fin p → Fin c → Nat} (hT : tableFeasible color n T)
    [DEQ : DecidableEq HistObs] :
    RepresentsTables [(T, 1)] (Dist.pointMass (tableObs hT)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro row hrow
    have hrow' : row = (T, 1) := by simpa using hrow
    rw [hrow']
    exact hT
  · intro x
    -- the key-match condition transports across the `tableOf`/`tableObs` bijection
    have hkeyeq : (T = tableOf x) ↔ (x = tableObs hT) := by
      constructor
      · intro h
        apply tableOf_injective
        rw [tableOf_tableObs hT]
        exact h.symm
      · intro h
        rw [h, tableOf_tableObs hT]
    have hmass : Dist.mass (Dist.pointMass (tableObs hT)) x =
        if x = tableObs hT then 1 else 0 := by simp
    have h2 : (T, (1 : Rat)).2 = (1 : Rat) := rfl
    rw [tableProb_cons (T, 1) [] x, tableProb_nil x, hmass, h2]
    have hpred : ((T, (1 : Rat)).1 = tableOf x) ↔ (x = tableObs hT) :=
      ⟨fun h => hkeyeq.mp h, fun h => hkeyeq.mpr h⟩
    -- `simp` (not `rw`): the `ite`'s `Decidable` instance depends on the condition
    simp only [hpred]

end FiniteDeck
end Shufflemath