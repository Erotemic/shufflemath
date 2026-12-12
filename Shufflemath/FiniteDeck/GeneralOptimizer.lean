module

public import Mathlib.Tactic

public import Shufflemath.FiniteDeck.MixedOptimizer
public import Shufflemath.FiniteDeck.ExecutableProfile
public import Shufflemath.FiniteDeck.HistogramProtocol
public import Shufflemath.FiniteDeck.WitnessSixCard
public import Shufflemath.FiniteDeck.ArbitraryPileLift
public import Shufflemath.FiniteDeck.FeasibleTable
public import Shufflemath.FiniteDeck.PileTelescope
public import Shufflemath.FiniteDeck.HistogramCounts
public import Shufflemath.FiniteDeck.HistogramKernel
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.BlockPartition
public import Shufflemath.FiniteDeck.FixedPairQuotient
public import Shufflemath.FiniteDeck.UniformExchange
public import Shufflemath.TotalVariation
public import Shufflemath.GSR

/-!
# The repaired arbitrary-pile witness optimizer

Operator rejection 2026-12-10 (HIGH-severity semantic defect in
`Shufflemath/FiniteDeck/WitnessSelection.lean`): the legacy `wFeasible` used the
same **externally supplied** histogram budget `B` for every exchange schedule,
so feasibility did not depend on the candidate's exchange sequence.  The
zero-exchange candidate `{seq := [], r := (13,13,14)}` was accepted at cost 40
although its actual histogram TV is `89/90`, and the minimum-cost selection
necessarily contained zero exchanges.

This module replaces that API with a **certified executable optimizer**:

* `GenCandidate p` / `GenConfig` — the candidate interface is parameterized by
  the pile count `p` (the six-card witness is the instance `p = 3`);
* `genCertifiedBudget cfg t0 c` — a **per-candidate** budget computed from the
  candidate's **actual ordered exchange sequence** via the LIST-based executable
  histogram evaluator `genExecTableLaw` (exact rational arithmetic mirroring
  `experiments/histogram_protocol.py`), plus the pile telescope.  No budget is
  supplied externally;
* `genFeasible cfg t0 maxLen maxK maxR eps c` — the candidate's cutoff bounds
  and `genCertifiedBudget cfg t0 c < eps` (a `DecidablePred`; it does **not**
  re-scan the domain list, so the operational cutoffs stay non-evaluable only in
  the domain, never in the predicate);
* `gen_zeroExchange_not_feasible` — the operator's counterexample is rejected
  (its certified budget is `11669008/11796480 ≥ 1/1000`);
* `gen_feasible_tv_le_budget` / `gen_feasible_tv_lt` — **operational soundness
  for every accepted candidate**: the actual deck TV of the candidate's literal
  physical kernel (`genPhysicalKernel`, its ordered exchanges followed by its
  terminal riffles) is bounded by its certified budget, via the
  `ArbitraryPileLift` physical certificate `arbitraryPile_deck_certificate`;
* `gen_best_selected_sound` / `genBest_spec` — the selection fold returns the
  same candidate the soundness theorem is stated at.

The schedule correspondence reuses the existing `HistogramProtocol` machinery
(`execStepRows`, `execTableLaw`, `tableLaw`, `RepresentsTables`) and the
`WitnessSixCard` witness arithmetic; the new content is the LIST-based evaluator
(computable, no `Finset.toList`), its `RepresentsTables` transfer, and the
budget/certificate identity.
-/

set_option linter.style.haveILetI false

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck
namespace GeneralOptimizer

/-! ## The candidate interface (generalized beyond the six-card instance) -/

/-- A candidate for the arbitrary-pile optimizer: an **ordered** list of
fixed-pair exchange steps `(i, j, k)` (exchange `k` cards between piles `i` and
`j`) followed by terminal riffle counts `r : Fin p → Nat`.  The pile count `p`
is a parameter; the six-card witness is the instance `p = 3`. -/
structure GenCandidate (p : Nat) where
  seq : List (Fin p × Fin p × Nat)
  r : Fin p → Nat
  deriving DecidableEq

/-- The optimizer configuration: deck size `N`, pile count `p`, per-pile
capacities `n`, color count `c`, color map `color : Fin N → Fin c`, and the
size-sum hypothesis `∑ i, n i = N`. -/
structure GenConfig where
  N : Nat
  p : Nat
  n : Fin p → Nat
  c : Nat
  color : Fin N → Fin c
  hsum : (∑ i, n i) = N

export MixedOptimizer (gBest gFolds gFold)

/-! ## Step legality and the typed step list -/

/-- A raw exchange step is legal for capacities `n` when its two piles are
distinct and the exchange size fits in both. -/
def genStepLegal {p : Nat} (n : Fin p → Nat) (t : Fin p × Fin p × Nat) : Bool :=
  decide (t.1 ≠ t.2.1 ∧ t.2.2 ≤ n t.1 ∧ t.2.2 ≤ n t.2.1)

theorem genStepLegal_eq_true {p : Nat} {n : Fin p → Nat} {t : Fin p × Fin p × Nat} :
    genStepLegal n t = true ↔
      (t.1 ≠ t.2.1 ∧ t.2.2 ≤ n t.1 ∧ t.2.2 ≤ n t.2.1) :=
  decide_eq_true_iff

/-- The legal steps of a raw sequence as typed `TableStep`s (illegal steps are
dropped — they are the identity on the histogram and are dropped from the
physical kernel too, so the two sides stay consistent). -/
def genTableSteps {p : Nat} (n : Fin p → Nat) (seq : List (Fin p × Fin p × Nat)) :
    List (TableStep n) :=
  seq.filterMap fun t =>
    if h : genStepLegal n t = true then
      let hp := (genStepLegal_eq_true.mp h)
      some ⟨t.1, t.2.1, t.2.2, hp.1, hp.2.1, hp.2.2⟩
    else none

/-! ## Domain enumeration -/

/-- The legal exchange triples over `p` piles with exchange size `≤ maxK`. -/
def genLegalTriples {p : Nat} (n : Fin p → Nat) (maxK : Nat) :
    List (Fin p × Fin p × Nat) :=
  List.filter (fun t => genStepLegal n t = true)
    ((List.finRange p).flatMap fun i =>
      (List.finRange p).flatMap fun j =>
        (List.range (maxK + 1)).map fun k => (i, j, k))

/-- All exchange sequences of a given length over an alphabet. -/
def genSeqsOfLength {α : Type*} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | len + 1 =>
      (genSeqsOfLength alphabet len).flatMap fun xs =>
        alphabet.map fun t => t :: xs

/-- All exchange sequences of length `≤ maxLen` over an alphabet. -/
def genSeqs {α : Type*} (alphabet : List α) (maxLen : Nat) : List (List α) :=
  (List.range (maxLen + 1)).flatMap fun len => genSeqsOfLength alphabet len

/-- Enumerate all riffle-count vectors `Fin m → Nat` with entries `≤ maxR`. -/
def genRiffleVecsAux (maxR : Nat) : (m : Nat) → List (Fin m → Nat)
  | 0 => [Fin.elim0]
  | m' + 1 =>
      (List.range (maxR + 1)).flatMap fun v =>
        (genRiffleVecsAux maxR m').map fun f =>
          fun i => if h : (i : Nat) = m' then v else f ⟨i.val, by omega⟩

/-- All terminal riffle-count vectors for `p` piles with counts `≤ maxR`. -/
def genRiffleVecs (p maxR : Nat) : List (Fin p → Nat) := genRiffleVecsAux maxR p

/-- The optimizer's candidate domain at a cutoff: every exchange sequence of
length `≤ maxLen` over the legal triples, paired with every riffle-count vector
of entries `≤ maxR`.  The configuration is an **explicit** binder (aligned with
the public C5 consumer's `genDomain cfg ...` application, operator review
2026-12-11 §3). -/
def genDomain (cfg : GenConfig) (maxLen maxK maxR : Nat) : List (GenCandidate cfg.p) :=
  (genSeqs (genLegalTriples cfg.n maxK) maxLen).flatMap fun seq =>
    (genRiffleVecs cfg.p maxR).map fun r => { seq := seq, r := r }

/-! ## Declared cost and the pile telescope -/

/-- The declared cost of a candidate: its exchange length plus its total riffle
count. -/
def genCost {p : Nat} (c : GenCandidate p) : Nat :=
  c.seq.length + ((List.finRange p).map (fun i => c.r i)).sum

/-- `x` is better than `y` when its declared cost is strictly smaller. -/
def genBetter {p : Nat} (x y : GenCandidate p) : Prop := genCost x < genCost y

instance {p : Nat} : DecidableRel (genBetter (p := p)) := fun _ _ => inferInstanceAs
  (Decidable (genCost _ < genCost _))

theorem genBetter_le {p : Nat} {x y : GenCandidate p} (h : genBetter x y) :
    genCost x ≤ genCost y := Nat.le_of_lt h

theorem genBetter_not_le {p : Nat} {x y : GenCandidate p} (h : ¬ genBetter x y) :
    genCost y ≤ genCost x := Nat.le_of_not_gt h

/-- The pile telescope bound of a candidate's riffle counts:
`∑ i, C(n i, 2) / 2^(r i)` (computable; tied to the noncomputable
`pileTelescopeBound`). -/
def genTelescope {p : Nat} (n r : Fin p → Nat) : Rat :=
  ((List.finRange p).map (fun i => ((n i).choose 2 : Rat) / (2 ^ r i : Nat))).sum

theorem genTelescope_eq {p : Nat} (n r : Fin p → Nat) :
    genTelescope n r = pileTelescopeBound p n (fun i => 2 ^ r i) := by
  simp [genTelescope, pileTelescopeBound]

/-! ## The profile enumeration (computable; mirrors `execProfiles`) -/

/-- Extend `f : Fin m' → Fin (k+1)` at the new last index with the value `v`:
the pointwise extension used by the profile enumeration. -/
def genExtendProfile {m' k : Nat} (f : Fin m' → Fin (k + 1)) (v : Fin (k + 1)) :
    Fin (m' + 1) → Fin (k + 1) :=
  fun i => if h : (i : Nat) = m' then v else f ⟨i.val, by omega⟩

theorem genExtendProfile_apply {m' k : Nat} (f : Fin m' → Fin (k + 1)) (v : Fin (k + 1))
    (i : Fin (m' + 1)) :
    genExtendProfile f v i = if h : (i : Nat) = m' then v else f ⟨i.val, by omega⟩ := rfl

theorem genExtendProfile_last {m' k : Nat} (f : Fin m' → Fin (k + 1)) (v : Fin (k + 1)) :
    genExtendProfile f v (Fin.last m') = v := by
  rw [genExtendProfile_apply, dite_eq_left (Fin.val_last m')]

theorem genExtendProfile_castSucc {m' k : Nat} (f : Fin m' → Fin (k + 1))
    (v : Fin (k + 1)) (y : Fin m') :
    genExtendProfile f v (Fin.castSucc y) = f y := by
  have hne : ¬((Fin.castSucc y : Nat) = m') := by
    have hcast : (Fin.castSucc y : Nat) = (y : Nat) := rfl
    omega
  rw [genExtendProfile_apply, dite_eq_right hne]
  congr 1

theorem gen_extendProfile_injective {m' k : Nat} (f : Fin m' → Fin (k + 1)) :
    Function.Injective (genExtendProfile f) := by
  intro v w h
  have h' := congrFun h (Fin.last m')
  rw [genExtendProfile_last, genExtendProfile_last] at h'
  exact h'

/-- All functions `Fin m → Fin (k+1)`, as a list: the computable enumeration
mirroring `Finset.univ` of bounded profiles. -/
def genEnumProfilesAux (k : Nat) : (m : Nat) → List (Fin m → Fin (k + 1))
  | 0 => [Fin.elim0]
  | m' + 1 =>
      (genEnumProfilesAux k m').flatMap fun f =>
        (List.finRange (k + 1)).map fun v => genExtendProfile f v

def genEnumProfiles (m k : Nat) : List (Fin m → Fin (k + 1)) := genEnumProfilesAux k m

theorem genEnumProfilesAux_complete (k : Nat) :
    ∀ (m : Nat) (a : Fin m → Fin (k + 1)), a ∈ genEnumProfilesAux k m := by
  intro m
  induction m with
  | zero =>
      intro a
      have ha : a = Fin.elim0 := funext fun i => absurd i.isLt (Nat.not_lt_zero _)
      rw [ha]
      simp [genEnumProfilesAux]
  | succ m' ih =>
      intro a
      simp only [genEnumProfilesAux]
      refine List.mem_flatMap.mpr ⟨fun y => a (Fin.castSucc y), ih _, ?_⟩
      refine List.mem_map.mpr ⟨a (Fin.last m'), List.mem_finRange _, ?_⟩
      funext i
      by_cases hi : (i : Nat) = m'
      · have hi' : i = Fin.last m' := by
          apply Fin.val_injective
          rw [Fin.val_last]
          exact hi
        rw [hi', genExtendProfile_last]
      · rw [genExtendProfile_apply, dite_eq_right hi]
        congr 1

theorem genEnumProfilesAux_nodup (k m : Nat) : (genEnumProfilesAux k m).Nodup := by
  induction m with
  | zero => simp [genEnumProfilesAux]
  | succ m' ih =>
      simp only [genEnumProfilesAux]
      refine List.nodup_flatMap.mpr ⟨fun f _ =>
        List.Nodup.map (gen_extendProfile_injective f) (List.nodup_finRange (k + 1)), ?_⟩
      refine List.Pairwise.imp ?_
        (List.Nodup.pairwise_of_forall_ne ih (fun _ _ _ _ h => h))
      intro a b hne
      simp only [Function.onFun, List.disjoint_left]
      intro x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨v1, _, hx1'⟩
      rcases List.mem_map.mp hx2 with ⟨v2, _, hx2'⟩
      have hab : a = b := by
        funext y
        have e1 : x (Fin.castSucc y) = a y := by rw [← hx1', genExtendProfile_castSucc]
        have e2 : x (Fin.castSucc y) = b y := by rw [← hx2', genExtendProfile_castSucc]
        rw [← e1, e2]
      exact hne hab

theorem genEnumProfiles_complete (m k : Nat) (a : Fin m → Fin (k + 1)) :
    a ∈ genEnumProfiles m k :=
  genEnumProfilesAux_complete k m a

theorem genEnumProfiles_nodup (m k : Nat) : (genEnumProfiles m k).Nodup :=
  genEnumProfilesAux_nodup k m

/-- The two-pile binomial denominator of `execQuotientMass`, spelled out so the
LIST evaluator's masses delta-match the Finset masses. -/
def genExecDenom {p c : Nat} (H : Fin p → Fin c → Nat) (i j : Fin p) (k : Nat) : Nat :=
  Nat.choose (∑ h, H i h) k * Nat.choose (∑ h, H j h) k

/-- The LIST version of `execProfiles`: the bounded profiles summing to `k`
with components bounded by `src`, as a computable list. -/
def genExecProfilesList {c : Nat} (src : Fin c → Nat) (k : Nat) :
    List (BoundedProfile c k) :=
  (genEnumProfiles c k).filter
    (fun a => decide ((∑ h, (a h).val) = k ∧ ∀ h, (a h).val ≤ src h))

theorem gen_mem_execProfilesList {c : Nat} (src : Fin c → Nat) (k : Nat)
    (a : BoundedProfile c k) :
    a ∈ genExecProfilesList src k ↔ a ∈ execProfiles src k := by
  rw [genExecProfilesList, List.mem_filter]
  simp only [decide_eq_true_iff]
  rw [and_iff_right (genEnumProfiles_complete c k a)]
  exact mem_execProfiles.symm

theorem gen_nodup_execProfilesList {c : Nat} (src : Fin c → Nat) (k : Nat) :
    (genExecProfilesList src k).Nodup :=
  List.Nodup.filter _ (genEnumProfiles_nodup c k)

theorem gen_toFinset_cons [DecidableEq α] (a : α) (l : List α) :
    (a :: l).toFinset = insert a l.toFinset := by
  apply Finset.ext
  intro x
  simp [List.mem_toFinset]

theorem gen_listSum_toFinset {α M : Type*} [DecidableEq α] [AddCommMonoid M] :
    ∀ (l : List α) (_hl : l.Nodup) (f : α → M), (l.map f).sum = l.toFinset.sum f := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a l ih =>
      intro hl f
      have hnot : a ∉ l := (List.nodup_cons.mp hl).1
      have hnod : l.Nodup := (List.nodup_cons.mp hl).2
      simp only [List.map_cons, List.sum_cons]
      rw [gen_toFinset_cons, Finset.sum_insert (by rwa [List.mem_toFinset]), ih hnod f]

theorem gen_toFinset_product [DecidableEq α] [DecidableEq β] (l₁ : List α) (l₂ : List β) :
    (l₁.product l₂).toFinset = l₁.toFinset.product l₂.toFinset := by
  apply Finset.ext
  intro x
  rcases x with ⟨a, b⟩
  simp [List.mem_toFinset, Finset.mem_product]

theorem gen_toFinset_execProfiles {c : Nat} (src : Fin c → Nat) (k : Nat) :
    (genExecProfilesList src k).toFinset = execProfiles src k := by
  apply Finset.ext
  intro a
  rw [List.mem_toFinset, gen_mem_execProfilesList src k a]

/-! ## The LIST-based executable histogram evaluator

Computable mirrors of `HistogramProtocol`'s noncomputable `execStepRows` /
`execTableLaw`: one row per **ordered profile pair** (no `Finset.toList`, no
image deduplication — duplicate destinations are merged by `execMergeAll`
exactly as in the protocol), with exact rational masses `w * numerator /
denominator`.  The bridge theorems below show these lists have the same
`tableProb` / `psMassSum` behaviour as the Finset protocol, hence represent the
same kernels. -/

/-! #### Local copies of the two `ExecutableProfile` arithmetic primitives

`execNumerator` and `execUpdate` each carry an implicit `{k}` that does not
occur in their bodies, so the LCNF `ReduceArity` pass spawns `…_redArg`
variants for them.  Those variants live only on the C-codegen path: the
interpreter IR of `ExecutableProfile` contains the plain declarations but
**not** their `_redArg` siblings, and the library builds no shared object.  A
`native_decide` that *executes* a path through the imported `execNumerator`
therefore fails at runtime with “Could not find native implementation of
external declaration `…execNumerator._redArg`”.  Mirroring the two primitives
**locally** — with byte-identical bodies, hence `rfl`-equal to the originals —
keeps the executed histogram-evolution chain entirely inside this module, where
the on-the-fly compilation resolves the `_redArg` variants from the same
compilation unit.  The bridge theorems below connect the local copies back to
the protocol's `execQuotientMass` through the `rfl` equations
`genExecNumerator_eq` / `genExecUpdate_eq`. -/

/-- Local, byte-identical copy of `ExecutableProfile.execNumerator`. -/
def genExecNumerator {c k : Nat} (src dst : Fin c → Nat) (a b : BoundedProfile c k) : Nat :=
  (∏ h, Nat.choose (src h) (a h).val) * (∏ h, Nat.choose (dst h) (b h).val)

/-- Local, byte-identical copy of `ExecutableProfile.execUpdate`. -/
def genExecUpdate {p c k : Nat} (H : Fin p → Fin c → Nat) (i j : Fin p)
    (a b : BoundedProfile c k) : Fin p → Fin c → Nat :=
  fun l h => if l = i then H i h - (a h).val + (b h).val
    else if l = j then H j h - (b h).val + (a h).val
    else H l h

theorem genExecNumerator_eq {c k : Nat} (src dst : Fin c → Nat)
    (a b : BoundedProfile c k) :
    genExecNumerator src dst a b = execNumerator src dst a b := rfl

theorem genExecUpdate_eq {p c k : Nat} (H : Fin p → Fin c → Nat) (i j : Fin p)
    (a b : BoundedProfile c k) :
    genExecUpdate H i j a b = execUpdate H i j a b := rfl

/-! #### Local copies of the two `HistogramProtocol` merge primitives

Two compilation artifacts block *executing* the imported merge functions under
`native_decide`: (i) `execMergeAll`'s `List.foldl` lambda is mono-specialized
to `List.foldl._at_…execMergeAll.spec_0`, and (ii) the imported `execMergeRow`
itself has no native symbol in the library build.  Both artifacts — like the
`_redArg` variants above — are absent from `HistogramProtocol`'s interpreter
IR, so a `native_decide` that executes the exchange chain fails at runtime when
it reaches the merge step.  Mirroring **both** merge functions locally keeps
the executed chain entirely inside this module, where the on-the-fly
compilation resolves the mono artifacts from the same compilation unit.

The copies are *not* `rfl`-equal to the originals (their recursive calls
mention the local names, so the stuck-term comparison does not converge), hence
`genExecMergeRow_eq` / `genExecMergeAll_eq` are proved by induction.  The
bridge join points rewrite with these equations to match the protocol's
`execMergeAll`-based statements syntactically. -/

/-- Local, structural copy of `HistogramProtocol.execMergeRow`. -/
def genExecMergeRow {p c : Nat} (row : (Fin p → Fin c → Nat) × Rat)
    (d : List ((Fin p → Fin c → Nat) × Rat)) : List ((Fin p → Fin c → Nat) × Rat) :=
  match d with
  | [] => [row]
  | r :: rs => if r.1 = row.1 then (r.1, r.2 + row.2) :: rs else r :: genExecMergeRow row rs

/-- Local, structural copy of `HistogramProtocol.execMergeAll`. -/
def genExecMergeAll {p c : Nat} (ps d : List ((Fin p → Fin c → Nat) × Rat)) :
    List ((Fin p → Fin c → Nat) × Rat) :=
  ps.foldl (fun acc row => genExecMergeRow row acc) d

theorem genExecMergeRow_eq {p c : Nat} (row : (Fin p → Fin c → Nat) × Rat)
    (d : List ((Fin p → Fin c → Nat) × Rat)) :
    genExecMergeRow row d = execMergeRow row d := by
  induction d with
  | nil => rfl
  | cons r rs ih => simp only [genExecMergeRow, execMergeRow, ih]

theorem genExecMergeAll_eq {p c : Nat} (ps d : List ((Fin p → Fin c → Nat) × Rat)) :
    genExecMergeAll ps d = execMergeAll ps d := by
  induction ps with
  | nil => rfl
  | cons q qs _ih =>
      simp only [genExecMergeAll, execMergeAll, List.foldl_cons, genExecMergeRow_eq]

def genExecStepRowPairs {p c : Nat} (H : Fin p → Fin c → Nat) (w : Rat)
    (i j : Fin p) (k : Nat) : List ((Fin p → Fin c → Nat) × Rat) :=
  (List.product (genExecProfilesList (H i) k) (genExecProfilesList (H j) k)).map
    (fun ab => (genExecUpdate H i j ab.1 ab.2,
      w * genExecNumerator (H i) (H j) ab.1 ab.2 / (genExecDenom H i j k : Rat)))

def genExecStepRows {p c : Nat} (d : List ((Fin p → Fin c → Nat) × Rat))
    (i j : Fin p) (k : Nat) : List ((Fin p → Fin c → Nat) × Rat) :=
  List.foldl (fun acc row => genExecMergeAll (genExecStepRowPairs row.1 row.2 i j k) acc) [] d

/-- The LIST evaluator on a raw exchange sequence: legal steps are applied in
order (each through `genExecStepRows`), illegal steps are the identity — the
same convention as `genTableSteps`, so the two sides stay consistent. -/
def genExecTableLaw {p c : Nat} (n : Fin p → Nat)
    (seq : List (Fin p × Fin p × Nat)) (d : List ((Fin p → Fin c → Nat) × Rat)) :
    List ((Fin p → Fin c → Nat) × Rat) :=
  seq.foldl (fun d t =>
    if _h : genStepLegal n t = true then genExecStepRows d t.1 t.2.1 t.2.2 else d) d

/-! ## The bridge to `HistogramProtocol` -/

section GenBridge

variable {N p c : Nat} {n : Fin p → Nat} {color : Fin N → Fin c}

local notation "GenHistObs" =>
  @GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color)

theorem gen_execStepRowPairs_feasible (H : Fin p → Fin c → Nat) (w : Rat) (i j : Fin p)
    (k : Nat) (hij : i ≠ j) (hH : tableFeasible color n H) :
    ∀ row ∈ genExecStepRowPairs H w i j k, tableFeasible color n row.1 := by
  intro row hrow
  simp only [genExecStepRowPairs, List.mem_map] at hrow
  rcases hrow with ⟨⟨ab₁, ab₂⟩, hab, rfl⟩
  rcases List.mem_product.mp hab with ⟨h₁, h₂⟩
  have h₁' : ab₁ ∈ execProfiles (H i) k := (gen_mem_execProfilesList (H i) k ab₁).mp h₁
  have h₂' : ab₂ ∈ execProfiles (H j) k := (gen_mem_execProfilesList (H j) k ab₂).mp h₂
  exact execUpdate_tableFeasible H i j hij hH h₁' h₂'

/-- The LIST evaluator's per-step mass identity: the merged mass at `tableOf x`
equals the protocol's `w * execQuotientMass`, computed pair-by-pair instead of
via the landing-set image. -/
theorem gen_psMassSum_pairs (H : Fin p → Fin c → Nat) (w : Rat) (i j : Fin p) (k : Nat)
    (x : GenHistObs) :
    psMassSum (genExecStepRowPairs H w i j k) x
      = w * execQuotientMass H i j k (tableOf x) := by
  simp only [genExecStepRowPairs, psMassSum]
  -- `genExecStepRowPairs` now unfolds to the local copies `genExecUpdate` /
  -- `genExecNumerator`; convert them back to the `ExecutableProfile` originals
  -- (they are `rfl`-equal) so the rest of the bridge — stated in terms of
  -- `execUpdate` / `execNumerator` / `execLandingSet` — matches syntactically.
  simp only [genExecUpdate_eq, genExecNumerator_eq]
  rw [List.map_map]
  have hcomp : (fun row => if row.1 = tableOf x then row.2 else 0) ∘
      (fun (ab : BoundedProfile c k × BoundedProfile c k) =>
        (execUpdate H i j ab.1 ab.2,
          w * execNumerator (H i) (H j) ab.1 ab.2 / (genExecDenom H i j k : Rat)))
      = fun (ab : BoundedProfile c k × BoundedProfile c k) =>
        if execUpdate H i j ab.1 ab.2 = tableOf x
          then w * execNumerator (H i) (H j) ab.1 ab.2 / (genExecDenom H i j k : Rat)
          else 0 := by
    funext ab
    simp
  rw [hcomp]
  have hL : ((genExecProfilesList (H i) k).product (genExecProfilesList (H j) k)).Nodup :=
    List.Nodup.product (gen_nodup_execProfilesList (H i) k)
      (gen_nodup_execProfilesList (H j) k)
  rw [gen_listSum_toFinset _ hL]
  rw [gen_toFinset_product]
  rw [gen_toFinset_execProfiles (H i) k, gen_toFinset_execProfiles (H j) k]
  rw [← Finset.sum_filter]
  have hLand : Finset.filter (fun ab => execUpdate H i j ab.1 ab.2 = tableOf x)
      ((execProfiles (H i) k).product (execProfiles (H j) k))
      = execLandingSet H i j k (tableOf x) := by
    apply Finset.ext
    intro ab
    simp [execLandingSet, Finset.mem_filter, Finset.mem_product]
  rw [hLand]
  have hterm : ∀ ab ∈ execLandingSet H i j k (tableOf x),
      w * execNumerator (H i) (H j) ab.1 ab.2 / (genExecDenom H i j k : Rat)
        = w * (execNumerator (H i) (H j) ab.1 ab.2 / (genExecDenom H i j k : Rat)) := by
    intro ab _
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_assoc _ _ _
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.mul_sum]
  rw [← Finset.sum_div]
  simp [execQuotientMass, genExecDenom]

/-- Fold form of the LIST evaluator's one-step pointwise mass, mirroring
`HistogramProtocol.tableProb_execStepRows_foldl` with `genExecStepRowPairs` in
place of `execStepRowOf`. -/
theorem gen_tableProb_execStepRows_foldl
    (d₀ d : List ((Fin p → Fin c → Nat) × Rat)) (i j : Fin p) (k : Nat) (x : GenHistObs) :
    tableProb
      (List.foldl (fun acc row => execMergeAll (genExecStepRowPairs row.1 row.2 i j k) acc) d₀ d) x
      = tableProb d₀ x
        + (d.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
  induction d generalizing d₀ with
  | nil => simp
  | cons row rec ih =>
    have hrec := ih (execMergeAll (genExecStepRowPairs row.1 row.2 i j k) d₀)
    calc
      tableProb
        (List.foldl (fun acc row => execMergeAll (genExecStepRowPairs row.1 row.2 i j k) acc)
          d₀ (row :: rec)) x
        = tableProb
          (List.foldl (fun acc row => execMergeAll (genExecStepRowPairs row.1 row.2 i j k) acc)
            (execMergeAll (genExecStepRowPairs row.1 row.2 i j k) d₀) rec) x := by rfl
      _ = tableProb (execMergeAll (genExecStepRowPairs row.1 row.2 i j k) d₀) x
          + (rec.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := hrec
      _ = tableProb d₀ x + psMassSum (genExecStepRowPairs row.1 row.2 i j k) x
          + (rec.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
            rw [execMergeAll_tableProb]
      _ = tableProb d₀ x + row.2 * execQuotientMass row.1 i j k (tableOf x)
          + (rec.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
            rw [gen_psMassSum_pairs]
      _ = tableProb d₀ x
          + ((row :: rec).map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
            simp only [List.map_cons, List.sum_cons]
            ring

/-- The pointwise mass of a one-step LIST-evaluator image. -/
theorem gen_tableProb_execStepRows (d : List ((Fin p → Fin c → Nat) × Rat))
    (i j : Fin p) (k : Nat) (x : GenHistObs) :
    tableProb (genExecStepRows d i j k) x
      = (d.map (fun row => row.2 * execQuotientMass row.1 i j k (tableOf x))).sum := by
  have h := gen_tableProb_execStepRows_foldl [] d i j k x
  -- `genExecStepRows` unfolds to the local `genExecMergeAll`; rewrite it back to
  -- the protocol's `execMergeAll` so the goal matches the fold theorem exactly.
  simpa [genExecStepRows, tableProb, genExecMergeAll_eq] using h

/-! #### One-step LIST evaluator preserves the `RepresentsTables` invariants -/

/-- The LIST-evaluator one-step image has nodup table keys. -/
theorem gen_execStepRows_nodup (d : List ((Fin p → Fin c → Nat) × Rat)) (i j : Fin p) (k : Nat) :
    ((genExecStepRows d i j k).map Prod.fst).Nodup := by
  have aux : ∀ (ls : List ((Fin p → Fin c → Nat) × Rat))
      (acc : List ((Fin p → Fin c → Nat) × Rat)),
      (acc.map Prod.fst).Nodup →
      ((List.foldl (fun (a : List ((Fin p → Fin c → Nat) × Rat))
          (row : (Fin p → Fin c → Nat) × Rat) =>
          execMergeAll (genExecStepRowPairs row.1 row.2 i j k) a) acc ls).map Prod.fst).Nodup := by
    intro ls
    induction ls with
    | nil => intro acc hacc; simpa using hacc
    | cons q qs ihq =>
        intro acc hacc
        have hq : ((execMergeAll (genExecStepRowPairs q.1 q.2 i j k) acc).map Prod.fst).Nodup :=
          execMergeAll_nodup (genExecStepRowPairs q.1 q.2 i j k) acc hacc
        simp only [List.foldl_cons]
        exact ihq _ hq
  induction d with
  | nil => simp [genExecStepRows]
  | cons S rs ih =>
      have hS : ((execMergeAll (genExecStepRowPairs S.1 S.2 i j k) []).map Prod.fst).Nodup :=
        execMergeAll_nodup (genExecStepRowPairs S.1 S.2 i j k) [] (by simp)
      -- rewrite the local `genExecMergeAll` back to the protocol's `execMergeAll`
      simp only [genExecStepRows, List.foldl_cons, genExecMergeAll_eq]
      exact aux rs _ hS

/-- The LIST-evaluator one-step image stays table-feasible. -/
theorem gen_execStepRows_feasible (d : List ((Fin p → Fin c → Nat) × Rat)) (i j : Fin p) (k : Nat)
    (hij : i ≠ j)
    (hd : ∀ row ∈ d, tableFeasible color n row.1) :
    ∀ row ∈ genExecStepRows d i j k, tableFeasible color n row.1 := by
  have aux : ∀ (ls : List ((Fin p → Fin c → Nat) × Rat))
      (acc : List ((Fin p → Fin c → Nat) × Rat)),
      (∀ row ∈ acc, tableFeasible color n row.1) →
      (∀ row ∈ ls, tableFeasible color n row.1) →
      (∀ row ∈ List.foldl (fun (a : List ((Fin p → Fin c → Nat) × Rat))
          (row : (Fin p → Fin c → Nat) × Rat) =>
          execMergeAll (genExecStepRowPairs row.1 row.2 i j k) a) acc ls,
        tableFeasible color n row.1) := by
    intro ls
    induction ls with
    | nil => intro acc hacc _; simp only [List.foldl_nil]; exact hacc
    | cons q qs ihq =>
        intro acc hacc hls
        have hq : ∀ row ∈ execMergeAll (genExecStepRowPairs q.1 q.2 i j k) acc,
            tableFeasible color n row.1 :=
          execMergeAll_feasible (genExecStepRowPairs q.1 q.2 i j k) acc
            (gen_execStepRowPairs_feasible q.1 q.2 i j k hij
              (hls q (List.mem_cons.mpr (Or.inl rfl))))
            hacc
        simp only [List.foldl_cons]
        exact ihq _ hq (fun s hs => hls s (List.mem_cons.mpr (Or.inr hs)))
  -- `genExecStepRows` unfolds to the local `genExecMergeAll`; rewrite it back to
  -- the protocol's `execMergeAll` so `aux`'s conclusion matches syntactically.
  simp only [genExecStepRows, genExecMergeAll_eq]
  exact aux d [] (by simp) hd

/-- One-step `represents` preservation for the LIST evaluator. -/
theorem gen_execStepRows_represents_step (d : List ((Fin p → Fin c → Nat) × Rat))
    (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j)
    [FI : Fintype GenHistObs] [DEQ : DecidableEq GenHistObs]
    (mu : Dist GenHistObs) (hrep : ∀ x, tableProb d x = Dist.mass mu x)
    (hd : (d.map Prod.fst).Nodup) (hkey : ∀ row ∈ d, tableFeasible color n row.1)
    (x : GenHistObs) :
    tableProb (genExecStepRows d i j k) x =
      Dist.mass (FiniteKernel.apply mu (fixedPairQuotient color i j k hij hki hkj)) x := by
  classical
  rw [gen_tableProb_execStepRows, map_sum_eq_univ_sum d i j k hij hki hkj hd hkey]
  have hsumeq : ∑ y ∈ (Finset.univ : Finset GenHistObs),
      tableProb d y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x
      = ∑ y ∈ (Finset.univ : Finset GenHistObs),
        Dist.mass mu y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) x := by
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [hrep y]
  rw [hsumeq, ← FiniteKernel.apply_mass]

/-! #### Cons reduction and the sequence-level correspondence -/

/-- A legal head step advances the LIST exchange table law by one
`genExecStepRows` application. -/
theorem gen_execTableLaw_cons_of_legal {t : Fin p × Fin p × Nat}
    {ss : List (Fin p × Fin p × Nat)}
    {d : List ((Fin p → Fin c → Nat) × Rat)} (hleg : genStepLegal n t = true) :
    genExecTableLaw n (t :: ss) d = genExecTableLaw n ss (genExecStepRows d t.1 t.2.1 t.2.2) := by
  simp only [genExecTableLaw, List.foldl_cons, dite_eq_left hleg]

/-- An illegal head step is the identity on the LIST exchange table law (it is
dropped, matching the physical side where it contributes nothing). -/
theorem gen_execTableLaw_cons_of_illegal {t : Fin p × Fin p × Nat}
    {ss : List (Fin p × Fin p × Nat)}
    {d : List ((Fin p → Fin c → Nat) × Rat)} (hleg : ¬ (genStepLegal n t = true)) :
    genExecTableLaw n (t :: ss) d = genExecTableLaw n ss d := by
  simp only [genExecTableLaw, List.foldl_cons, dite_eq_right hleg]

/-- A legal head step is retained as a typed `TableStep`. -/
theorem gen_tableSteps_cons_of_legal {t : Fin p × Fin p × Nat}
    {ss : List (Fin p × Fin p × Nat)} (hleg : genStepLegal n t = true) :
    genTableSteps n (t :: ss) =
      (⟨t.1, t.2.1, t.2.2, (genStepLegal_eq_true.mp hleg).1,
        (genStepLegal_eq_true.mp hleg).2.1, (genStepLegal_eq_true.mp hleg).2.2⟩
        : TableStep n)
        :: genTableSteps n ss := by
  have hft : (if h : genStepLegal n t = true then
      let hp := (genStepLegal_eq_true.mp h)
      some (⟨t.1, t.2.1, t.2.2, hp.1, hp.2.1, hp.2.2⟩ : TableStep n)
    else none)
      = some (⟨t.1, t.2.1, t.2.2, (genStepLegal_eq_true.mp hleg).1,
        (genStepLegal_eq_true.mp hleg).2.1, (genStepLegal_eq_true.mp hleg).2.2⟩
        : TableStep n) :=
    dite_eq_left hleg
  simp only [genTableSteps, List.filterMap_cons, hft]

/-- An illegal head step is dropped from the typed steps. -/
theorem gen_tableSteps_cons_of_illegal {t : Fin p × Fin p × Nat}
    {ss : List (Fin p × Fin p × Nat)} (hleg : ¬ (genStepLegal n t = true)) :
    genTableSteps n (t :: ss) = genTableSteps n ss := by
  have hft : (if h : genStepLegal n t = true then
      let hp := (genStepLegal_eq_true.mp h)
      some (⟨t.1, t.2.1, t.2.2, hp.1, hp.2.1, hp.2.2⟩ : TableStep n)
    else none) = none :=
    dite_eq_right hleg
  simp only [genTableSteps, List.filterMap_cons, hft]

/-- The sequence-level correspondence: the LIST executable histogram law after
a raw candidate exchange sequence represents the semantic table law after the
typed legal steps of the same sequence. Illegal steps are dropped on both
sides (identity on the histogram; no kernel factor), so the correspondence is
by induction on the raw sequence with a legality split at each head. -/
theorem gen_execTableLaw_represents {seq : List (Fin p × Fin p × Nat)}
    [FI : Fintype GenHistObs] [DEQ : DecidableEq GenHistObs] :
    ∀ (d : List ((Fin p → Fin c → Nat) × Rat)) (mu : Dist GenHistObs),
      RepresentsTables d mu →
      RepresentsTables (genExecTableLaw n seq d) (tableLaw (genTableSteps n seq) mu) := by
  induction seq with
  | nil =>
      intro d mu hrep
      simpa [genExecTableLaw, genTableSteps, tableLaw] using hrep
  | cons t ss ih =>
      intro d mu hrep
      by_cases hleg : genStepLegal n t = true
      · have hp := (genStepLegal_eq_true.mp hleg)
        have hstep : RepresentsTables (genExecStepRows d t.1 t.2.1 t.2.2)
            (FiniteKernel.apply mu
              (fixedPairQuotient color t.1 t.2.1 t.2.2 hp.1 hp.2.1 hp.2.2)) :=
          ⟨gen_execStepRows_nodup d t.1 t.2.1 t.2.2,
            gen_execStepRows_feasible d t.1 t.2.1 t.2.2 hp.1 hrep.2.1,
            fun x => gen_execStepRows_represents_step d t.1 t.2.1 t.2.2
              hp.1 hp.2.1 hp.2.2 mu hrep.2.2 hrep.1 hrep.2.1 x⟩
        have hfoldE : genExecTableLaw n (t :: ss) d
            = genExecTableLaw n ss (genExecStepRows d t.1 t.2.1 t.2.2) :=
          gen_execTableLaw_cons_of_legal hleg
        have hfoldL : tableLaw (genTableSteps n (t :: ss)) mu
            = tableLaw (genTableSteps n ss)
              (FiniteKernel.apply mu
                (fixedPairQuotient color t.1 t.2.1 t.2.2 hp.1 hp.2.1 hp.2.2)) := by
          rw [gen_tableSteps_cons_of_legal hleg]
          simp [tableLaw, List.foldl_cons]
        rw [hfoldE, hfoldL]
        exact ih _ _ hstep
      · have hfoldE : genExecTableLaw n (t :: ss) d = genExecTableLaw n ss d :=
          gen_execTableLaw_cons_of_illegal hleg
        have hfoldL : tableLaw (genTableSteps n (t :: ss)) mu
            = tableLaw (genTableSteps n ss) mu := by
          rw [gen_tableSteps_cons_of_illegal hleg]
        rw [hfoldE, hfoldL]
        exact ih d mu hrep

end GenBridge

/-! ## The per-candidate certified budget (computable)

The repair's core: the certified budget of a candidate is computed **from the
candidate's actual ordered exchange sequence** by the LIST evaluator, never
supplied externally. -/

section Budget

variable {cfg : GenConfig}

/-- The number of cards of color `j` in the configuration. -/
def genColorCount (cfg : GenConfig) (j : Fin cfg.c) : Nat :=
  (Finset.univ.filter (fun x => cfg.color x = j)).card

theorem genColorCount_eq_colorPartition (cfg : GenConfig) (j : Fin cfg.c) :
    genColorCount cfg j = (colorPartition cfg.color j).card := by
  simp [genColorCount, colorPartition]

/-- Transport a pile index into the color index type along a frame equality
`cfg.c = cfg.p`.  After the equality is substituted this is definitionally the
identity on `Fin cfg.p` (structure eta + proof irrelevance). -/
def genFrameIdx {cfg : GenConfig} (hpc : cfg.c = cfg.p) (j : Fin cfg.p) : Fin cfg.c :=
  ⟨j.val, by rw [hpc]; exact j.isLt⟩

/-- **The soundness frame.**  The conditions under which the configuration's
computable histogram budget is the budget of the *original-owner* physical
certificate:

* `pc` — the color index type is the pile index type (`cfg.c = cfg.p`), so the
  certificate's `Fin p × Fin p` table products and the configuration's
  `Fin cfg.p × Fin cfg.c` products coincide;
* `sizes` — the configuration's color counts are the pile sizes, matching the
  original-owner coloring's class sizes `(colorPartition SC j).card = nCap j`;
* `diag` — the declared start table `t0` is the diagonal table, the observation
  of the original-owner allocation for every start deck.

`genFeasible` **enforces the frame as a conjunct** (operator review
2026-12-11 §1): arbitrary colorings and start tables do not bound the
full-deck TV of a deterministic start, so the public predicate only accepts
frame-consistent configurations.  The frame is *extracted* from feasibility by
`genFrame_of_genFrameBool` — never an external hypothesis. -/
structure GenFrame (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat) : Prop where
  pc : cfg.c = cfg.p
  sizes : ∀ j : Fin cfg.p, genColorCount cfg (genFrameIdx pc j) = cfg.n j
  diag : ∀ i j : Fin cfg.p,
    t0 i (genFrameIdx pc j) = if i = j then cfg.n i else 0

/-- The color-count half of the frame as a decidable Bool check: one finite
universally quantified equation over `Fin cfg.p`; no domain scan. -/
def genFrameSizes (cfg : GenConfig) (h : cfg.c = cfg.p) : Bool :=
  decide (∀ j : Fin cfg.p, genColorCount cfg (genFrameIdx h j) = cfg.n j)

/-- The diagonal half of the frame as a decidable Bool check. -/
def genFrameDiag (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (h : cfg.c = cfg.p) : Bool :=
  decide (∀ i j : Fin cfg.p, t0 i (genFrameIdx h j) = if i = j then cfg.n i else 0)

/-- **The decidable frame check** used as the first conjunct of `genFeasible`
(operator review 2026-12-11 §1): `true` exactly when `cfg.c = cfg.p` and both
frame equations hold.  Two finite universally quantified equations over
`Fin cfg.p` — no domain enumeration. -/
def genFrameBool (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat) : Bool :=
  if h : cfg.c = cfg.p then genFrameSizes cfg h && genFrameDiag cfg t0 h else false

theorem genFrameSizes_eq_true (cfg : GenConfig) (h : cfg.c = cfg.p) :
    (genFrameSizes cfg h = true) ↔
      (∀ j : Fin cfg.p, genColorCount cfg (genFrameIdx h j) = cfg.n j) :=
  decide_eq_true_iff

theorem genFrameDiag_eq_true (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (h : cfg.c = cfg.p) :
    (genFrameDiag cfg t0 h = true) ↔
      (∀ i j : Fin cfg.p, t0 i (genFrameIdx h j) = if i = j then cfg.n i else 0) :=
  decide_eq_true_iff

/-- **Feasibility implies the frame**: the first conjunct of `genFeasible` is
the decidable frame check, so the operational soundness theorems extract
`GenFrame cfg t0` from any feasible candidate — no external frame hypothesis. -/
theorem genFrame_of_genFrameBool (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (h : genFrameBool cfg t0 = true) : GenFrame cfg t0 := by
  by_cases hpc : cfg.c = cfg.p
  · have hfb : genFrameBool cfg t0 = (genFrameSizes cfg hpc && genFrameDiag cfg t0 hpc) := by
      simp only [genFrameBool, dite_eq_left hpc]
    rw [hfb] at h
    rw [Bool.and_eq_true] at h
    exact ⟨hpc, (genFrameSizes_eq_true cfg hpc).mp h.1,
      (genFrameDiag_eq_true cfg t0 hpc).mp h.2⟩
  · have hfb : genFrameBool cfg t0 = false := by
      simp only [genFrameBool, dite_eq_right hpc]
    rw [hfb] at h
    exact absurd h (by decide)

/-- The converse: a frame-consistent configuration passes the decidable check. -/
theorem genFrameBool_of_genFrame (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (hf : GenFrame cfg t0) : genFrameBool cfg t0 = true := by
  have hfb : genFrameBool cfg t0 = (genFrameSizes cfg hf.pc && genFrameDiag cfg t0 hf.pc) := by
    simp only [genFrameBool, dite_eq_left hf.pc]
  rw [hfb, Bool.and_eq_true]
  exact ⟨(genFrameSizes_eq_true cfg hf.pc).mpr hf.sizes,
    (genFrameDiag_eq_true cfg t0 hf.pc).mpr hf.diag⟩

/-- The stationary histogram mass of a table under the uniform named-card
allocation, in the computable factorial form of
`feasibleTable_stationary_mass`: `[∏ i, (n i)! · ∏ j, (count j)!] /
[N! · ∏ z, (T z)!]`. -/
def genStatMass (cfg : GenConfig) (T : Fin cfg.p → Fin cfg.c → Nat) : Rat :=
  (∏ i, Nat.factorial (cfg.n i) : Rat) *
      (∏ j, Nat.factorial (genColorCount cfg j) : Rat) /
    ((Nat.factorial cfg.N : Rat) *
      ∏ z : Fin cfg.p × Fin cfg.c, Nat.factorial (T z.1 z.2) : Rat)

/-- `genStatMass` is exactly the stationary-margin formula of
`feasibleTable_stationary_mass` (with the color counts written through
`genColorCount`). -/
theorem genStatMass_eq_stationaryForm (cfg : GenConfig) (T : Fin cfg.p → Fin cfg.c → Nat) :
    genStatMass cfg T =
      (∏ i, Nat.factorial (cfg.n i) : Rat) *
          (∏ j, Nat.factorial ((colorPartition cfg.color j).card) : Rat) /
        ((Nat.factorial cfg.N : Rat) *
          ∏ z : Fin cfg.p × Fin cfg.c, Nat.factorial (T z.1 z.2) : Rat) := by
  simp [genStatMass, genColorCount_eq_colorPartition]

/-- The exact-rational histogram total variation of the executable law after a
sequence, run from the start table `t0` as a point mass: half the L1 distance
between the law's row masses and the stationary masses over the tables the law
lists.  Tables the law does not list contribute their full stationary mass
(the point mass never moves there), which is exactly the missing part
`1 - ∑ listed stationary masses`. -/
def genHistTVExec (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (seq : List (Fin cfg.p × Fin cfg.p × Nat)) : Rat :=
  let d := genExecTableLaw cfg.n seq [(t0, 1)]
  (1 / 2 : Rat) * ((d.map (fun row => |row.2 - genStatMass cfg row.1|)).sum
    + 1 - (d.map (fun row => genStatMass cfg row.1)).sum)

/-- **The certified budget of a candidate**: its pile telescope at its riffle
counts plus the exact histogram TV of its actual ordered exchange sequence run
from the start table.  Candidate-specific by construction — no externally
supplied budget enters anywhere. -/
def genCertifiedBudget (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (c : GenCandidate cfg.p) : Rat :=
  genTelescope cfg.n c.r + genHistTVExec cfg t0 c.seq

/-- The repaired feasibility predicate — five conjuncts, all locally checkable:

1. `genFrameBool cfg t0 = true` — the **soundness frame** (operator review
   2026-12-11 §1): arbitrary colorings and start tables do **not** bound the
   full-deck TV of a deterministic start (the coarse one-color counterexample
   has budget `0` against deck TV `1/2`; the mixed non-diagonal table has
   budget `11/24` against deck TV `≥ 5/6`).  The predicate therefore enforces
   that the configuration's color counts and start table agree with the
   original-owner certificate — the decidable check `genFrameBool` over
   `Fin cfg.p`, no domain scan.
2. `c.seq.length ≤ maxLen` — the exchange-length cutoff.
3. `∀ t ∈ c.seq, genStepLegal cfg.n t = true ∧ t.2.2 ≤ maxK` — **per-step
   legality and exchange-size cutoff** (operator review §2): O(length), not a
   domain scan.  Illegal or over-cutoff steps would otherwise be silently
   dropped by `genTableSteps`/`genExecTableLaw` while the declared cost still
   counted them, and the Python oracle `histogram_protocol.propagate` raises
   on them.
4. `∀ i, c.r i ≤ maxR` — the riffle-count cutoff.
5. `genCertifiedBudget cfg t0 c < eps` — the candidate's own certified budget
   below the threshold.

**No domain-membership scan** (the evaluability constraint of the acceptance
contract): domain membership is supplied by the fold over `genDomain`, not
re-checked here — the operational cutoff domain has ≈4.4e13 candidates, so any
membership re-scan would be non-evaluable.  Feasibility implies `GenFrame cfg
t0` via `genFrame_of_genFrameBool`: the soundness theorems obtain the frame
from the predicate itself, **without an additional externally supplied
assumption**. -/
def genFeasible (cfg : GenConfig) (t0 : Fin cfg.p → Fin cfg.c → Nat)
    (maxLen maxK maxR : Nat) (eps : Rat) (c : GenCandidate cfg.p) : Prop :=
  genFrameBool cfg t0 = true ∧ c.seq.length ≤ maxLen ∧
    (∀ t ∈ c.seq, genStepLegal cfg.n t = true ∧ t.2.2 ≤ maxK) ∧
    (∀ i, c.r i ≤ maxR) ∧ genCertifiedBudget cfg t0 c < eps

instance genFeasible_decidable (cfg : GenConfig)
    (t0 : Fin cfg.p → Fin cfg.c → Nat) (maxLen maxK maxR : Nat) (eps : Rat)
    (c : GenCandidate cfg.p) :
    Decidable (genFeasible cfg t0 maxLen maxK maxR eps c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

instance genFeasible_decidablePred (cfg : GenConfig)
    (t0 : Fin cfg.p → Fin cfg.c → Nat) (maxLen maxK maxR : Nat) (eps : Rat) :
    DecidablePred (genFeasible cfg t0 maxLen maxK maxR eps) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The components of a feasible candidate, packaged. -/
theorem genFeasible_bounds {t0 : Fin cfg.p → Fin cfg.c → Nat}
    {maxLen maxK maxR : Nat} {eps : Rat} {c : GenCandidate cfg.p}
    (hc : genFeasible cfg t0 maxLen maxK maxR eps c) :
    genFrameBool cfg t0 = true ∧ c.seq.length ≤ maxLen ∧
      (∀ t ∈ c.seq, genStepLegal cfg.n t = true ∧ t.2.2 ≤ maxK) ∧
      (∀ i, c.r i ≤ maxR) ∧ genCertifiedBudget cfg t0 c < eps := hc

/-- **Feasibility implies the frame**: `genFrameBool` is the first conjunct of
`genFeasible`, so the operational soundness theorems extract `GenFrame cfg t0`
from the predicate itself — no external hypothesis (operator review
2026-12-11 §1). -/
theorem genFeasible_frame {t0 : Fin cfg.p → Fin cfg.c → Nat}
    {maxLen maxK maxR : Nat} {eps : Rat} {c : GenCandidate cfg.p}
    (hc : genFeasible cfg t0 maxLen maxK maxR eps c) : GenFrame cfg t0 :=
  genFrame_of_genFrameBool cfg t0 hc.1

end Budget

/-! ## The six-card instance and the regression pins

The operator's counterexample and the witness are instances of the generalized
interface at `p = 3`, `N = 6`, `n = (2,2,2)`.  The color map is the
original-owner coloring; for **executable evaluation** we use the computable
representative `wcolorComp x = x / 2` (the block layout `{0,1},{2,3},{4,5}` of
`wn = (2,2,2)`), which equals the witness's original-owner color `wcolor`
(proved in the soundness section).  The certified budget depends on the color
map only through the color counts (the exchange dynamics are color-blind and the
stationary margin is the factorial formula), so `wcolorComp` — with counts
`(2,2,2)` — yields exactly the oracle's budgets. -/

section SixCard

/-! The six-card data is re-stated **locally** (definitionally equal to the
`WitnessSixCard` originals) so that the regression pins below are closed
`native_decide` checks: a `native_decide` declaration is compiled for the
comptime phase, and a constant imported from a module compiled runtime-only
(`WitnessSixCard`) is not comptime-accessible (Lean `Compiler.LCNF.Visibility`
`checkMeta`).  The local copies are `rfl`-equal to the originals, so the pins
and the physical soundness certificate refer to the same tables and pile sizes. -/

/-- Local copy of the six-card pile sizes `wn = (2,2,2)`. -/
def genWN : Fin 3 → Nat := fun _ => 2

/-- Local copy of the witness start histogram table `wT0` (the diagonal table:
each pile holds its own two cards). -/
def genWT0 : Fin 3 → Fin 3 → Nat := fun i j => if i = j then 2 else 0

theorem genWN_eq_wn : genWN = wn := rfl

theorem genWT0_eq_wT0 : genWT0 = wT0 := rfl

/-- The local size-sum proof `(∑ i, genWN i) = 6`. -/
theorem genWhsum : (∑ i : Fin 3, genWN i) = 6 := by decide

/-- The computable original-owner coloring of the six-card block layout: card
`x` belongs to block `x / 2` (blocks `{0,1}, {2,3}, {4,5}` of `wn = (2,2,2)`). -/
def wcolorComp : Fin 6 → Fin 3 := fun x => ⟨x.val / 2, by
  have hx : x.val < 6 := x.isLt
  omega⟩

/-- The six-card optimizer configuration: `N = 6`, three piles of two, three
original-owner colors.

Marked `@[reducible]` so that the projections `sixCardGenConfig.p` and
`sixCardGenConfig.c` reduce to `3` at **instance transparency**.  This is
required for the `Decidable (genFeasible sixCardGenConfig ...)` instances to
resolve: instance resolution marks instance-argument metavariables so that any
assignment made while unifying with the goal must preserve its type at instance
transparency (Lean `Meta.SynthInstance.tryResolve`, cf. Lean issue #9077), and
instance transparency does *not* delta-unfold a regular def.  Without this, the
dependent binder types `Fin cfg.p → Fin cfg.c → Nat` and `GenCandidate cfg.p`
cannot be unified against the concrete `genWT0 : Fin 3 → Fin 3 → Nat` and the
six-card candidates.  The attribute is semantically inert here: the config is a
closed structure literal whose value is exactly what unification needs to see. -/
@[reducible]
def sixCardGenConfig : GenConfig :=
  { N := 6, p := 3, n := genWN, c := 3, color := wcolorComp, hsum := genWhsum }

/-- The witness exchange schedule as raw triples: `[(0,1,1),(0,2,1),(1,2,1)]`
repeated four times (the Python oracle's `WITNESS_SEQ`). -/
def witnessTriple : List (Fin 3 × Fin 3 × Nat) := [(0, 1, 1), (0, 2, 1), (1, 2, 1)]

def witnessSeq : List (Fin 3 × Fin 3 × Nat) :=
  witnessTriple ++ witnessTriple ++ witnessTriple ++ witnessTriple

/-- The witness terminal riffle counts: fourteen per pile. -/
def witnessR : Fin 3 → Nat := fun _ => 14

/-- The witness candidate: the 12-exchange schedule with fourteen riffles per
pile (declared cost `12 + 42 = 54`). -/
def witnessGenCandidate : GenCandidate 3 := { seq := witnessSeq, r := witnessR }

/-- The operator's counterexample riffle counts `(13, 13, 14)`. -/
def zeRiffles : Fin 3 → Nat := fun i => if i = 0 then 13 else if i = 1 then 13 else 14

/-- The zero-exchange candidate: empty exchange sequence, riffles `(13,13,14)`
(the operator's rejected counterexample, declared cost `40`). -/
def zeroExchangeCandidate : GenCandidate 3 := { seq := [], r := zeRiffles }

/-- The one-exchange candidate: a single `(0,1,1)` exchange, riffles `(13,13,14)`
(the P5 contrast: same riffles as the zero-exchange candidate, different
sequence, hence a different certified budget). -/
def oneExchangeCandidate : GenCandidate 3 := { seq := [(0, 1, 1)], r := zeRiffles }

/-- **P1 / C3 — the zero-exchange regression.**  The operator's counterexample
is rejected: the empty exchange sequence with riffles `(13,13,14)` has certified
budget `telescope(13,13,14) + actualHistTV(empty) = 5/16384 + 89/90 =
11669008/11796480 ≥ 1/1000`, so it is **not** feasible. -/
theorem gen_zeroExchange_not_feasible :
    ¬ genFeasible sixCardGenConfig wT0 0 1 14 (1 / 1000) zeroExchangeCandidate := by
  rw [← genWT0_eq_wT0]
  native_decide

/-- **P4 — the witness remains feasible** at the operational cutoff: bounds
`(12, 14)` hold and the certified budget `10351/11796480 < 1/1000`. -/
theorem gen_witness_feasible :
    genFeasible sixCardGenConfig wT0 12 1 14 (1 / 1000) witnessGenCandidate := by
  rw [← genWT0_eq_wT0]
  native_decide

/-- **P4 / C6 — the witness certified budget pin**: exactly
`telescope(14,14,14) + actualHistTV(witnessSeq) = 3/16384 + 8191/11796480 =
10351/11796480`, the oracle-confirmed value. -/
theorem gen_witness_budget_pin :
    genCertifiedBudget sixCardGenConfig wT0 witnessGenCandidate = 10351 / 11796480 := by
  rw [← genWT0_eq_wT0]
  native_decide

end SixCard

/-! ## Physical soundness of the certified budget (Piece 4)

The certified budget `genCertifiedBudget cfg t0 c = genTelescope cfg.n c.r +
genHistTVExec cfg t0 c.seq` is **candidate-specific**: the histogram term is
the exact total variation of the LIST evaluator run from the start table `t0`
along the candidate's *actual ordered exchange sequence* `c.seq`.  This
section proves that the budget is an upper bound of the **actual deck-level
total variation** of the candidate's literal physical kernel
(`genPhysicalKernel cfg c`: the candidate's exchange list followed by its
terminal riffles), via the arbitrary-pile deck certificate
`arbitraryPile_deck_certificate`.

The bridge has three moving parts, all reuse of established mathematics:

1. **Start point.**  The certificate's histogram run starts at the observation
   of the original-owner allocation `A0 = obsAlloc (blockCap …) d0`, colored by
   its own owner `SC = A0.val`.  Because `ownerCell SC A0 x = (A0.val x,
   A0.val x)` is the diagonal, `histObserve SC A0` is the table observation of
   the diagonal table — for **every** start deck `d0` (the value is
   `d0`-independent).  The frame's `diag` conjunct — supplied by `genFeasible`
   itself, not an external hypothesis — identifies the candidate's declared
   start table `t0` with this diagonal.

2. **Run correspondence.**  The candidate's exchange list, built at the block
   capacities `nCap = genBlockCap cfg.N cfg.p cfg.n`, maps to the typed table
   steps `genTableSteps nCap c.seq`; the composed quotient kernels are exactly
   the schedule's `tableLaw` (`w_compList_tableLaw`), and the LIST evaluator
   `genExecTableLaw nCap c.seq` represents that `tableLaw` from the point mass
   (`gen_execTableLaw_represents` + `representsTables_pointMass`).

3. **Stationary match + conversion.**  The certificate's stationary margin is
   the factorial formula `feasibleTable_stationary_mass`; the frame conjuncts
   `pc` (color index type = pile index type) and `sizes` (color counts = pile
   sizes) identify it with `genStatMass cfg`.  The carrier-form total variation
   then equals the LIST form `genHistTVExec` by an induction on the sparse law
   (`gen_listSum_carrier_eq`).

**Why the frame is necessary (not a weakening).**  The certificate's histogram
TV is computed in the *original-owner* coloring, whose color-class sizes are
automatically the pile sizes `nCap`, and starts at the diagonal.  A generic
`GenConfig` with an arbitrary coloring and an arbitrary start table need not
match — the operator's two counterexamples (review 2026-12-11 §1) are exactly
such pairs: a coarse one-color configuration has budget `0` against deck TV
`1/2`, and a mixed non-diagonal start table has budget `11/24` against deck TV
`≥ 5/6`.  The frame `{pc, sizes, diag}` is exactly the condition that the
configuration's color counts and start table agree with the original-owner
certificate, so **`genFeasible` enforces it as its first conjunct** (the
decidable check `genFrameBool`, no domain scan) and the soundness theorems
extract it from feasibility via `genFrame_of_genFrameBool` — never an external
assumption.  It holds computationally for the six-card instance. -/

section ListSumConversion

variable {N p c : Nat} {n : Fin p → Nat} {color : Fin N → Fin c}

local notation "ConvObs" => @GenericQuotient.ReachObs (Allocation N p n)
  (Fin p × Fin c → Int) (signedHist color)

/-- **Carrier↔LIST conversion (the sparse-law induction).**  For a sparse law
`d` whose rows are distinct feasible tables, the carrier-form L1 sum of the
`tableProb` readout minus a nonnegative normalized table formula `statF` equals
the LIST form `∑|row mass − statF row| + 1 − ∑ statF row`.  The `+1 − ∑ statF`
is exactly the stationary mass of the tables the law does **not** list (the
point mass never moves there, so their readout is `0` and they contribute their
full formula value).  Induction on the sparse law: the head row contributes
`|S.2 − statF S|` and removes its own preimage's formula value `statF S` from
the tail sum (the tail's readout mass at that preimage is `0` by distinctness). -/
theorem gen_listSum_carrier_eq (statF : (Fin p → Fin c → Nat) → Rat)
    (d : List ((Fin p → Fin c → Nat) × Rat))
    [FI : Fintype ConvObs] [DEQ : DecidableEq ConvObs]
    (hnodup : (d.map Prod.fst).Nodup)
    (hfeas : ∀ row ∈ d, tableFeasible color n row.1)
    (hnn : ∀ T, 0 ≤ statF T)
    (hnorm : ∑ x : ConvObs, statF (tableOf x) = 1) :
    ∑ x : ConvObs, |tableProb d x - statF (tableOf x)| =
      (d.map (fun row => |row.2 - statF row.1|)).sum
        + 1 - (d.map (fun row => statF row.1)).sum := by
  revert hnodup hfeas
  induction d with
  | nil =>
      intro _ _
      have hsum : ∑ x : ConvObs, |tableProb [] x - statF (tableOf x)|
          = ∑ x : ConvObs, statF (tableOf x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [tableProb_nil, zero_sub, abs_neg, abs_of_nonneg (hnn _)]
      rw [hsum, hnorm]
      simp
  | cons S rec ih =>
      intro hnodup hfeas
      have hSfeas : tableFeasible color n S.1 := hfeas S List.mem_cons_self
      have hrecnodup : (rec.map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
      have hSnotin : S.1 ∉ rec.map Prod.fst := (List.nodup_cons.mp hnodup).1
      have hrecfeas : ∀ row ∈ rec, tableFeasible color n row.1 :=
        fun row hrow => hfeas row (List.mem_cons_of_mem S hrow)
      -- the unique preimage of the head table
      set xstar := tableObs hSfeas with hxstar_def
      have htxstar : tableOf xstar = S.1 := tableOf_tableObs hSfeas
      have htpHead : tableProb (S :: rec) xstar = S.2 := by
        rw [tableProb_cons, ite_eq_left htxstar.symm]
      have htpRec : tableProb rec xstar = 0 := by
        apply tableProb_eq_zero rec xstar
        intro row hrow hcon
        exact hSnotin (List.mem_map.mpr ⟨row, hrow, hcon.trans htxstar⟩)
      -- split the carrier sum at the preimage
      have hsplit : ∑ x : ConvObs, |tableProb (S :: rec) x - statF (tableOf x)|
          = |tableProb (S :: rec) xstar - statF (tableOf xstar)|
            + ∑ x ∈ (Finset.univ : Finset ConvObs).erase xstar,
              |tableProb (S :: rec) x - statF (tableOf x)| := by
        have hmem : xstar ∉ (Finset.univ : Finset ConvObs).erase xstar :=
          fun h => (Finset.mem_erase.mp h).1 rfl
        have h1 := Finset.sum_insert
          (f := fun x => |tableProb (S :: rec) x - statF (tableOf x)|)
          (s := (Finset.univ : Finset ConvObs).erase xstar) (a := xstar) hmem
        rw [Finset.insert_erase (Finset.mem_univ xstar)] at h1
        exact h1
      rw [hsplit, htpHead, htxstar]
      -- off the preimage the head row does not match, so the readout is the tail's
      have htail : ∑ x ∈ (Finset.univ : Finset ConvObs).erase xstar,
          |tableProb (S :: rec) x - statF (tableOf x)|
          = ∑ x ∈ (Finset.univ : Finset ConvObs).erase xstar,
            |tableProb rec x - statF (tableOf x)| := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxne : x ≠ xstar := (Finset.mem_erase.mp hx).1
        have htxne : tableOf x ≠ S.1 := by
          intro hcon
          apply hxne
          apply tableOf_injective
          rw [htxstar]
          exact hcon
        rw [tableProb_cons, ite_eq_right (Ne.symm htxne)]
      rw [htail]
      -- the tail erase-sum is the full tail sum minus the preimage term
      have hfull : ∑ x : ConvObs, |tableProb rec x - statF (tableOf x)|
          = |tableProb rec xstar - statF (tableOf xstar)|
            + ∑ x ∈ (Finset.univ : Finset ConvObs).erase xstar,
              |tableProb rec x - statF (tableOf x)| := by
        have hmem : xstar ∉ (Finset.univ : Finset ConvObs).erase xstar :=
          fun h => (Finset.mem_erase.mp h).1 rfl
        have h1 := Finset.sum_insert
          (f := fun x => |tableProb rec x - statF (tableOf x)|)
          (s := (Finset.univ : Finset ConvObs).erase xstar) (a := xstar) hmem
        rw [Finset.insert_erase (Finset.mem_univ xstar)] at h1
        exact h1
      have hgxstar : |tableProb rec xstar - statF (tableOf xstar)| = statF S.1 := by
        rw [htpRec, htxstar, zero_sub, abs_neg, abs_of_nonneg (hnn _)]
      have hE : ∑ x ∈ (Finset.univ : Finset ConvObs).erase xstar,
          |tableProb rec x - statF (tableOf x)|
          = (∑ x : ConvObs, |tableProb rec x - statF (tableOf x)|) - statF S.1 := by
        rw [hgxstar] at hfull
        linarith
      rw [hE, ih hrecnodup hrecfeas]
      simp only [List.map_cons, List.sum_cons]
      ring

end ListSumConversion

section PhysicalSoundness

variable {cfg : GenConfig}

/-- The block capacities as a capacity function: `genBlockCap N p n i` is
definitionally `(blockCap N p n i).card`, so it is *definitionally* the
capacity parameter of the certificate's `PairExchange`/`deckStep` types, and
pointwise equal to `n` by `blockCap_card`. -/
def genBlockCap (N p : Nat) (n : Fin p → Nat) : Fin p → Nat :=
  fun i => (blockCap N p n i).card

theorem genBlockCap_card (N p : Nat) (n : Fin p → Nat) (hsum : (∑ i, n i) = N)
    (i : Fin p) :
    genBlockCap N p n i = n i :=
  blockCap_card N p n hsum i

/-- The candidate's exchange list as typed `PairExchange`s at the block
capacities `genBlockCap N p n` — the exact capacity parameter of the
certificate's `deckStep`/`exchangeCosted`, so **no proof transport is needed**.
Illegal raw steps are dropped, matching `genExecTableLaw` and `genTableSteps`. -/
def genPairExchanges (N p : Nat) (n : Fin p → Nat)
    (seq : List (Fin p × Fin p × Nat)) : List (PairExchange p (genBlockCap N p n)) :=
  (genTableSteps (genBlockCap N p n) seq).map
    (fun s => ⟨s.i, s.j, s.k, s.hij, s.hki, s.hkj⟩)

/-- **The candidate's literal physical kernel**: the candidate's ordered
exchange list (unit cost) followed by its terminal riffles (unit weight).  This
is *definitionally* the kernel of `arbitraryPile_deck_certificate` instantiated
at the candidate, so the soundness theorems are about exactly the executable
the optimizer selects. -/
noncomputable def genPhysicalKernel (cfg : GenConfig) (c : GenCandidate cfg.p) :
    FiniteKernel (Deck cfg.N) (Deck cfg.N) :=
  ProtocolCertificate.kernelOfCosted
    ((genPairExchanges cfg.N cfg.p cfg.n c.seq).map
      (fun s => PairExchange.exchangeCosted cfg.hsum s 1 zero_le_one) ++
     physicalRiffleList cfg.N cfg.p cfg.n cfg.hsum c.r (fun _ => 1)
       (fun _ => zero_le_one))

/-- The stationary mass formula is nonnegative (a ratio of products of
factorials). -/
theorem genStatMass_nonneg (cfg : GenConfig) (T : Fin cfg.p → Fin cfg.c → Nat) :
    0 ≤ genStatMass cfg T := by
  unfold genStatMass
  positivity

/-- Legality of a raw step is capacity-independent along pointwise-equal
capacities. -/
theorem genStepLegal_congr {p : Nat} {n n' : Fin p → Nat} (hn : ∀ i, n' i = n i)
    (t : Fin p × Fin p × Nat) :
    genStepLegal n' t = genStepLegal n t := by
  have h1 : n' t.1 = n t.1 := hn _
  have h2 : n' t.2.1 = n t.2.1 := hn _
  simp only [genStepLegal, h1, h2]

/-- The LIST evaluator is capacity-independent along pointwise-equal
capacities (the exchange-row update `genExecStepRows` does not read the
capacities; only the legality filter does, and that is capacity-invariant). -/
theorem gen_execTableLaw_congr_cap {p c : Nat} {n n' : Fin p → Nat}
    (hn : ∀ i, n' i = n i) (seq : List (Fin p × Fin p × Nat))
    (d : List ((Fin p → Fin c → Nat) × Rat)) :
    genExecTableLaw n' seq d = genExecTableLaw n seq d := by
  induction seq generalizing d with
  | nil => rfl
  | cons t ss ih =>
    have hleg : genStepLegal n' t = genStepLegal n t := genStepLegal_congr hn t
    simp only [genExecTableLaw, List.foldl_cons, hleg]
    exact ih _

/-- The diagonal start table at the block capacities: pile `i` holds exactly its
own `genBlockCap N p n i` cards and nothing else. -/
def genDiagTable (N p : Nat) (n : Fin p → Nat) : Fin p → Fin p → Nat :=
  fun i j => if i = j then genBlockCap N p n i else 0

/-- The diagonal table is feasible at the original-owner coloring of any start
deck: the rows are the block capacities, and the color-class sizes of the
original-owner coloring are the block capacities too (the pile `j` of
`obsAlloc d0` is the image `(blockCap N p n j).image d0` of a bijection). -/
theorem genDiagTable_feas (N p : Nat) (n : Fin p → Nat) (hsum : (∑ i, n i) = N)
    (d0 : Deck N) :
    tableFeasible (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val
      (genBlockCap N p n) (genDiagTable N p n) := by
  refine ⟨?_, ?_⟩
  · intro i
    show ∑ j : Fin p, (if i = j then genBlockCap N p n i else 0) = genBlockCap N p n i
    exact (Finset.sum_eq_single i (fun b _ hb => ite_eq_right (Ne.symm hb))
      (fun h => absurd (Finset.mem_univ i) h)).trans (ite_eq_left rfl)
  · intro j
    show ∑ i : Fin p, (if i = j then genBlockCap N p n i else 0)
        = (colorPartition (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val j).card
    have hL : ∑ i : Fin p, (if i = j then genBlockCap N p n i else 0)
        = genBlockCap N p n j :=
      (Finset.sum_eq_single j (fun b _ hb => ite_eq_right hb)
        (fun h => absurd (Finset.mem_univ j) h)).trans (ite_eq_left rfl)
    rw [hL]
    show genBlockCap N p n j
        = (pileCard (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0) j).card
    rw [obsAlloc_pileCard, Finset.card_image_of_injective _ (Equiv.injective d0)]
    rfl

/-- **Generalized start point** (`wh0` of the six-card witness, at arbitrary
block capacities and an arbitrary start deck): the original-owner observation of
`obsAlloc d0` is the diagonal table.  Every card sits in its owner's pile under
the original-owner coloring, so the cell `(a, a)` carries exactly the
`genBlockCap N p n a` cards of pile `a` and the off-diagonal cells are empty. -/
theorem gen_histObserve_obsAlloc (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ i, n i) = N) (d0 : Deck N) :
    histObserve N p p (genBlockCap N p n)
      (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0).val
      (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0)
    = tableObs (genDiagTable_feas N p n hsum d0) := by
  set A0 := obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d0 with hA0def
  set SC := A0.val with hSCdef
  refine Subtype.ext ?_
  rw [tableObs_val]
  funext z
  show signedHist SC A0 z = ((genDiagTable N p n z.1 z.2 : Nat) : Int)
  rcases z with ⟨a, b⟩
  show signedHist SC A0 (a, b) = ((genDiagTable N p n a b : Nat) : Int)
  by_cases hab : a = b
  · -- diagonal cell `(a, a)`: exactly the cards of pile `a`
    rw [← hab]
    have hcell : ∀ x : Fin N, ownerCell SC A0 x = (a, a) ↔ A0.val x = a := by
      intro x
      have hco : ownerCell SC A0 x = (A0.val x, A0.val x) := rfl
      rw [hco, Prod.mk.injEq]
      exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
    have hfilter : (Finset.univ.filter (fun x : Fin N => ownerCell SC A0 x = (a, a)))
        = Finset.univ.filter (fun x : Fin N => A0.val x = a) :=
      Finset.filter_congr (fun x _ => hcell x)
    have hcard : (Finset.univ.filter (fun x : Fin N =>
        ownerCell SC A0 x = (a, a))).card = genBlockCap N p n a := by
      rw [hfilter]
      show (pileCard A0 a).card = genBlockCap N p n a
      exact pileCard_card A0 a
    have h1 : signedHist SC A0 (a, a) = (genBlockCap N p n a : Int) := by
      show ((Finset.univ.filter (fun x : Fin N =>
          ownerCell SC A0 x = (a, a))).card : Int) = (genBlockCap N p n a : Int)
      rw [hcard]
    rw [h1]
    show (genBlockCap N p n a : Int) = ((genDiagTable N p n a a : Nat) : Int)
    have hT : genDiagTable N p n a a = genBlockCap N p n a := by simp [genDiagTable]
    rw [hT]
  · -- off-diagonal cell `(a, b)`, `a ≠ b`: no card maps there
    have hempty : (Finset.univ.filter
        (fun x : Fin N => ownerCell SC A0 x = (a, b))) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      intro x _ h
      have h1 : A0.val x = a := congrArg Prod.fst h
      have h2 : A0.val x = b := congrArg Prod.snd h
      exact hab (h1.symm.trans h2)
    have hcard0 : signedHist SC A0 (a, b) = (0 : Int) := by
      show ((Finset.univ.filter
          (fun x : Fin N => ownerCell SC A0 x = (a, b))).card : Int) = 0
      rw [hempty]
      simp
    rw [hcard0]
    show (0 : Int) = ((genDiagTable N p n a b : Nat) : Int)
    have hT : genDiagTable N p n a b = 0 := by simp [genDiagTable, hab]
    rw [hT]
    simp

end PhysicalSoundness

end GeneralOptimizer
end FiniteDeck
end Shufflemath