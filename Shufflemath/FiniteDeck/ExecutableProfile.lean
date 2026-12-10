module

public import Mathlib.Tactic

public import Shufflemath.FiniteDeck.FixedPairExchange
public import Shufflemath.FiniteDeck.FixedPairQuotient
public import Shufflemath.FiniteDeck.HistogramKernel
public import Shufflemath.FiniteDeck.ProfileCount
public import Shufflemath.FiniteDeck.ProductOfBinomial
public import Shufflemath.FiniteDeck.HistogramCounts
public import Shufflemath.FiniteDeck.HistogramQuotient
public import Shufflemath.FiniteDeck.FeasibleTable

-- `execQuotientMass_eq_fixedPairQuotient_mass` registers a local `Fintype`
-- instance for the reachable histogram quotient via `Fintype.ofSurjective
-- (histObserve ...)` (the established `histStationary_reversible` pattern);
-- it is a genuine instance needed by `Dist.map_mass_eq_univ_fiber`, so the
-- haveILetI style linter is a false positive here.
set_option linter.style.haveILetI false

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

/-!
# The executable profile bridge (guide §3a)

This module builds the **executable** side of the arbitrary-pile fixed-pair
quotient: a bounded finite profile domain, an integer product-of-binomials
numerator, and a destination-aggregated quotient mass — all computable, with
no allocation enumeration — together with the semantic bridge theorems that
identify the executable mass with

* `HistogramQuotient.fixedPairQuotientMass` (the guarded product-of-binomial
  sum over the image of the microscopic pick pairs), and
* the destination row mass of `FixedPairQuotient.fixedPairQuotient`.

The profile domain is `a, b : Fin c → Fin (k+1)` filtered to sum `k` with each
component bounded by the corresponding table entry — the same enumeration as
`experiments/histogram_protocol.py` (`transition_row`), where zero terms can
be omitted but mass from repeated destination keys is never discarded.
Representatives of profile families are chosen **only in proofs**
(`pickProfileFamily_card_eq_guarded`), never in the evaluator.
-/

variable {N p c : Nat} {n : Fin p → Nat} {color : Fin N → Fin c}

/-! ## The bounded executable profile domain -/

/-- A **bounded profile**: per-color counts represented as `Fin (k+1)` values,
so the whole domain is a computable finite type (no `Nat`-valued unbounded
functions). -/
abbrev BoundedProfile (c k : Nat) : Type := Fin c → Fin (k + 1)

/-- The executable profile domain of a pile row at exchange size `k`: the
profiles summing to `k` whose components are each bounded by the row entry
(the `profiles` enumeration bound `min (src h) k` of
`experiments/histogram_protocol.py`; the `Fin (k+1)` type already caps
components at `k`). -/
def execProfiles (src : Fin c → Nat) (k : Nat) : Finset (BoundedProfile c k) :=
  (Finset.univ : Finset (BoundedProfile c k)).filter
    (fun a => (∑ h, (a h).val) = k ∧ ∀ h, (a h).val ≤ src h)

theorem mem_execProfiles {src : Fin c → Nat} {k : Nat} {a : BoundedProfile c k} :
    a ∈ execProfiles src k ↔
      ((∑ h, (a h).val) = k ∧ ∀ h, (a h).val ≤ src h) := by
  simp [execProfiles]

/-! ## The executable numerator, update, and quotient mass -/

/-- The executable numerator of a bounded profile pair: the integer product of
the two per-pile per-color binomials, computed once. -/
def execNumerator (src dst : Fin c → Nat) {k : Nat}
    (a b : BoundedProfile c k) : Nat :=
  (∏ h, Nat.choose (src h) (a h).val) * (∏ h, Nat.choose (dst h) (b h).val)

/-- The executable destination table of a bounded profile pair: the
`ProductOfBinomial.profileUpdateH` update in Nat coordinates. No underflow:
the profile components are bounded by the row entries
(`execProfiles`' filter). -/
def execUpdate (H : Fin p → Fin c → Nat) (i j : Fin p)
    {k : Nat} (a b : BoundedProfile c k) : Fin p → Fin c → Nat :=
  fun l h => if l = i then H i h - (a h).val + (b h).val
    else if l = j then H j h - (b h).val + (a h).val
    else H l h

/-- The executable landing set: bounded profile pairs whose update lands
exactly on the destination table `T`. -/
def execLandingSet (H : Fin p → Fin c → Nat) (i j : Fin p) (k : Nat)
    (T : Fin p → Fin c → Nat) : Finset (BoundedProfile c k × BoundedProfile c k) :=
  ((execProfiles (H i) k).product (execProfiles (H j) k)).filter
    (fun ab => execUpdate H i j ab.1 ab.2 = T)

/-- The executable fixed-pair quotient mass of destination table `T`: the
sum of the integer binomial products over the bounded profile pairs whose
update lands on `T`, divided **once** by the two-pile denominator
`choose (∑ h, H i h) k * choose (∑ h, H j h) k` — the capacities read off the
table's own row sums, exactly as `histogram_protocol.transition_row` reads
them off `_capacities`. -/
def execQuotientMass (H : Fin p → Fin c → Nat) (i j : Fin p) (k : Nat)
    (T : Fin p → Fin c → Nat) : Rat :=
  (∑ ab ∈ execLandingSet H i j k T, execNumerator (H i) (H j) ab.1 ab.2) /
    ((Nat.choose (∑ h, H i h) k * Nat.choose (∑ h, H j h) k : Nat) : Rat)

/-! ## Feasible tables and the ReachObs equivalence -/

/-- A table is **feasible** for the coloring when its row sums are the pile
capacities and its column sums are the color totals — the hypotheses of
`FeasibleTable.feasibleAlloc`. -/
def tableFeasible (color : Fin N → Fin c) (n : Fin p → Nat)
    (T : Fin p → Fin c → Nat) : Prop :=
  (∀ i, ∑ h, T i h = n i) ∧ (∀ j, ∑ i, T i j = (colorPartition color j).card)

/-- **Reachable ⇒ feasible**: the table read off any reachable signed
histogram (`histogramRowSum`, `histogramColumnSum`, nonnegative `signedHist`)
is feasible. -/
theorem tableFeasible_of_reachObs
    (x : @GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin c → Int) (signedHist color)) :
    tableFeasible color n (fun i j => (x.val (i, j)).toNat) := by
  obtain ⟨A, hA⟩ := x.property
  have htoNat : ∀ l h, (x.val (l, h)).toNat = ownerHist color A (l, h) := by
    intro l h
    rw [← congrFun hA (l, h)]
    exact signedHist_toNat_eq_ownerHist A l h
  constructor
  · intro i
    rw [Finset.sum_congr rfl (fun h _ => htoNat i h), histogramRowSum color A i]
    exact A.property i
  · intro j
    rw [Finset.sum_congr rfl (fun i _ => htoNat i j)]
    exact histogramColumnSum color A j

/-- **Feasible ⇒ reachable**: every feasible table is realized by
`FeasibleTable.feasibleTable_reachableHist` — no allocations are computed to
enumerate tables; the representative exists by the structural construction. -/
theorem reachObs_of_tableFeasible {T : Fin p → Fin c → Nat}
    (hT : tableFeasible color n T) :
    ∃ x : @GenericQuotient.ReachObs (Allocation N p n)
      (Fin p × Fin c → Int) (signedHist color),
      x.val = fun z => (T z.1 z.2 : Int) := by
  have hC : ∀ j, ∑ i, T i j = (colorPartition color j).card := hT.2
  have hrow : ∀ i, ∑ j, T i j = n i := hT.1
  refine ⟨feasibleTable_reachableHist n color T hC hrow, ?_⟩
  rfl

/-! ## Feasibility preservation under one exchange step -/

/-- The defining case split of `execUpdate`, as a rewrite lemma (beta/delta
reduction is definitional, so this is `rfl`). -/
theorem execUpdate_apply (H : Fin p → Fin c → Nat) (i j : Fin p)
    {k : Nat} (a b : BoundedProfile c k) (l : Fin p) (h : Fin c) :
    execUpdate H i j a b l h =
      if l = i then H i h - (a h).val + (b h).val
      else if l = j then H j h - (b h).val + (a h).val
      else H l h := rfl

/-- **Feasibility is preserved by one exchange step**: if `H` is feasible for
the capacities and colors, `i ≠ j`, and the bounded profile pair `(a, b)`
respects the table's own row bounds (`execProfiles` membership), then updating
rows `i` and `j` keeps the table feasible.  The row sums shift by `(+k) - k`,
so they are unchanged; each column sum is preserved because the changes
`(-a_h + b_h)` at row `i` and `(+a_h - b_h)` at row `j` cancel pointwise —
this is the feasibility half of the `RepresentsTables` preservation needed to
iterate the one-step semantic bridge along a whole schedule. -/
theorem execUpdate_tableFeasible (H : Fin p → Fin c → Nat) (i j : Fin p)
    (hij : i ≠ j) {k : Nat} (hH : tableFeasible color n H)
    {a b : BoundedProfile c k}
    (ha : a ∈ execProfiles (H i) k) (hb : b ∈ execProfiles (H j) k) :
    tableFeasible color n (execUpdate H i j a b) := by
  obtain ⟨haSum, haLe⟩ := mem_execProfiles.mp ha
  obtain ⟨hbSum, hbLe⟩ := mem_execProfiles.mp hb
  constructor
  · intro l
    by_cases hl : l = i
    · rw [hl]
      have hpt : ∀ h : Fin c, execUpdate H i j a b i h + (a h).val = H i h + (b h).val := by
        intro h
        have ha' : (a h).val ≤ H i h := haLe h
        rw [execUpdate_apply]
        rw [ite_eq_left (show i = i from rfl)]
        omega
      have h1 : ∑ h : Fin c, (execUpdate H i j a b i h + (a h).val)
          = ∑ h : Fin c, (H i h + (b h).val) :=
        Finset.sum_congr rfl (fun h _ => hpt h)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      rw [haSum, hbSum, hH.1 i] at h1
      omega
    · by_cases hlj : l = j
      · rw [hlj]
        have hpt : ∀ h : Fin c, execUpdate H i j a b j h + (b h).val = H j h + (a h).val := by
          intro h
          have hb' : (b h).val ≤ H j h := hbLe h
          rw [execUpdate_apply]
          rw [ite_eq_right (show ¬(j = i) from Ne.symm hij)]
          rw [ite_eq_left (show j = j from rfl)]
          omega
        have h1 : ∑ h : Fin c, (execUpdate H i j a b j h + (b h).val)
            = ∑ h : Fin c, (H j h + (a h).val) :=
          Finset.sum_congr rfl (fun h _ => hpt h)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
        rw [haSum, hbSum, hH.1 j] at h1
        omega
      · have hpt : ∀ h : Fin c, execUpdate H i j a b l h = H l h := by
          intro h
          rw [execUpdate_apply, ite_eq_right hl, ite_eq_right hlj]
        have h1 : ∑ h : Fin c, execUpdate H i j a b l h = ∑ h : Fin c, H l h :=
          Finset.sum_congr rfl (fun h _ => hpt h)
        rw [h1]
        exact hH.1 l
  · intro jcol
    have hjmem : j ∈ (Finset.univ.erase i : Finset (Fin p)) :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hjn2 : j ∉ (Finset.univ.erase i).erase j := by
      intro h
      have := Finset.mem_erase.mp h
      exact this.1 rfl
    have hin : i ∉ insert j ((Finset.univ.erase i).erase j) := by
      intro h
      rw [Finset.mem_insert] at h
      rcases h with h | h
      · exact hij h
      · have h3 := Finset.mem_erase.mp h
        have h4 := Finset.mem_erase.mp h3.2
        exact absurd rfl h4.1
    have hdecomp : (Finset.univ : Finset (Fin p)) =
        insert i (insert j ((Finset.univ.erase i).erase j)) := by
      rw [Finset.insert_erase hjmem, Finset.insert_erase (Finset.mem_univ i)]
    have hsumf : ∑ l : Fin p, execUpdate H i j a b l jcol
        = execUpdate H i j a b i jcol + (execUpdate H i j a b j jcol
          + ∑ l ∈ (Finset.univ.erase i).erase j, execUpdate H i j a b l jcol) := by
      conv_lhs => rw [hdecomp]
      rw [Finset.sum_insert hin, Finset.sum_insert hjn2]
    have hsumH : ∑ l : Fin p, H l jcol
        = H i jcol + (H j jcol + ∑ l ∈ (Finset.univ.erase i).erase j, H l jcol) := by
      conv_lhs => rw [hdecomp]
      rw [Finset.sum_insert hin, Finset.sum_insert hjn2]
    have hvi : execUpdate H i j a b i jcol = H i jcol - (a jcol).val + (b jcol).val := by
      rw [execUpdate_apply, ite_eq_left (show i = i from rfl)]
    have hvj : execUpdate H i j a b j jcol = H j jcol - (b jcol).val + (a jcol).val := by
      rw [execUpdate_apply, ite_eq_right (Ne.symm hij), ite_eq_left (show j = j from rfl)]
    have hrest : ∀ l ∈ (Finset.univ.erase i).erase j,
        execUpdate H i j a b l jcol = H l jcol := by
      intro l hl
      have hl' := Finset.mem_erase.mp hl
      have hli : l ≠ i := (Finset.mem_erase.mp hl'.2).1
      rw [execUpdate_apply, ite_eq_right hli, ite_eq_right hl'.1]
    have hrestsum : ∑ l ∈ (Finset.univ.erase i).erase j, execUpdate H i j a b l jcol
        = ∑ l ∈ (Finset.univ.erase i).erase j, H l jcol :=
      Finset.sum_congr rfl hrest
    have hkey : (H i jcol - (a jcol).val + (b jcol).val)
        + (H j jcol - (b jcol).val + (a jcol).val) = H i jcol + H j jcol := by
      have ha' : (a jcol).val ≤ H i jcol := haLe jcol
      have hb' : (b jcol).val ≤ H j jcol := hbLe jcol
      omega
    have hcard : ∑ l : Fin p, H l jcol = (colorPartition color jcol).card := hH.2 jcol
    rw [hsumH] at hcard
    rw [hsumf, hrestsum, hvi, hvj]
    omega

/-! ## Pick profiles respect the table bounds -/

/-- A pick profile component is bounded by the pile's row entry: the pick is
a subset of the pile, so its per-color count is at most the pile's per-color
count (`mapPick_subset` + `ownerHist_eq`). -/
theorem pickProfile_le_ownerHist (A : Allocation N p n) (i : Fin p) (k : Nat)
    (u : Pick (n i) k) (h : Fin c) :
    pickProfile color A i k u h ≤ ownerHist color A (i, h) := by
  simp only [pickProfile, ownerHist_eq]
  have hsub : (mapPick A i u).filter (fun x => color x = h) ⊆
      (pileCard A i).filter (fun x => color x = h) :=
    Finset.filter_subset_filter _ (mapPick_subset A i u)
  exact Finset.card_le_card hsub

/-- A pick profile component is at most `k` (each component is at most the
profile sum, which is `k` by `pickProfile_sum`). -/
theorem pickProfile_le_k (A : Allocation N p n) (i : Fin p) (k : Nat)
    (u : Pick (n i) k) (h : Fin c) :
    pickProfile color A i k u h ≤ k := by
  have hsum := pickProfile_sum color A i k u
  have hle : pickProfile color A i k u h ≤ ∑ j, pickProfile color A i k u j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ h)
  omega

/-! ## The bridge to the guarded product-of-binomial numerator -/

/-- On the executable domain the numerator is positive: every binomial has its
second argument bounded by its first (the `execProfiles` component bound), so
`Nat.choose_pos` applies factorwise. -/
theorem execNumerator_pos {H' : Fin p → Fin c → Nat} {i j : Fin p} {k : Nat}
    {a b : BoundedProfile c k}
    (ha : a ∈ execProfiles (H' i) k) (hb : b ∈ execProfiles (H' j) k) :
    0 < execNumerator (H' i) (H' j) a b := by
  simp only [execNumerator]
  refine mul_pos (Finset.prod_pos ?_) (Finset.prod_pos ?_)
  · intro h _; exact Nat.choose_pos ((mem_execProfiles.mp ha).2 h)
  · intro h _; exact Nat.choose_pos ((mem_execProfiles.mp hb).2 h)

/-- **Executable numerator = guarded numerator.**  On bounded profiles summing
to `k`, the executable integer product of binomials is exactly the
`guardedProfileNumerator` of the realized signed histogram (the guard fires
because both profile sums are `k`). -/
theorem execNumerator_eq_guardedProfileNumerator
    {H' : Fin p → Fin c → Nat} {i j : Fin p} {k : Nat} {A : Allocation N p n}
    (hA : ∀ z, signedHist color A z = (H' z.1 z.2 : Int))
    {a b : BoundedProfile c k}
    (ha : a ∈ execProfiles (H' i) k) (hb : b ∈ execProfiles (H' j) k) :
    execNumerator (H' i) (H' j) a b =
      guardedProfileNumerator (signedHist color A) i j k
        (fun h => (a h).val) (fun h => (b h).val) := by
  rw [guardedProfileNumerator,
    ite_eq_left ⟨(mem_execProfiles.mp ha).1, (mem_execProfiles.mp hb).1⟩]
  have hcell : ∀ l : Fin p, ∀ h : Fin c, ((signedHist color A) (l, h)).toNat = H' l h := by
    intro l h
    rw [hA (l, h), Int.toNat_natCast]
  simp only [hcell, execNumerator]

/-- **Executable update = profile update.**  Under the component bounds of the
executable domain, `execUpdate` in Nat coordinates is exactly
`profileUpdateH` in Int coordinates cast back (no underflow: the profile
components are bounded by the row entries). -/
theorem execUpdate_int
    {H' : Fin p → Fin c → Nat} {i j : Fin p} (hij : i ≠ j) {k : Nat}
    {a b : BoundedProfile c k}
    (ha : a ∈ execProfiles (H' i) k) (hb : b ∈ execProfiles (H' j) k) :
    profileUpdateH (fun z => (H' z.1 z.2 : Int)) i j
        (fun h => (a h).val) (fun h => (b h).val)
      = fun z => ((execUpdate H' i j a b z.1 z.2 : Nat) : Int) := by
  funext z
  obtain ⟨l, h⟩ := z
  have hab : (a h).val ≤ H' i h := (mem_execProfiles.mp ha).2 h
  have hbb : (b h).val ≤ H' j h := (mem_execProfiles.mp hb).2 h
  show (H' l h : Int) + (if l = i then ((b h).val : Int) - (a h).val else 0)
      + (if l = j then ((a h).val : Int) - (b h).val else 0)
    = ((if l = i then H' i h - (a h).val + (b h).val
        else if l = j then H' j h - (b h).val + (a h).val else H' l h) : Nat)
  by_cases hli : l = i
  · have hji : ¬(l = j) := fun hh => hij (hli.symm.trans hh)
    rw [ite_eq_left hli, ite_eq_right hji, ite_eq_left hli, hli,
      Int.natCast_add, Int.natCast_sub hab]
    omega
  · by_cases hlj : l = j
    · rw [ite_eq_right hli, ite_eq_left hlj, ite_eq_right hli, ite_eq_left hlj, hlj,
        Int.natCast_add, Int.natCast_sub hbb]
      omega
    · rw [ite_eq_right hli, ite_eq_right hlj, ite_eq_right hli, ite_eq_right hlj]
      omega

/-- **The executable landing-set sum equals the guarded numerator sum.**  The
bounded profile pairs landing on `T'` are in bijection with the image of the
filtered pick-pair fiber: forward, a positive numerator forces both pick
families nonempty and `Classical.choose` provides representatives **in the
proof only**; backward, every microscopic pick pair lifts to a bounded profile
pair via `pickProfile_le_k` / `pickProfile_le_ownerHist`, and the update
condition transfers through `execUpdate_int`. -/
theorem execLandingSet_sum_eq_guardedNumeratorSum
    {H' T' : Fin p → Fin c → Nat} {i j : Fin p} (hij : i ≠ j) {k : Nat}
    (A : Allocation N p n) (hA : ∀ z, signedHist color A z = (H' z.1 z.2 : Int)) :
    ∑ ab ∈ execLandingSet H' i j k T', execNumerator (H' i) (H' j) ab.1 ab.2
      = ∑ ab ∈ (destTableFiber color A (fun z => (H' z.1 z.2 : Int))
          (fun z => (T' z.1 z.2 : Int)) i j k).image
          (fun z => (pickProfile color A i k z.1, pickProfile color A j k z.2)),
        guardedProfileNumerator (signedHist color A) i j k ab.1 ab.2 := by
  classical
  refine Finset.sum_bij (fun ab _ => (fun h => (ab.1 h).val, fun h => (ab.2 h).val))
    ?mem ?inj ?surj ?sumeq
  · -- forward: membership in the image
    intro ab hab
    have hfilter := Finset.mem_filter.mp hab
    have hprod := Finset.mem_product.mp hfilter.1
    have hland : execUpdate H' i j ab.1 ab.2 = T' := hfilter.2
    have hnum : 0 < guardedProfileNumerator (signedHist color A) i j k
        (fun h => (ab.1 h).val) (fun h => (ab.2 h).val) := by
      rw [← execNumerator_eq_guardedProfileNumerator hA hprod.1 hprod.2]
      exact execNumerator_pos hprod.1 hprod.2
    have hcard : (pickProfileFamily color A i k (fun h => (ab.1 h).val)).card
        * (pickProfileFamily color A j k (fun h => (ab.2 h).val)).card
        = guardedProfileNumerator (signedHist color A) i j k
          (fun h => (ab.1 h).val) (fun h => (ab.2 h).val) :=
      pickProfileFamily_card_eq_guarded A i j k _ _
    have hpos : 0 < (pickProfileFamily color A i k (fun h => (ab.1 h).val)).card
        * (pickProfileFamily color A j k (fun h => (ab.2 h).val)).card := by
      rw [hcard]; exact hnum
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hpos)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hpos)
    have hup : pickProfile color A i k u = fun h => (ab.1 h).val :=
      funext fun h => (Finset.mem_filter.mp hu).2 h
    have hvp : pickProfile color A j k v = fun h => (ab.2 h).val :=
      funext fun h => (Finset.mem_filter.mp hv).2 h
    have hzf : (u, v) ∈ destTableFiber color A (fun z => (H' z.1 z.2 : Int))
        (fun z => (T' z.1 z.2 : Int)) i j k := by
      simp only [destTableFiber, Finset.mem_filter, Finset.mem_univ, true_and, hup, hvp]
      have hui := execUpdate_int hij hprod.1 hprod.2
      rw [hui, hland]
    exact Finset.mem_image.mpr ⟨(u, v), hzf, by rw [hup, hvp]⟩
  · -- injectivity
    intro ab₁ _ ab₂ _ heq
    have h1 : (fun h => (ab₁.1 h).val) = (fun h => (ab₂.1 h).val) :=
      congrArg Prod.fst heq
    have h2 : (fun h => (ab₁.2 h).val) = (fun h => (ab₂.2 h).val) :=
      congrArg Prod.snd heq
    have e1 : ab₁.1 = ab₂.1 := funext fun h => Fin.val_inj.mp (congrFun h1 h)
    have e2 : ab₁.2 = ab₂.2 := funext fun h => Fin.val_inj.mp (congrFun h2 h)
    exact Prod.ext e1 e2
  · -- surjectivity: lift a microscopic pick pair to bounded profiles
    intro ab hab
    rw [Finset.mem_image] at hab
    obtain ⟨z, hz, hprof⟩ := hab
    simp only [destTableFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hp1 : pickProfile color A i k z.1 = ab.1 := congrArg Prod.fst hprof
    have hp2 : pickProfile color A j k z.2 = ab.2 := congrArg Prod.snd hprof
    have hsum1 : ∑ h, ab.1 h = k := by
      have := pickProfile_sum color A i k z.1
      rwa [hp1] at this
    have hsum2 : ∑ h, ab.2 h = k := by
      have := pickProfile_sum color A j k z.2
      rwa [hp2] at this
    have hle1 : ∀ h, ab.1 h ≤ H' i h := fun h => by
      have := pickProfile_le_ownerHist (color := color) A i k z.1 h
      have hcell : ownerHist color A (i, h) = H' i h := by
        rw [← signedHist_toNat_eq_ownerHist A i h, hA (i, h), Int.toNat_natCast]
      rwa [hp1, hcell] at this
    have hle2 : ∀ h, ab.2 h ≤ H' j h := fun h => by
      have := pickProfile_le_ownerHist (color := color) A j k z.2 h
      have hcell : ownerHist color A (j, h) = H' j h := by
        rw [← signedHist_toNat_eq_ownerHist A j h, hA (j, h), Int.toNat_natCast]
      rwa [hp2, hcell] at this
    have hle1k : ∀ h, ab.1 h ≤ k := fun h => by
      have := pickProfile_le_k (color := color) A i k z.1 h
      rwa [hp1] at this
    have hle2k : ∀ h, ab.2 h ≤ k := fun h => by
      have := pickProfile_le_k (color := color) A j k z.2 h
      rwa [hp2] at this
    let w1 : BoundedProfile c k := fun h => ⟨ab.1 h, Nat.lt_succ_of_le (hle1k h)⟩
    let w2 : BoundedProfile c k := fun h => ⟨ab.2 h, Nat.lt_succ_of_le (hle2k h)⟩
    have w1mem : w1 ∈ execProfiles (H' i) k := by
      rw [mem_execProfiles]; exact ⟨hsum1, hle1⟩
    have w2mem : w2 ∈ execProfiles (H' j) k := by
      rw [mem_execProfiles]; exact ⟨hsum2, hle2⟩
    have hzab : profileUpdateH (fun z => (H' z.1 z.2 : Int)) i j ab.1 ab.2
        = fun w => (T' w.1 w.2 : Int) := by
      rw [hp1, hp2] at hz
      exact hz
    have hui : profileUpdateH (fun z => (H' z.1 z.2 : Int)) i j
        (fun h => (w1 h).val) (fun h => (w2 h).val)
      = fun z => ((execUpdate H' i j w1 w2 z.1 z.2 : Nat) : Int) :=
      execUpdate_int hij w1mem w2mem
    refine ⟨(w1, w2), ?land, ?img⟩
    · -- (w1, w2) ∈ execLandingSet: memberships + landing update
      have hcast : ∀ w : Fin p × Fin c,
          (execUpdate H' i j w1 w2 w.1 w.2 : Int) = (T' w.1 w.2 : Int) :=
        fun w => (congrFun (hzab.symm.trans hui) w).symm
      have landing : execUpdate H' i j w1 w2 = T' := by
        funext l h
        exact Nat.cast_inj.mp (hcast (l, h))
      rw [execLandingSet, Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨w1mem, w2mem⟩, landing⟩
    · -- the bijection map sends (w1, w2) to ab
      show (fun h => (w1 h).val, fun h => (w2 h).val) = ab
      have e1 : (fun h => (w1 h).val) = ab.1 := funext fun h => rfl
      have e2 : (fun h => (w2 h).val) = ab.2 := funext fun h => rfl
      rw [e1, e2]
  · -- summand equality
    intro ab hab
    have hprod := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
    exact execNumerator_eq_guardedProfileNumerator hA hprod.1 hprod.2

/-- **Executable quotient mass = guarded quotient mass.**  The executable
destination-aggregated mass equals `fixedPairQuotientMass`: the numerator sums
agree by the landing-set bijection, and the denominators agree because the
table's own row sums are the pile capacities (`histogramRowSum` + the
allocation's pile condition). -/
theorem execQuotientMass_eq_fixedPairQuotientMass
    {H' T' : Fin p → Fin c → Nat} {i j : Fin p} (hij : i ≠ j) {k : Nat}
    (A : Allocation N p n) (hA : ∀ z, signedHist color A z = (H' z.1 z.2 : Int)) :
    execQuotientMass H' i j k T' =
      fixedPairQuotientMass color A (fun z => (H' z.1 z.2 : Int))
        (fun z => (T' z.1 z.2 : Int)) i j k := by
  rw [execQuotientMass,
    fixedPairQuotientMass_eq_guardedNumeratorSum color A i j k
      (fun z => (H' z.1 z.2 : Int)) (fun z => (T' z.1 z.2 : Int)),
    execLandingSet_sum_eq_guardedNumeratorSum hij A hA]
  congr 1
  congr 1
  have hrow : ∀ l : Fin p, ∑ h, H' l h = n l := by
    intro l
    have hcell : ∀ h, H' l h = ownerHist color A (l, h) := fun h => by
      rw [← signedHist_toNat_eq_ownerHist A l h, hA (l, h), Int.toNat_natCast]
    rw [Finset.sum_congr rfl (fun h _ => hcell h), histogramRowSum color A l]
    exact A.property l
  rw [hrow i, hrow j]

/-! ## Destination row mass: the executable mass is the quotient-kernel row mass -/

/-- **The executable destination row mass is the fixed-pair quotient kernel's
row mass.**  For a source table `S` realized as the signed histogram of `A`
(`hS`), the executable landing-set mass `execQuotientMass S i j k T` equals
the mass that the quotient kernel `fixedPairQuotient color i j k hij hki hkj`
places at the reachable point `xT` of the destination table `T`, starting
from the observed allocation `A`.  The reachable-range guard of
`fixedPairQuotientMass_eq_kernelMassSum` is removed because
`fixedPairKernel_mass_choose` vanishes outside the exchange range, and the
remaining fiber sum is the pushforward mass via `fixedPairQuotient_at` and
`Dist.map_mass_eq_univ_fiber`. -/
theorem execQuotientMass_eq_fixedPairQuotient_mass
    (color : Fin N → Fin c) (A : Allocation N p n) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j)
    (S T : Fin p → Fin c → Nat)
    (hS : ∀ z, signedHist color A z = (S z.1 z.2 : Int))
    (xT : @GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color))
    (hxT : xT.val = fun z => (T z.1 z.2 : Int)) :
    execQuotientMass S i j k T =
      Dist.mass (fixedPairQuotient color i j k hij hki hkj
        (histObserve N p c n color A)) xT := by
  classical
  letI : Fintype (@GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color)) :=
    Fintype.ofSurjective (histObserve N p c n color)
      (GenericQuotient.observe_surjective (signedHist color))
  -- Step 1: the executable mass is the guarded quotient mass with source pinned
  have hbridge : execQuotientMass S i j k T =
      fixedPairQuotientMass color A (signedHist color A) (fun z => (T z.1 z.2 : Int)) i j k := by
    rw [execQuotientMass_eq_fixedPairQuotientMass hij A hS, ← funext hS]
  -- Steps 2-4: kernel mass sum, row identity, pushforward fiber sum
  rw [hbridge, fixedPairQuotientMass_eq_kernelMassSum color A i j k hij hki hkj,
    fixedPairQuotient_at color i j k hij hki hkj A, Dist.map_mass_eq_univ_fiber]
  -- Step 5: guarded subtype sum -> guarded filter sum over allocations
  have hsub : ∑ B : {B : Allocation N p n // signedHist color B = (fun z => (T z.1 z.2 : Int)) ∧
      ∃ z : Pick (n i) k × Pick (n j) k, fixedPairAlloc A i j k hij z = B},
      Dist.mass (fixedPairKernel A i j k hij hki hkj) B.1
      = ∑ B ∈ (Finset.univ : Finset (Allocation N p n)).filter
          (fun B => signedHist color B = (fun z => (T z.1 z.2 : Int)) ∧
            ∃ z : Pick (n i) k × Pick (n j) k, fixedPairAlloc A i j k hij z = B),
        Dist.mass (fixedPairKernel A i j k hij hki hkj) B := by
    refine Finset.sum_bij (fun (B : {B // _}) _ => B.val) ?mem ?inj ?surj ?sumeq
    · intro B _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩
    · intro B₁ _ B₂ _ h
      exact Subtype.ext h
    · intro b hb
      exact ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩
    · intro B _
      rfl
  rw [hsub, Finset.sum_filter]
  -- Step 6: pointwise ite agreement; the range guard is mass-zero outside the range
  refine Finset.sum_congr rfl ?_
  intro B _
  have hfiber : (signedHist color B = (fun z => (T z.1 z.2 : Int))) ↔
      (histObserve N p c n color B = xT) := by
    constructor
    · intro h
      exact Subtype.ext (h.trans hxT.symm)
    · intro h
      exact (congrArg Subtype.val h).trans hxT
  by_cases hP : signedHist color B = (fun z => (T z.1 z.2 : Int))
  · by_cases hG : ∃ z : Pick (n i) k × Pick (n j) k, fixedPairAlloc A i j k hij z = B
    · rw [ite_eq_left ⟨hP, hG⟩, ite_eq_left (hfiber.mp hP)]
    · rw [ite_eq_right (fun h => hG h.2)]
      have h0 : Dist.mass (fixedPairKernel A i j k hij hki hkj) B = 0 := by
        rw [fixedPairKernel_mass_choose A i j k hij hki hkj B, ite_eq_right hG]
      rw [ite_eq_left (hfiber.mp hP), h0]
  · rw [ite_eq_right (fun h => hP h.1), ite_eq_right (mt hfiber.mpr hP)]

end FiniteDeck
end Shufflemath