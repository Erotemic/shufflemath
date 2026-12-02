module

public import Shufflemath.FiniteDeck.HistogramCounts
public import Shufflemath.FiniteDeck.BlockPartition

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# §5.4 — the feasible-table allocation construction

For a **feasible cell table** `T : Fin p → Fin c → Nat` (cell count `T i j` = the
number of cards of color `j` occupying pile `i`), the construction here builds the
genuine allocation realizing `T`.  Row sums of `T` are the pile capacities
(`∑ j, T i j = n i`); column sums are the per-color card counts
(`∑ i, T i j = (colorPartition color j).card`).

The construction proceeds in two steps:

* **Fiber equiv** — the `j`-th color fiber `{x : Fin N // color x = j}` is equivalent
  to `Fin (card {x // color x = j})` (`feasibleFiberEquiv`), so a positional block
  partition of the fiber (`blockCap` of the column `T · j`) transports back to the
  deck as a per-pile, per-color cell finset (`feasibleCell`).
* **Cell-card identity** — `feasibleCell_card`: the transported cell has exactly
  `T i j` elements.  Stacking the per-color cells over colors gives the pile as a
  genuine `IsPartition` (`feasiblePile`), its card count as the row sum
  (`feasiblePile_card`), and finally the allocation (`feasibleAlloc`) whose cells are
  exactly `T` (`feasibleAlloc_ownerCell`).

Everything stays at the actual `Fin N` deck level: no `native_decide`, no enumeration
of `N!` decks.  Standard axioms only (`propext` / `Classical.choice` / `Quot.sound`).
-/

variable {N p c : Nat} (n : Fin p → Nat) (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)

/-- Per-color fiber equiv: the cards of color `j` are equivalent to
    `Fin (card {x // color x = j})`.  Transports a positional block partition of the
    color-`j` fiber back to the deck of `Fin N`. -/
noncomputable def feasibleFiberEquiv (color : Fin N → Fin c) (j : Fin c) :
    {x : Fin N // color x = j} ≃ Fin (colorPartition color j).card := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_subtype, Fintype.card_fin]
  rfl

/-- The per-color, per-pile cell finset: the cards of color `j` occupying pile `i` of
    the feasible table `T` — the positional block `blockCap` of the fiber column `T · j`,
    transported along the fiber equiv back to the deck. -/
noncomputable def feasibleCell (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (i : Fin p) (j : Fin c) : Finset (Fin N) :=
  (blockCap (colorPartition color j).card p (T · j) i).image
    (fun u => ((feasibleFiberEquiv color j).symm u).val)

/-- Every element of a cell is of that cell's color. -/
theorem feasibleCell_color_eq (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (i : Fin p) (j : Fin c) {x : Fin N}
    (hx : x ∈ feasibleCell color T i j) : color x = j := by
  classical
  unfold feasibleCell at hx
  obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp hx
  have hp := (feasibleFiberEquiv color j).symm u |>.property
  rw [hxu] at hp
  exact hp

/-- The cell-card identity: the pile-`i` cell of color `j` holds exactly `T i j` cards. -/
theorem feasibleCell_card (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (hC : ∀ j, ∑ i, T i j = (colorPartition color j).card)
    (i : Fin p) (j : Fin c) :
    (feasibleCell color T i j).card = T i j := by
  classical
  have hinj : Function.Injective (fun u => ((feasibleFiberEquiv color j).symm u).val) :=
    Function.Injective.comp Subtype.coe_injective (feasibleFiberEquiv color j).symm.injective
  rw [feasibleCell, Finset.card_image_of_injective _ hinj]
  exact blockCap_card _ _ _ (hC j) i

/-- The pile-`i` finset of the feasible table: the union over colors of the pile-`i`
    cell of each color. -/
noncomputable def feasiblePile (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (i : Fin p) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin c)).biUnion (fun j => feasibleCell color T i j)

/-- The piles of the feasible table cover the deck and are disjoint (over colors). -/
theorem feasiblePile_isPartition (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (hC : ∀ j, ∑ i, T i j = (colorPartition color j).card) :
    IsPartition (feasiblePile color T) := by
  classical
  constructor
  · intro x
    have hxj : color x = color x := rfl
    obtain ⟨i, hi⟩ := blockCover (colorPartition color (color x)).card p (fun i => T i (color x))
      (hC (color x)) ((feasibleFiberEquiv color (color x)) ⟨x, hxj⟩)
    refine ⟨i, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨color x, Finset.mem_univ _, ?_⟩
    unfold feasibleCell
    refine Finset.mem_image.mpr ⟨(feasibleFiberEquiv color (color x)) ⟨x, hxj⟩, hi, ?_⟩
    show (((feasibleFiberEquiv color (color x)).symm ((feasibleFiberEquiv color (color x)) ⟨x, hxj⟩)).val) = x
    rw [Equiv.symm_apply_apply]
  · intro i j x h1 h2
    obtain ⟨k₁, hk₁⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨k₂, hk₂⟩ := Finset.mem_biUnion.mp h2
    have hcol₁ := feasibleCell_color_eq color T i k₁ hk₁.2
    have hcol₂ := feasibleCell_color_eq color T j k₂ hk₂.2
    have hk₁k₂ : k₁ = k₂ := hcol₁.symm.trans hcol₂
    subst hk₁k₂
    let e := feasibleFiberEquiv color k₁
    -- The slot of `x` (as an element of the color-`k₁` fiber) lies in the pile-`i`
    -- and pile-`j` blocks.
    have hex₁ : e ⟨x, hcol₁⟩ ∈ blockCap (colorPartition color k₁).card p (fun i => T i k₁) i := by
      have himg := hk₁.2
      unfold feasibleCell at himg
      obtain ⟨u₁, hu₁, hxu₁⟩ := Finset.mem_image.mp himg
      have hsub : e.symm u₁ = ⟨x, hcol₁⟩ := Subtype.ext hxu₁
      have hae := congrArg e hsub
      rw [Equiv.apply_symm_apply] at hae
      rw [hae] at hu₁
      exact hu₁
    have hex₂ : e ⟨x, hcol₂⟩ ∈ blockCap (colorPartition color k₁).card p (fun i => T i k₁) j := by
      have himg := hk₂.2
      unfold feasibleCell at himg
      obtain ⟨u₂, hu₂, hxu₂⟩ := Finset.mem_image.mp himg
      have hsub : e.symm u₂ = ⟨x, hcol₂⟩ := Subtype.ext hxu₂
      have hae := congrArg e hsub
      rw [Equiv.apply_symm_apply] at hae
      rw [hae] at hu₂
      exact hu₂
    -- hex₂ uses the same fiber — note hcol₂ : color x = k₁ after subst
    exact blockUnique _ _ _ (hC k₁) i j (e ⟨x, hcol₁⟩) hex₁ hex₂

/-- The piles are pairwise disjoint by color (cells of different colors share no card). -/
theorem feasiblePile_pairwiseDisjoint (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (i : Fin p) :
    ((Finset.univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint (fun j => feasibleCell color T i j) := by
  classical
  intros a _ b _ hne
  change Disjoint (feasibleCell color T i a) (feasibleCell color T i b)
  rw [Finset.disjoint_iff_ne]
  intro x hx y hy hxy
  subst y
  have hcolA := feasibleCell_color_eq color T i a hx
  have hcolB := feasibleCell_color_eq color T i b hy
  exact hne (hcolA.symm.trans hcolB)

/-- The number of cards in pile `i` is the row sum `∑ j, T i j`. -/
theorem feasiblePile_card (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (hC : ∀ j, ∑ i, T i j = (colorPartition color j).card)
    (i : Fin p) :
    (feasiblePile color T i).card = ∑ j, T i j := by
  classical
  have hdisj := feasiblePile_pairwiseDisjoint color T i
  rw [feasiblePile, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun j _ => feasibleCell_card color T hC i j

/-- The allocation realizing the feasible table `T`: pile capacities `n i` (the
    row sums of `T`), with cell counts `T i j` (the per-color piles of pile `i`). -/
noncomputable def feasibleAlloc (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (hC : ∀ j, ∑ i, T i j = (colorPartition color j).card)
    (hT : ∀ i, ∑ j, T i j = n i) : Allocation N p n := by
  classical
  have hP : IsPartition (feasiblePile color T) := feasiblePile_isPartition color T hC
  refine ⟨fun x => pileOwner (feasiblePile color T) hP x, fun i => ?_⟩
  rw [pileOwner_preimage (feasiblePile color T) hP i]
  exact (feasiblePile_card color T hC i).trans (hT i)

/-- The allocation-level cell-card identity: for the pile-`i` cell of color `j`,
    the exact finset of cards owned by pile `i` with color `j` is `feasibleCell`,
    so its card count is exactly `T i j`. -/
theorem feasibleAlloc_ownerCell (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (hC : ∀ j, ∑ i, T i j = (colorPartition color j).card)
    (hT : ∀ i, ∑ j, T i j = n i)
    (i : Fin p) (j : Fin c) :
    (Finset.univ.filter (fun x => (feasibleAlloc n color T hC hT).val x = i ∧ color x = j)) =
      feasibleCell color T i j := by
  classical
  have hP := feasiblePile_isPartition color T hC
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hOwner, hColor⟩
    have hxi := (pileOwner_iff (feasiblePile color T) hP x i).mp hOwner
    obtain ⟨k, hk⟩ := Finset.mem_biUnion.mp hxi
    have hxk := feasibleCell_color_eq color T i k hk.2
    have hkj : k = j := hxk.symm.trans hColor
    subst hkj
    exact hk.2
  · intro hxj
    have hcol := feasibleCell_color_eq color T i j hxj
    exact ⟨(pileOwner_iff (feasiblePile color T) hP x i).mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩), hcol⟩

/-! ## §C1c — reachability of every feasible table

The construction above realizes every feasible table `T` by a genuine allocation
(`feasibleAlloc`); these theorems package that reachability and the stationary-mass
link the C1c guide requires:

* `feasibleAlloc_ownerHist` — the realized allocation's cell histogram is exactly `T`.
* `feasibleAlloc_cellSet_card` — the cell finsets of the realized allocation have
  the prescribed cardinalities.
* `feasibleTable_reachable` — every feasible table is realized by some allocation.
* `feasibleAlloc_signedHist` — the signed-histogram representative is the table `T`
  in signed coordinates.
* `feasibleTable_reachableHist` — the reachable-quotient inhabitant, the natural
  representative for the stationary-mass / histogram-kernel API.
* `feasibleTable_stationary_mass` — the composed factorial formula: the stationary
  histogram margin of the realized allocation is
  `(∏ n_i! · ∏ r_j!) / (N! · ∏ H(i,j)!)` with `H(i,j) = T i j` — the exact §C1c
  "reachable witness" conclusion, now valid for **every** feasible table, not only
  for tables already witnessed by an allocation. -/

/-- The realized allocation's owner-histogram at cell `(i, j)` is exactly `T i j`. -/
theorem feasibleAlloc_ownerHist (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (hC : ∀ j, ∑ i, T i j = (colorPartition color j).card)
    (hT : ∀ i, ∑ j, T i j = n i)
    (i : Fin p) (j : Fin c) :
    ownerHist color (feasibleAlloc n color T hC hT) (i, j) = T i j := by
  classical
  have h := feasibleAlloc_ownerCell n color T hC hT i j
  show (Finset.univ.filter (fun x => ownerCell color (feasibleAlloc n color T hC hT) x = (i, j))).card = T i j
  rw [show (Finset.univ.filter (fun x => ownerCell color (feasibleAlloc n color T hC hT) x = (i, j))) =
          (Finset.univ.filter (fun x => (feasibleAlloc n color T hC hT).val x = i ∧ color x = j)) from ?_]
  · rw [h]
    exact feasibleCell_card color T hC i j
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ownerCell, Prod.ext_iff]

/-- The cell finset of the realized allocation at `z = (i, j)` has exactly `T i j`
    elements. -/
theorem feasibleAlloc_cellSet_card (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (hC : ∀ j, ∑ i, T i j = (colorPartition color j).card)
    (hT : ∀ i, ∑ j, T i j = n i)
    (z : Fin p × Fin c) :
    (cellSet color (feasibleAlloc n color T hC hT) z).card = T z.1 z.2 := by
  classical
  have h := feasibleAlloc_ownerCell n color T hC hT z.1 z.2
  show (Finset.univ.filter (fun x => ownerCell color (feasibleAlloc n color T hC hT) x = z)).card = T z.1 z.2
  rw [show (Finset.univ.filter (fun x => ownerCell color (feasibleAlloc n color T hC hT) x = z)) =
          (Finset.univ.filter (fun x => (feasibleAlloc n color T hC hT).val x = z.1 ∧ color x = z.2)) from ?_]
  · rw [h]
    exact feasibleCell_card color T hC z.1 z.2
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ownerCell, Prod.ext_iff]

/-- **Reachability of every feasible table** (C1c): for any feasible table `T`
    (column sums = color counts, row sums = pile capacities), the allocation
    `feasibleAlloc n color T hC hT` realizes it. -/
theorem feasibleTable_reachable (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (hC : ∀ j, ∑ i, T i j = (colorPartition color j).card)
    (hT : ∀ i, ∑ j, T i j = n i) :
    ∃ A : Allocation N p n, ∀ i j, ownerHist color A (i, j) = T i j :=
  ⟨feasibleAlloc n color T hC hT, fun i j => feasibleAlloc_ownerHist n color T hC hT i j⟩

/-- The signed-histogram representative of the realized allocation is the feasible
    table `T` in signed coordinates. -/
theorem feasibleAlloc_signedHist (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (hC : ∀ j, ∑ i, T i j = (colorPartition color j).card)
    (hT : ∀ i, ∑ j, T i j = n i) :
    signedHist color (feasibleAlloc n color T hC hT) =
      fun z => (T z.1 z.2 : Int) := by
  classical
  funext z
  rw [signedHist, feasibleAlloc_ownerHist n color T hC hT z.1 z.2]
  rfl

/-- The reachable-quotient inhabitant for the feasible table — the natural §C1c
    reachability witness for the reachable-quotient carrier. -/
def feasibleTable_reachableHist (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (hC : ∀ j, ∑ i, T i j = (colorPartition color j).card)
    (hT : ∀ i, ∑ j, T i j = n i) :
    @GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color) :=
  ⟨fun z => (T z.1 z.2 : Int), ⟨feasibleAlloc n color T hC hT, feasibleAlloc_signedHist n color T hC hT⟩⟩

/-- **The stationary mass for any feasible table**: the fiber-card/total-card
    stationary margin of the realized allocation is the exact factorial formula
    `(∏ n_i! · ∏ r_j!) / (N! · ∏ H(i,j)!)` with `H(i,j) = T i j` — the §C1c
    "reachable witness" conclusion, now valid for every feasible table. -/
theorem feasibleTable_stationary_mass (color : Fin N → Fin c) (T : Fin p → Fin c → Nat)
    (hC : ∀ j, ∑ i, T i j = (colorPartition color j).card)
    (hT : ∀ i, ∑ j, T i j = n i) (hsum : (∑ i, n i) = N) :
    (Fintype.card {B : Allocation N p n // signedHist color B = signedHist color (feasibleAlloc n color T hC hT)} : Rat) /
      (Fintype.card (Allocation N p n) : Rat) =
    (∏ i, Nat.factorial (n i) : Rat) *
      (∏ j, Nat.factorial ((colorPartition color j).card) : Rat) /
      ((Nat.factorial N : Rat) * ∏ z : Fin p × Fin c, Nat.factorial (T z.1 z.2) : Rat) := by
  classical
  have h := histogram_stationary_mass (color := color) (H := signedHist color (feasibleAlloc n color T hC hT))
    n hsum (feasibleAlloc n color T hC hT) rfl
  have hcard : (∏ z : Fin p × Fin c, Nat.factorial ((cellSet color (feasibleAlloc n color T hC hT) z).card)) =
      (∏ z : Fin p × Fin c, Nat.factorial (T z.1 z.2)) :=
    Finset.prod_congr rfl fun z _ => by rw [feasibleAlloc_cellSet_card n color T hC hT z]
  rw [hcard] at h
  exact h

end FiniteDeck
end Shufflemath
