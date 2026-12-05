module

public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.FixedPairExchange
public import Shufflemath.FiniteDeck.HistogramFiber
public import Shufflemath.FiniteDeck.HistogramKernel
public import Shufflemath.FiniteDeck.MultiExchange
public import Shufflemath.FiniteDeck.MultiPileFiber
public import Shufflemath.FiniteDeck.Partition
public import Shufflemath.ReversibleQuotient
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath.FiniteDeck

open Classical

/-!
# B2 — histogram factorial probabilities (general `p`, `c`)

The general histogram fiber count.  For a reachable histogram `H` (with
representative `A0`), the fiber `F_H := {B : Allocation N p n // signedHist color B = H}`
has constant-sized fibers under the **relabeling map** `g ↦ relabel g A0` from the
color-preserving decks, whose number is `∏ j, r_j!` (color-preserving decks).

The fiber over `B` is exactly the decks taking every cell `cellSet color A0 z`
onto `cellSet color B z`, whose count is `∏ z, H_z!` (via `multiPile_card` on the
cell partition reindexed through `Fintype.equivFin`).  Summing the fiber identity
over `F_H` gives

```
card F_H · ∏ z, H_z! = ∏ j, r_j!
```

and, with `card Allocation · ∏ i, n_i! = N!` from B1, the stationary margin
formula `π(H) = (∏ i, n_i!) · (∏ j, r_j!) / (N! · ∏ z, H_z!)`.

The cell machinery reuses `cellSet`, `cellEquiv`, `sigmaEquiv` and the
elementary image criterion (`cell_image_iff`).
-/

variable {N p c : Nat} {n : Fin p → Nat} {color : Fin N → Fin c}

/-! ## Category (color) partition -/

/-- The cards in category `j`. -/
noncomputable def colorPartition (color : Fin N → Fin c) (j : Fin c) : Finset (Fin N) :=
  Finset.univ.filter (fun x => color x = j)

/-- The category partition under a coloring is a genuine partition. -/
theorem colorPartition_isPartition (color : Fin N → Fin c) :
    IsPartition (colorPartition color) := by
  classical
  constructor
  · intro x
    exact ⟨color x, by simp [colorPartition]⟩
  · intro i j x h1 h2
    have h1' : color x = i := by
      simp only [colorPartition, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact h1
    have h2' : color x = j := by
      simp only [colorPartition, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      exact h2
    exact h1'.symm.trans h2'

/-- The number of cards in category `j`. -/
noncomputable def categoryCount (color : Fin N → Fin c) (j : Fin c) : Nat :=
  (colorPartition color j).card

/-! ## Histogram marginal sums

The two marginal identities for the cell histogram `ownerHist`: the "column"
sum (fixed color) equals the number of cards of that color, and the "row" sum
(fixed pile) equals the number of cards in that pile (the pile's capacity). -/

/-- The histogram column sum: for fixed color `j`, the sum of the per-pile cell
    counts `ownerHist color A (i, j)` over all piles `i` equals the number of
    cards of color `j`. -/
theorem histogramColumnSum (color : Fin N → Fin c) (A : Allocation N p n) (j : Fin c) :
    ∑ i, ownerHist color A (i, j) = (colorPartition color j).card := by
  classical
  have heach : ∀ i, ownerHist color A (i, j) =
      (Finset.univ.filter (fun x : Fin N => color x = j ∧ A.val x = i)).card := by
    intro i
    unfold ownerHist
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      exact ⟨Prod.ext_iff.mp hx |>.2, Prod.ext_iff.mp hx |>.1⟩
    · intro hx
      show (A.val x, color x) = (i, j)
      exact Prod.ext hx.2 hx.1
  rw [Finset.sum_congr rfl (fun i _ => heach i)]
  show ∑ i, (Finset.univ.filter (fun x : Fin N => color x = j ∧ A.val x = i)).card =
             (Finset.univ.filter (fun x : Fin N => color x = j)).card
  have hfilter : ∀ i, (Finset.univ.filter (fun x : Fin N => color x = j ∧ A.val x = i)) =
      (Finset.univ.filter (fun x : Fin N => color x = j)).filter (fun x : Fin N => A.val x = i) := by
    intro i
    rw [← Finset.filter_filter]
  simp_rw [hfilter]
  have key := Finset.sum_card_fiberwise_eq_card_filter
    (s := Finset.univ.filter (fun x : Fin N => color x = j))
    (t := Finset.univ)
    (g := fun x : Fin N => (A.val x))
  rw [key]
  simp

/-- The histogram row sum: for fixed pile `i`, the sum of the per-color cell
    counts `ownerHist color A (i, j)` over all colors `j` equals the number of
    cards in pile `i`. -/
theorem histogramRowSum (color : Fin N → Fin c) (A : Allocation N p n) (i : Fin p) :
    ∑ j, ownerHist color A (i, j) = (Finset.univ.filter (fun x : Fin N => A.val x = i)).card := by
  classical
  have heach : ∀ j, ownerHist color A (i, j) =
      (Finset.univ.filter (fun x : Fin N => A.val x = i ∧ color x = j)).card := by
    intro j
    have hfe : (Finset.univ.filter (fun x : Fin N => ownerCell color A x = (i, j))) =
        Finset.univ.filter (fun x : Fin N => A.val x = i ∧ color x = j) := by
      classical
      apply Finset.filter_congr
      intro x _
      simp only [ownerCell]
      exact Prod.ext_iff
    unfold ownerHist
    exact congrArg Finset.card hfe
  rw [Finset.sum_congr rfl (fun j _ => heach j)]
  have hfilter : ∀ j, (Finset.univ.filter (fun x : Fin N => A.val x = i ∧ color x = j)) =
      (Finset.univ.filter (fun x : Fin N => A.val x = i)).filter (fun x : Fin N => color x = j) := by
    intro j
    rw [← Finset.filter_filter]
  simp_rw [hfilter]
  have key := Finset.sum_card_fiberwise_eq_card_filter
    (s := Finset.univ.filter (fun x : Fin N => A.val x = i))
    (t := Finset.univ)
    (g := fun x : Fin N => (color x))
  rw [key]
  simp

/-- The histogram row sum, in capacity form: pile `i` holds exactly `n i` cards. -/
theorem histogramRowSumCapacity (color : Fin N → Fin c) (A : Allocation N p n) (i : Fin p) :
    ∑ j, ownerHist color A (i, j) = n i := by
  rw [histogramRowSum]
  exact A.property i

/-- The histogram column sum, in category form: the cells of color `j` sum to the
    category count `categoryCount color j`. -/
theorem histogramColumnSumCategory (color : Fin N → Fin c) (A : Allocation N p n) (j : Fin c) :
    ∑ i, ownerHist color A (i, j) = categoryCount color j := by
  unfold categoryCount
  exact histogramColumnSum color A j

/-! ## The relabeling machinery -/

/-- `ownerCell` of the `relabel` of `A` by `g` is `ownerCell` of `A` composed
    with `g.symm` — valid when `g` preserves colors. -/
theorem ownerCell_relabel (g : Deck N) (A : Allocation N p n)
    (hg : ∀ x, color (g x) = color x) (x : Fin N) :
    ownerCell color (relabel g A) x = ownerCell color A (g.symm x) := by
  have h : color (g (g.symm x)) = color (g.symm x) := hg (g.symm x)
  rw [Equiv.apply_symm_apply] at h
  show (⟨(relabel g A).val x, color x⟩ : Fin p × Fin c) =
    ⟨A.val (g.symm x), color (g.symm x)⟩
  rw [show (relabel g A).val x = A.val (g.symm x) from rfl]
  rw [h]

/-- The elementary image criterion: simultaneous images of ALL fibers equal
    iff the decks pointwise map one cell family onto the other. -/
theorem cell_image_iff {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    (f g : X → I) (e : Equiv.Perm X) :
    (∀ i, (Finset.univ.filter (fun x => f x = i)).image (fun x => e x) =
      Finset.univ.filter (fun x => g x = i)) ↔ ∀ x, g (e x) = f x := by
  constructor
  · intro h x
    have hm : e x ∈ (Finset.univ.filter (fun z => f z = f x)).image (fun z => e z) := by
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [h (f x)] at hm
    exact (Finset.mem_filter.mp hm).2
  · intro h i
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hxy]
      exact (h x).trans (Finset.mem_filter.mp hx).2
    · intro hy
      refine Finset.mem_image.mpr ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      have hp := h (e.symm y)
      rw [e.apply_symm_apply] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.symm.trans (Finset.mem_filter.mp hy).2⟩

/-- The cell of the relabel is the image of the cell. -/
theorem cellSet_relabel (g : Deck N) (A : Allocation N p n)
    (hg : ∀ x, color (g x) = color x) (z : Fin p × Fin c) :
    (cellSet color A z).image g = cellSet color (relabel g A) z := by
  classical
  exact (cell_image_iff (ownerCell color A) (ownerCell color (relabel g A)) g).mpr (fun x => by
    have h := ownerCell_relabel g A hg (g x)
    rw [Equiv.symm_apply_apply] at h
    exact h) z

/-- A color-preserving deck keeps the signed histogram. -/
theorem ownerHist_relabel (g : Deck N) (A : Allocation N p n)
    (hg : ∀ x, color (g x) = color x) (z : Fin p × Fin c) :
    ownerHist color (relabel g A) z = ownerHist color A z := by
  classical
  have h1 : ∀ x : Fin N, ownerCell color (relabel g A) x = ownerCell color A (g.symm x) :=
    fun x => ownerCell_relabel g A hg x
  have h2 : Finset.univ.filter (fun x => ownerCell color (relabel g A) x = z) =
      (Finset.univ.filter (fun x => ownerCell color A x = z)).image g := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      rw [h1 x] at hx
      exact ⟨g.symm x, hx, Equiv.apply_symm_apply g x⟩
    · rintro ⟨y, hy, hyx⟩
      have h3 : g.symm x = y := by rw [← hyx]; exact Equiv.symm_apply_apply g y
      rw [h1 x, h3]
      exact hy
  unfold ownerHist
  rw [h2, Finset.card_image_of_injective _ g.injective]

/-- A color-preserving deck keeps the signed histogram. -/
theorem signedHist_relabel (g : Deck N) (A : Allocation N p n)
    (hg : ∀ x, color (g x) = color x) (z : Fin p × Fin c) :
    signedHist color (relabel g A) z = signedHist color A z := by
  classical
  unfold signedHist
  rw [ownerHist_relabel g A hg z]

/-- The relabel-preserving pointwise form: `relabel g A = B` gives pointwise
    cell equality (given color preservation). -/
theorem relabel_imp_cell_map (g : Deck N) (A B : Allocation N p n)
    (h : relabel g A = B) (hc : ∀ x, color (g x) = color x) (x : Fin N) :
    ownerCell color B (g x) = ownerCell color A x := by
  have ho := congrArg (fun a : Allocation N p n => a.val (g x)) h
  change A.val (g.symm (g x)) = B.val (g x) at ho
  rw [Equiv.symm_apply_apply] at ho
  exact Prod.ext ho.symm (hc x)

/-- A pointwise cell-preserving deck relabels `A` onto `B` and preserves colors. -/
theorem relabel_of_pointwise (g : Deck N) (A B : Allocation N p n)
    (h : ∀ x, ownerCell color B (g x) = ownerCell color A x) :
    relabel g A = B ∧ ∀ x, color (g x) = color x := by
  constructor
  · apply Subtype.ext
    funext y
    have hy := congrArg Prod.fst (h (g.symm y))
    change B.val (g (g.symm y)) = A.val (g.symm y) at hy
    rw [Equiv.apply_symm_apply] at hy
    exact hy.symm
  · intro x
    exact congrArg Prod.snd (h x)

/-- Color-preserving decks: the decks preserving each category partition. -/
abbrev colorPreservingDecks (color : Fin N → Fin c) : Type :=
  MultiFiber N c (colorPartition color) (colorPartition color)

/-- The cell-image decks. -/
abbrev cellImageDecks (color : Fin N → Fin c) (A B : Allocation N p n) : Type :=
  {g : Deck N // ∀ z : Fin p × Fin c, (cellSet color A z).image g = cellSet color B z}

/-- `relabel` of a color-preserving deck is a genuine allocation — used to
    package `relabel Map`. -/
theorem relabel_isAlloc (g : Deck N) (A : Allocation N p n) :
    ∃ A' : Allocation N p n, relabel g A = A' :=
  ⟨relabel g A, rfl⟩

/-! ## The fiber correspondence -/

/-- Color-preserving from partition-image equality. -/
theorem color_preserving_of_partition_image (color : Fin N → Fin c) (g : Deck N)
    (h : ∀ j, (colorPartition color j).image g = colorPartition color j)
    (x : Fin N) : color (g x) = color x := by
  classical
  have hx : x ∈ colorPartition color (color x) := by
    simp [colorPartition]
  have himg := congrArg (fun s : Finset (Fin N) => s.image g) (h (color x))
  rw [h (color x)] at himg
  have hmem : g x ∈ colorPartition color (color x) := by
    exact himg ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩
  simp [colorPartition] at hmem
  exact hmem

/-- Cell-image equality from the relabel-preserving fiber conditions. -/
theorem cell_image_of_relabel (color : Fin N → Fin c) (A B : Allocation N p n)
    (g : Deck N)
    (h : (∀ j, (colorPartition color j).image g = colorPartition color j) ∧ relabel g A = B) :
    ∀ z, (cellSet color A z).image g = cellSet color B z := by
  classical
  intro z
  have hc : ∀ x, color (g x) = color x :=
    fun x => color_preserving_of_partition_image color g h.1 x
  have hcell : ∀ x, ownerCell color B (g x) = ownerCell color A x :=
    fun x => relabel_imp_cell_map g A B h.2 hc x
  exact (cell_image_iff (ownerCell color A) (ownerCell color B) g).mpr hcell z

/-- The relabel equality from cell-image equality. -/
theorem relabel_of_cell_image (color : Fin N → Fin c) (A B : Allocation N p n)
    (g : Deck N)
    (h : ∀ z, (cellSet color A z).image g = cellSet color B z) :
    relabel g A = B ∧ ∀ x, color (g x) = color x := by
  classical
  have hcell : ∀ x, ownerCell color B (g x) = ownerCell color A x :=
    (cell_image_iff (ownerCell color A) (ownerCell color B) g).mp h
  exact relabel_of_pointwise g A B hcell

/-- Color preservation from partition images is the color-preservation pointwise form. -/
theorem partition_image_of_color_preserving (color : Fin N → Fin c) (g : Deck N)
    (hc : ∀ x, color (g x) = color x) (j : Fin c) :
    (colorPartition color j).image g = colorPartition color j := by
  classical
  ext y
  simp only [colorPartition, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hy⟩
    rw [← hy]
    rw [hc x]
    exact hx
  · intro hy
    have h' := hc (g.symm y)
    rw [Equiv.apply_symm_apply] at h'
    refine ⟨g.symm y, h'.symm.trans hy, Equiv.apply_symm_apply g y⟩

/-- The partition image equality from cell-image equality, via the pointwise form. -/
theorem color_preserving_of_cell_image (color : Fin N → Fin c) (A B : Allocation N p n)
    (g : Deck N) (h : ∀ z, (cellSet color A z).image g = cellSet color B z) (x : Fin N) :
    color (g x) = color x := by
  classical
  have hcell : ∀ x, ownerCell color B (g x) = ownerCell color A x :=
    (cell_image_iff (ownerCell color A) (ownerCell color B) g).mp h
  exact congrArg Prod.snd (hcell x)

/-- The fiber of the relabeling map over `B` is in bijection with the
    cell-image decks. -/
noncomputable def relabelFiberEquiv
    (color : Fin N → Fin c) (A B : Allocation N p n) :
    {g : Deck N // (∀ j, (colorPartition color j).image g = colorPartition color j) ∧
      relabel g A = B}
      ≃ cellImageDecks color A B := by
  classical
  exact {
    toFun := fun ⟨g, h⟩ => ⟨g, cell_image_of_relabel color A B g h⟩
    invFun := fun ⟨g, h⟩ => ⟨g, by
      have hh := relabel_of_cell_image color A B g h
      exact ⟨partition_image_of_color_preserving color g hh.2, hh.1⟩⟩
    left_inv := fun ⟨g, h⟩ => rfl
    right_inv := fun ⟨g, h⟩ => rfl }


/-! ## The relabeling map and its fiber card -/

/-- The relabeling map, packaging the color-preservation color histogram invariance. -/
noncomputable def relabelMap (color : Fin N → Fin c) (A0 : Allocation N p n)
    (H : (Fin p × Fin c) → Int) (hA0 : signedHist color A0 = H)
    (g : colorPreservingDecks color) : {B : Allocation N p n // signedHist color B = H} := by
  have hc : ∀ x, color (g.1 x) = color x :=
    fun x => color_preserving_of_partition_image color g.1 g.2 x
  refine ⟨relabel g.1 A0, ?_⟩
  funext z
  rw [signedHist_relabel g.1 A0 hc z]
  exact congrFun hA0 z

/-- The subtype of color-preserving decks relabeling `A0` onto `B` — the fiber of
    `relabelMap`, as a deck-subtype. -/
abbrev fiberDecks
    (color : Fin N → Fin c) (A0 : Allocation N p n)
    (H : (Fin p × Fin c) → Int) (hA0 : signedHist color A0 = H)
    (B : {B : Allocation N p n // signedHist color B = H}) : Type :=
  {g : Deck N // (∀ j, (colorPartition color j).image g = colorPartition color j) ∧
    relabel g A0 = B.val}

/-- Every color-preserving deck is a deck; the fiber of `relabelMap` is the
    deck-fiber repackaged (identity-on-decks). -/
noncomputable def fiberToDecksEquiv
    (color : Fin N → Fin c) (A0 : Allocation N p n)
    (H : (Fin p × Fin c) → Int) (hA0 : signedHist color A0 = H)
    (B : {B : Allocation N p n // signedHist color B = H}) :
    {g : colorPreservingDecks color // relabelMap color A0 H hA0 g = B} ≃
      fiberDecks color A0 H hA0 B := by
  classical
  exact {
    toFun := fun ⟨⟨d, hd⟩, h⟩ =>
      ⟨d, ⟨hd, congrArg (fun x : {B : Allocation N p n // signedHist color B = H} => x.val) h⟩⟩
    invFun := fun ⟨d, ⟨hd, h⟩⟩ =>
      ⟨⟨d, hd⟩, by
        apply Subtype.ext
        show relabel d A0 = B.val
        exact h⟩
    left_inv := fun ⟨⟨d, hd⟩, h⟩ => rfl
    right_inv := fun ⟨d, ⟨hd, h⟩⟩ => rfl }

/-- The fiber of `relabelMap` is the cell-image decks. -/
noncomputable def fiberEquivToCellImage
    (color : Fin N → Fin c) (A0 : Allocation N p n)
    (H : (Fin p × Fin c) → Int) (hA0 : signedHist color A0 = H)
    (B : {B : Allocation N p n // signedHist color B = H}) :
    {g : colorPreservingDecks color // relabelMap color A0 H hA0 g = B} ≃
      cellImageDecks color A0 B.val :=
  (fiberToDecksEquiv color A0 H hA0 B).trans (relabelFiberEquiv color A0 B.val)

/-- `@[simp]`-helper: the `relabelMap`'s underlying allocation. -/
theorem relabelMap_val (color : Fin N → Fin c) (A0 : Allocation N p n)
    (H : (Fin p × Fin c) → Int) (hA0 : signedHist color A0 = H)
    (g : colorPreservingDecks color) :
    (relabelMap color A0 H hA0 g).val = relabel g.1 A0 := rfl

/-- The reindexed cell partition is a genuine partition. -/
theorem cellReindex_partition (e : (Fin p × Fin c) ≃ Fin (Fintype.card (Fin p × Fin c)))
    (color : Fin N → Fin c) (A : Allocation N p n) :
    IsPartition (fun l : Fin (Fintype.card (Fin p × Fin c)) => cellSet color A (e.symm l)) := by
  classical
  constructor
  · intro x
    refine ⟨e (ownerCell color A x), ?_⟩
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Equiv.symm_apply_apply e (ownerCell color A x)]
    rfl
  · intro i j x h1 h2
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have h5 : e.symm i = e.symm j := h1.symm.trans h2
    exact e.symm.injective h5

noncomputable instance fintypeFiber (color : Fin N → Fin c) (A0 : Allocation N p n)
    (H : (Fin p × Fin c) → Int) (hA0 : signedHist color A0 = H)
    (B : {B : Allocation N p n // signedHist color B = H}) :
    Fintype {g : colorPreservingDecks color // relabelMap color A0 H hA0 g = B} :=
  Fintype.subtype (Finset.univ.filter (fun g => relabelMap color A0 H hA0 g = B)) (fun _ => by simp [Finset.mem_univ])

/-- The fiber card: `card {g ∈ colorPreserving : relabelMap g = B}` equals
    `∏ z, Nat.factorial ((cellSet color A0 z).card)`. -/
theorem fiber_card_relabelMap
    (color : Fin N → Fin c) (A0 : Allocation N p n)
    (H : (Fin p × Fin c) → Int) (hA0 : signedHist color A0 = H)
    (B : {B : Allocation N p n // signedHist color B = H}) :
    Fintype.card {g : colorPreservingDecks color // relabelMap color A0 H hA0 g = B} =
      ∏ z : Fin p × Fin c, Nat.factorial ((cellSet color A0 z).card) := by
  classical
  have hP' : IsPartition (fun l : Fin (Fintype.card (Fin p × Fin c)) => cellSet color A0 ((Fintype.equivFin (Fin p × Fin c)).symm l)) := by
    exact cellReindex_partition (Fintype.equivFin (Fin p × Fin c)) color A0
  have hC' : IsPartition (fun l : Fin (Fintype.card (Fin p × Fin c)) => cellSet color B.val ((Fintype.equivFin (Fin p × Fin c)).symm l)) := by
    exact cellReindex_partition (Fintype.equivFin (Fin p × Fin c)) color B.val
  have hCardEq : ∀ l, (cellSet color A0 ((Fintype.equivFin (Fin p × Fin c)).symm l)).card = (cellSet color B.val ((Fintype.equivFin (Fin p × Fin c)).symm l)).card := by
    intro l
    have h2 := congrFun (hA0.trans B.property.symm) ((Fintype.equivFin (Fin p × Fin c)).symm l)
    simp only [signedHist] at h2
    exact Int.ofNat.inj h2
  have equivN : cellImageDecks color A0 B.val ≃
      MultiFiber N (Fintype.card (Fin p × Fin c))
        (fun l => cellSet color A0 ((Fintype.equivFin (Fin p × Fin c)).symm l))
        (fun l => cellSet color B.val ((Fintype.equivFin (Fin p × Fin c)).symm l)) := by
    refine {
      toFun := fun ⟨g, hg⟩ => ⟨g, fun l => hg ((Fintype.equivFin (Fin p × Fin c)).symm l)⟩
      invFun := fun ⟨g, hg⟩ => ⟨g, fun z => by
        have h := hg ((Fintype.equivFin (Fin p × Fin c)) z)
        dsimp only at h
        rw [Equiv.symm_apply_apply (Fintype.equivFin (Fin p × Fin c)) z] at h
        exact h⟩
      left_inv := fun ⟨g, hg⟩ => rfl
      right_inv := fun ⟨g, hg⟩ => rfl }
  rw [Fintype.card_congr (fiberEquivToCellImage color A0 H hA0 B)]
  rw [Fintype.card_congr equivN]
  rw [multiPile_card N (Fintype.card (Fin p × Fin c)) _ _ hP' hC' hCardEq]
  -- per-factor card equality
  have hprod : (∏ l : Fin (Fintype.card (Fin p × Fin c)), Nat.factorial ((cellSet color B.val ((Fintype.equivFin (Fin p × Fin c)).symm l)).card)) =
      ∏ l : Fin (Fintype.card (Fin p × Fin c)), Nat.factorial ((cellSet color A0 ((Fintype.equivFin (Fin p × Fin c)).symm l)).card) := by
    apply Finset.prod_congr rfl
    intro l _
    rw [hCardEq l]
  rw [hprod]
  -- reindex to the z-family
  have hfinal : (∏ l : Fin (Fintype.card (Fin p × Fin c)), Nat.factorial ((cellSet color A0 ((Fintype.equivFin (Fin p × Fin c)).symm l)).card)) =
      ∏ z : Fin p × Fin c, Nat.factorial ((cellSet color A0 z).card) := by
    exact Equiv.prod_comp ((Fintype.equivFin (Fin p × Fin c)).symm)
      (fun z => Nat.factorial ((cellSet color A0 z).card))
  exact hfinal

/-- The fiber Fintype instance. -/
noncomputable instance fintypeHistFiber (color : Fin N → Fin c) (H : (Fin p × Fin c) → Int) :
    Fintype {B : Allocation N p n // signedHist color B = H} :=
  Fintype.subtype (Finset.univ.filter (fun B => signedHist color B = H)) (fun _ => by simp [Finset.mem_univ])

/-- Fiber-card sum: the carrier is the sum of its constant-fiber cardinalities. -/
theorem card_as_fiber_sum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y) : Fintype.card X = ∑ y : Y, Fintype.card {x : X // f x = y} := by
  classical
  let e : X ≃ Σ y : Y, {x : X // f x = y} :=
    { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
      invFun := fun z => z.2.val
      left_inv := fun x => rfl
      right_inv := fun ⟨y, x, hx⟩ => by
        subst y
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]

/-- The multiPile card of the color-preserving decks. -/
theorem card_colorPreservingDecks (color : Fin N → Fin c) :
    Fintype.card (colorPreservingDecks color) =
      ∏ j : Fin c, Nat.factorial ((colorPartition color j).card) := by
  classical
  show Fintype.card (MultiFiber N c (colorPartition color) (colorPartition color)) =
    ∏ j : Fin c, Nat.factorial ((colorPartition color j).card)
  rw [multiPile_card N c (colorPartition color) (colorPartition color)
    (colorPartition_isPartition color) (colorPartition_isPartition color)
    (fun j => rfl)]

/-- The histogram identity: the fiber card summed over the reachable histogram. -/
theorem histogram_fiber_card
    (color : Fin N → Fin c) (n : Fin p → Nat)
    (A0 : Allocation N p n) (hA0 : signedHist color A0 = H) :
    Fintype.card {B : Allocation N p n // signedHist color B = H} *
      ∏ z : Fin p × Fin c, Nat.factorial ((cellSet color A0 z).card) =
    ∏ j : Fin c, Nat.factorial ((colorPartition color j).card) := by
  classical
  have hsum := card_as_fiber_sum (relabelMap color A0 H hA0)
  have hfiber : ∀ B : {B : Allocation N p n // signedHist color B = H},
      Fintype.card {g : colorPreservingDecks color // relabelMap color A0 H hA0 g = B} =
        ∏ z : Fin p × Fin c, Nat.factorial ((cellSet color A0 z).card) :=
    fun B => fiber_card_relabelMap color A0 H hA0 B
  have hcard := card_colorPreservingDecks color
  rw [Finset.sum_congr rfl (fun B _ => hfiber B)] at hsum
  rw [Finset.sum_const_nat (fun B _ => rfl)] at hsum
  simp only [Finset.card_univ] at hsum
  rw [hcard] at hsum
  exact hsum.symm

/-- **The stationary histogram margin**: the probability that a stationary
    uniform-permutation draw yields the histogram `H = signedHist color A0`. -/
theorem histogram_stationary_mass
    (n : Fin p → Nat) (hsum : (∑ i, n i) = N)
    (A0 : Allocation N p n) (hA0 : signedHist color A0 = H) :
    (Fintype.card {B : Allocation N p n // signedHist color B = H} : Rat) /
      (Fintype.card (Allocation N p n) : Rat) =
    (∏ i, Nat.factorial (n i) : Rat) *
      (∏ j, Nat.factorial ((colorPartition color j).card) : Rat) /
      ((Nat.factorial N : Rat) * ∏ z, Nat.factorial ((cellSet color A0 z).card) : Rat) := by
  classical
  have hfact : Fintype.card {B : Allocation N p n // signedHist color B = H} *
      ∏ z, Nat.factorial ((cellSet color A0 z).card) =
    ∏ j, Nat.factorial ((colorPartition color j).card) :=
    histogram_fiber_card color n A0 hA0
  have hall := allocation_card_mul_of_sum n hsum
  have hTNat : (∏ z : Fin p × Fin c, Nat.factorial ((cellSet color A0 z).card) : Nat) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun z _ => Nat.factorial_ne_zero _
  have hNNat : (∏ i, Nat.factorial (n i) : Nat) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
  have hTRat : (∏ z, Nat.factorial ((cellSet color A0 z).card) : Rat) ≠ 0 := by
    exact_mod_cast hTNat
  have hNRat : (∏ i, Nat.factorial (n i) : Rat) ≠ 0 := by
    exact_mod_cast hNNat
  have hcardFH : (Fintype.card {B : Allocation N p n // signedHist color B = H} : Rat) =
      (∏ j, Nat.factorial ((colorPartition color j).card) : Rat) /
        (∏ z, Nat.factorial ((cellSet color A0 z).card) : Rat) := by
    have key : (∏ j, Nat.factorial ((colorPartition color j).card) : Rat) =
        (Fintype.card {B : Allocation N p n // signedHist color B = H} : Rat) *
          (∏ z, Nat.factorial ((cellSet color A0 z).card) : Rat) := by
      exact_mod_cast hfact.symm
    exact ((div_eq_iff hTRat).mpr key).symm
  have hcardAlloc : (Fintype.card (Allocation N p n) : Rat) =
      (Nat.factorial N : Rat) / (∏ i, Nat.factorial (n i) : Rat) := by
    have key : (Nat.factorial N : Rat) =
        (Fintype.card (Allocation N p n) : Rat) * (∏ i, Nat.factorial (n i) : Rat) := by
      exact_mod_cast hall.symm
    exact ((div_eq_iff hNRat).mpr key).symm
  rw [hcardFH, hcardAlloc]
  field_simp
  push_cast
  rfl

end Shufflemath.FiniteDeck