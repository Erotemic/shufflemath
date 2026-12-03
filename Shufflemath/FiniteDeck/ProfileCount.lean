module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

public import Shufflemath.FiniteDeck.FixedPairExchange
public import Shufflemath.GSR

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

variable {X : Type*} {I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

/-!
# Profile-count theorem for an arbitrary finite subset (C1a)

For a pile's card identities `S : Finset X`, a category map `color : X → I`, a
proposed outgoing profile `a : I → Nat`, the family of `k`-subsets of `S` whose
per-category counts equal `a` has cardinality
`∏ j, Nat.choose ((S.filter (fun x => color x = j)).card) (a j)`.

## Pushforward counting (C1a/C1b transport)

The same identity for **picks**: the family of `k`-picks of pile `i` whose
card-set profile equals `a` has the same cardinality, via the `mapPick`
transport along the two-sided pick bijection.  This feeds the distribution-level
bridge: the uniform pick law pushed through the profile map has mass at `a`
equal to the product of the per-category binomials divided by
`choose (n i) k`.

The proof is the `Finset.pi` machinery of `Histograms.allocPi_card` — an ordinary
finite family of per-cell subsets — with the inverse construction being the
`filter`/`biUnion` round trip.  No dependent Sigma, no Fintype of a subtype
family.
-/

/-- Per-category subset of `S`: the cards of `S` in category `j`. -/
def profileCell (S : Finset X) (color : X → I) (j : I) : Finset X :=
  S.filter (fun x => color x = j)

/-- The profile family: the `k`-subsets of `S` whose per-category counts equal `a`. -/
noncomputable def profileFamily (S : Finset X) (color : X → I) (k : Nat) (a : I → Nat) :
    Finset (Finset X) :=
  (S.powersetCard k).filter (fun U => ∀ j, (U.filter (fun x => color x = j)).card = a j)

/-- The union of a family of per-category subsets. -/
noncomputable def profileUnionFn (u : I → Finset X) : Finset X :=
  (Finset.univ : Finset I).biUnion u

/-- The family of per-category subsets realizing `a` — one `powersetCard` cell
    per category, packaged as a `Finset.pi`.  Elements are `fun j => fun _ => u j`
    (the univ-membership proof is irrelevant). -/
noncomputable def profileChoiceFamily (S : Finset X) (color : X → I) (a : I → Nat) :
    Finset ((j : I) → j ∈ (Finset.univ : Finset I) → Finset X) :=
  (Finset.univ : Finset I).pi (fun j => (profileCell S color j).powersetCard (a j))

/-- Evaluation of a `Finset.pi` element at a category, forgetting the (trivial)
    membership proof. -/
noncomputable def choiceCell (u : (j : I) → j ∈ (Finset.univ : Finset I) → Finset X) (j : I) :
    Finset X :=
  u j (Finset.mem_univ j)

/-- The union-side evaluation of a `Finset.pi` element. -/
noncomputable def choiceUnionFn (u : (j : I) → j ∈ (Finset.univ : Finset I) → Finset X) :
    Finset X :=
  profileUnionFn (fun j => choiceCell u j)

/-- The per-category filter of a subset. -/
noncomputable def profileSplit (color : X → I) (U : Finset X) (j : I) : Finset X :=
  U.filter (fun x => color x = j)

/-! ### Round-trip lemmas (from the Nov 28 seeds, generalized) -/

theorem profile_union_filter (color : X → I) (u : I → Finset X)
    (h : ∀ j x, x ∈ u j → color x = j) (j : I) :
    ((Finset.univ : Finset I).biUnion u).filter (fun x => color x = j) = u j := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_filter.mp hx with ⟨hu, hc⟩
    rcases Finset.mem_biUnion.mp hu with ⟨i, _, hi⟩
    have hij : i = j := (h i x hi).symm.trans hc
    simpa only [hij] using hi
  · intro hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩, h j x hx⟩

/-- The biUnion of the per-category filters of a subset is the subset itself. -/
theorem profile_split_union (color : X → I) (s : Finset X) :
    (Finset.univ : Finset I).biUnion (fun j => s.filter (fun x => color x = j)) = s := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hj⟩
    exact (Finset.mem_filter.mp hj).1
  · intro hx
    exact Finset.mem_biUnion.mpr ⟨color x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩

/-- The card of the biUnion of pairwise-disjoint (by category) cells is the
    sum of the per-category cards. -/
theorem profile_union_card (color : X → I) (u : I → Finset X)
    (h : ∀ j x, x ∈ u j → color x = j) :
    ((Finset.univ : Finset I).biUnion u).card = ∑ j, (u j).card := by
  classical
  have hd : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint u := by
    intro i _ j _ hij
    change Disjoint (u i) (u j)
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy he
    subst y
    exact hij ((h i x hx).symm.trans (h j x hy))
  exact Finset.card_biUnion hd

/-! ### Membership in the choice family -/

/-- The per-cell subset filtered from the split of a family element lands in the
    chosen cell and keeps its card. -/
theorem choice_cell_subset_cell {S : Finset X} (color : X → I) (a : I → Nat)
    (u : (j : I) → j ∈ (Finset.univ : Finset I) → Finset X)
    (hu : u ∈ profileChoiceFamily S color a) (j : I) :
    choiceCell u j ⊆ profileCell S color j ∧ (choiceCell u j).card = a j := by
  have hmem := Finset.mem_pi.mp hu j (Finset.mem_univ j)
  exact Finset.mem_powersetCard.mp hmem

/-- A `Finset.pi` element's per-cell family satisfies the membership hypothesis. -/
theorem choice_color_mem {S : Finset X} (color : X → I) (a : I → Nat)
    (u : (j : I) → j ∈ (Finset.univ : Finset I) → Finset X)
    (hu : u ∈ profileChoiceFamily S color a) :
    ∀ j x, x ∈ choiceCell u j → color x = j := by
  intro j x hx
  have h := (choice_cell_subset_cell color a u hu j).1 hx
  exact Finset.mem_filter.mp h |>.2

/-! ### The bijection: image of `choiceUnionFn` over the choice family is the
     profile family; injectivity via the filter-at-category round trip -/

/-- The union of a choice-family element is a member of the profile family. -/
theorem choiceUnion_mem_profileFamily {S : Finset X} (color : X → I) (k : Nat) (a : I → Nat)
    (hsum : ∑ j, a j = k) (u : (j : I) → j ∈ (Finset.univ : Finset I) → Finset X)
    (hu : u ∈ profileChoiceFamily S color a) :
    choiceUnionFn u ∈ profileFamily S color k a := by
  classical
  have hcard : (choiceUnionFn u).card = k := by
    have h := profile_union_card color (fun j => choiceCell u j) (choice_color_mem color a u hu)
    -- card = ∑ j, (choiceCell u j).card = ∑ j, a j = k
    have h2 : ∑ j, (choiceCell u j).card = ∑ j, a j := by
      apply Finset.sum_congr rfl
      intro j _
      exact (choice_cell_subset_cell color a u hu j).2
    show (Finset.univ.biUnion fun j => choiceCell u j).card = k
    rw [h, h2, hsum]
  have hsubset : choiceUnionFn u ⊆ S := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hj⟩
    have h := (choice_cell_subset_cell color a u hu j).1 hj
    exact Finset.mem_filter.mp h |>.1
  have hprofile : ∀ j, ((choiceUnionFn u).filter (fun x => color x = j)).card = a j := by
    intro j
    have hfilter := profile_union_filter color (fun j' => choiceCell u j')
      (choice_color_mem color a u hu) j
    show ((Finset.univ.biUnion fun j' => choiceCell u j').filter (fun x => color x = j)).card = a j
    rw [hfilter]
    exact (choice_cell_subset_cell color a u hu j).2
  -- membership in the family
  have hmk : choiceUnionFn u ∈ S.powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨hsubset, hcard⟩
  exact Finset.mem_filter.mpr ⟨hmk, hprofile⟩

/-- The split of a profile-family element is a member of the choice family. -/
theorem profileSplit_mem_choiceFamily {S : Finset X} (color : X → I) (k : Nat) (a : I → Nat)
    (U : Finset X) (hU : U ∈ profileFamily S color k a) :
    (fun j _ => profileSplit color U j) ∈ profileChoiceFamily S color a := by
  classical
  have hU' := Finset.mem_filter.mp hU
  have hw : U ∈ S.powersetCard k := hU'.1
  have hprof := hU'.2
  have hsub : U ⊆ S := (Finset.mem_powersetCard.mp hw).1
  have hcardU : U.card = k := (Finset.mem_powersetCard.mp hw).2
  have hw_mem : ∀ (j : I) (h : j ∈ (Finset.univ : Finset I)),
      (fun j' _ => profileSplit color U j') j h ∈
        (profileCell S color j).powersetCard (a j) := by
    intro j h
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      rw [profileCell, Finset.mem_filter]
      exact ⟨hsub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    · exact hprof j
  exact Finset.mem_pi.mpr hw_mem

/-- The union of the split family is the subset itself. -/
theorem union_profileSplit (color : X → I) (_S : Finset X) (_k : Nat) (_a : I → Nat)
    (U : Finset X) :
    profileUnionFn (fun j => U.filter (fun x => color x = j)) = U := by
  exact profile_split_union color U

/-- The split of the union of a choice-family element is the per-cell family. -/
theorem profileSplit_choiceUnionFn {S : Finset X} (color : X → I) (a : I → Nat)
    (u : (j : I) → j ∈ (Finset.univ : Finset I) → Finset X)
    (hu : u ∈ profileChoiceFamily S color a) :
    (fun j => (choiceUnionFn u).filter (fun x => color x = j)) =
      (fun j => choiceCell u j) := by
  funext j
  exact profile_union_filter color (fun j' => choiceCell u j')
    (choice_color_mem color a u hu) j

/-- Image of `choiceUnionFn` over the choice family is the profile family. -/
theorem choiceUnionFn_image {S : Finset X} (color : X → I) (k : Nat) (a : I → Nat)
    (hsum : ∑ j, a j = k) :
    (profileChoiceFamily S color a).image choiceUnionFn = profileFamily S color k a := by
  classical
  apply Finset.ext
  intro U
  constructor
  · intro hU
    rcases Finset.mem_image.mp hU with ⟨u, hu, rfl⟩
    exact choiceUnion_mem_profileFamily color k a hsum u hu
  · intro hU
    have hw := profileSplit_mem_choiceFamily color k a U hU
    refine Finset.mem_image.mpr ⟨fun j _ => profileSplit color U j, hw, ?_⟩
    -- the image evaluation of the split family is U
    dsimp only [choiceUnionFn, choiceCell, profileUnionFn, profileSplit]
    exact profile_split_union color U

/-- Injectivity of the union evaluation on the choice family. -/
theorem choiceUnionFn_injOn {S : Finset X} (color : X → I) (a : I → Nat) :
    Set.InjOn choiceUnionFn {u : (j : I) → j ∈ (Finset.univ : Finset I) → Finset X |
      u ∈ profileChoiceFamily S color a} := by
  intro u hu v hv h_eq
  apply funext
  intro j
  apply funext
  intro h
  have hproof : h = Finset.mem_univ j := proof_irrel _ _
  rw [hproof]
  -- filter both sides of h_eq at j
  have hfilter : ((Finset.univ.biUnion (fun j' => choiceCell u j')).filter (fun x => color x = j)) =
      ((Finset.univ.biUnion (fun j' => choiceCell v j')).filter (fun x => color x = j)) := by
    have h1 := congrArg (fun s => s.filter (fun x => color x = j)) h_eq
    dsimp only [choiceUnionFn, profileUnionFn] at h1 ⊢
    exact h1
  rw [profile_union_filter color (fun j' => choiceCell u j')
    (choice_color_mem color a u hu) j,
    profile_union_filter color (fun j' => choiceCell v j')
    (choice_color_mem color a v hv) j]
    at hfilter
  exact hfilter

/-! ### The headline cardinality -/

/-- **The profile-count theorem (C1a).**  The number of `k`-subsets of `S` (a
    pile's card identities) whose per-category counts equal `a` (with
    `∑ j, a j = k`) is the product of the per-category binomials. -/
theorem profileFamily_card {S : Finset X} (color : X → I) (k : Nat) (a : I → Nat)
    (hsum : ∑ j, a j = k) :
    (profileFamily S color k a).card =
      ∏ j, Nat.choose ((profileCell S color j).card) (a j) := by
  classical
  have himage := choiceUnionFn_image (S := S) color k a hsum
  have hinj := choiceUnionFn_injOn (S := S) color a
  rw [← himage, Finset.card_image_of_injOn hinj]
  -- card of the choice family
  change ((Finset.univ : Finset I).pi (fun j => (profileCell S color j).powersetCard (a j))).card = _
  rw [Finset.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.card_powersetCard]

/-! ## A1.2 — the pick-profile transport -/

section PickTransport

variable {N p : Nat} {n : Fin p → Nat} {c : Nat} {color : Fin N → Fin c}

/-- The profile of a pick: the per-category count of its card set. -/
noncomputable def pickProfile (color : Fin N → Fin c)
    (A : Allocation N p n) (i : Fin p) (k : Nat)
    (u : Pick (n i) k) (j : Fin c) : Nat :=
  ((mapPick A i u).filter (fun x => color x = j)).card

/-- The family of picks of pile `i` whose card-set profile equals `a`. -/
noncomputable def pickProfileFamily (color : Fin N → Fin c)
    (A : Allocation N p n) (i : Fin p) (k : Nat)
    (a : Fin c → Nat) : Finset (Pick (n i) k) :=
  (Finset.univ : Finset (Pick (n i) k)).filter
    (fun u => ∀ j, pickProfile color A i k u j = a j)

/-- **The raw profile-family (specialized).** The `k`-subsets of the pile's
    card identities whose per-category counts equal `a`.

    This mirrors `profileFamily` but is stated directly with the local filter
    form so it stays definitionally equal to the construction used in the
    mapPick transport (the shared `profileFamily` uses a generic-category
    instance scheme that is not defeq to a specialized `Fin c` filter). -/
noncomputable def pickProfileFamilyRaw (color : Fin N → Fin c) (A : Allocation N p n) (i : Fin p) (k : Nat)
    (a : Fin c → Nat) : Finset (Finset (Fin N)) :=
  ((pileCard A i).powersetCard k).filter
    (fun W => ∀ j, (W.filter (fun x => color x = j)).card = a j)

/-- **Pick-profile count (C1a transport).**  The family of `k`-picks of pile `i`
    whose card-set profile equals `a` has the same cardinality as the raw
    profile family of `pileCard A i`. -/
theorem pickProfileFamily_card (A : Allocation N p n) (i : Fin p) (k : Nat)
    (a : Fin c → Nat) (hsum : ∑ j, a j = k) :
    (pickProfileFamily color A i k a).card =
      ∏ j, Nat.choose ((pileCard A i).filter (fun x => color x = j) |>.card) (a j) := by
  classical
  have himage : (pickProfileFamily color A i k a).image (mapPick A i) =
      pickProfileFamilyRaw color A i k a := by
    apply Finset.ext
    intro W
    constructor
    · intro hW
      rcases Finset.mem_image.mp hW with ⟨u, hu, rfl⟩
      rw [pickProfileFamily] at hu
      have hu_f := Finset.mem_filter.mp hu
      have hsubset := mapPick_subset A i u
      have hcard := mapPick_card A i u
      show (mapPick A i u) ∈ ((pileCard A i).powersetCard k).filter
        (fun U => ∀ j, (U.filter (fun x => color x = j)).card = a j)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsubset, hcard⟩, ?_⟩
      intro j
      exact hu_f.2 j
    · intro hW
      have hW_f := Finset.mem_filter.mp hW
      have hW_pw := Finset.mem_powersetCard.mp hW_f.1
      have hW_prof := hW_f.2
      have hu_mem : pickOfCardSet' A i W (fun x hx => hW_pw.1 hx) hW_pw.2 ∈ pickProfileFamily color A i k a := by
        rw [pickProfileFamily]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro j
        show ((mapPick A i (pickOfCardSet' A i W (fun x hx => hW_pw.1 hx) hW_pw.2)).filter
          (fun x => color x = j)).card = a j
        rw [mapPick_pickOfCardSet' A i W (fun x hx => hW_pw.1 hx) hW_pw.2]
        exact hW_prof j
      exact Finset.mem_image.mpr ⟨pickOfCardSet' A i W (fun x hx => hW_pw.1 hx) hW_pw.2,
        hu_mem, mapPick_pickOfCardSet' A i W (fun x hx => hW_pw.1 hx) hW_pw.2⟩
  have hinj : Set.InjOn (mapPick A i) {u : Pick (n i) k | u ∈ pickProfileFamily color A i k a} :=
    fun u _ v _ h => mapPick_injective A i k h
  rw [← Finset.card_image_of_injOn hinj, himage]
  -- The raw form and the generic `profileFamily` unfold to identical membership
  -- propositions (the choice of decidability instance only affects the `filter`,
  -- not the set of its elements), so they are equal as finsets.  Reuse the
  -- proven generic `profileFamily_card`.
  have hrw_eq : pickProfileFamilyRaw color A i k a = profileFamily (pileCard A i) color k a := by
    ext W
    simp only [pickProfileFamilyRaw, profileFamily, Finset.mem_filter, Finset.mem_powersetCard]
  rw [hrw_eq]
  exact profileFamily_card color k a hsum

end PickTransport

end FiniteDeck
end Shufflemath
