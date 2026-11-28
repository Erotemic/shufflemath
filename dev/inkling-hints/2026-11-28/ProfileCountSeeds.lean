module

public import Shufflemath.FiniteDeck.Histograms
public import Mathlib.Data.Finset.Pi

@[expose] public section

namespace Shufflemath.Nov28Seeds

-- UNCOMPILED CANDIDATES for A §1. The point is an ordinary Finset family,
-- not a dependent family of subtypes with changing Fintype instances.
variable {X I : Type*} [Fintype I] [DecidableEq I] [DecidableEq X]

 theorem union_filter_color (color : X → I) (u : I → Finset X)
    (h : ∀ j x, x ∈ u j → color x = j) (j : I) :
    ((Finset.univ.biUnion u).filter (fun x => color x = j)) = u j := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_filter.mp hx with ⟨hu,hc⟩
    rcases Finset.mem_biUnion.mp hu with ⟨i,_,hi⟩
    have hij : i = j := (h i x hi).symm.trans hc
    simpa only [hij] using hi
  · intro hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩,h j x hx⟩

 theorem split_union_color (color : X → I) (s : Finset X) :
    (Finset.univ.biUnion (fun j : I => s.filter (fun x => color x = j))) = s := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j,_,hj⟩
    exact (Finset.mem_filter.mp hj).1
  · intro hx
    exact Finset.mem_biUnion.mpr ⟨color x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx,rfl⟩⟩

 theorem colorFamily_card (color : X → I) (u : I → Finset X)
    (h : ∀ j x, x ∈ u j → color x = j) :
    (Finset.univ.biUnion u).card = ∑ j, (u j).card := by
  classical
  have hd : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint u := by
    intro i _ j _ hij
    change Disjoint (u i) (u j)
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy he
    subst y
    exact hij ((h i x hx).symm.trans (h j x hy))
  exact Finset.card_biUnion hd

-- A fixed-cardinality/profile family as ordinary finite sets. The inverse
-- functions are now union_filter_color and split_union_color; card is
-- colorFamily_card. Construct an Equiv using these facts with a constant
-- codomain function family, or count by Finset.image of union on a Finset.pi.
-- Use Finset.mem_pi to characterize membership in the family of choices
-- (pile.filter color).powersetCard (a j). Finset.pi uses functions on a member
-- of the indexing finset; remove that proof argument on univ via proof irrelevance.
-- See A §1 for the exact cardinality statement and invalid profile guards.

end Shufflemath.Nov28Seeds
