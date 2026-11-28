module

public import Shufflemath.FiniteDeck.FixedPairExchange
public import Shufflemath.FiniteDeck.HistogramFiber

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open Classical

/-- The two-pile capacity family: pile 0 holds `m` cards, pile 1 holds `N - m`. -/
def twoPileCap (N m : Nat) : Fin 2 → Nat := fun j => if j = 0 then m else N - m

/-- The exchanged pile-0 set is `(pile-0 of A \ U) ∪ V` where `U = mapPick A 0 u`,
    `V = mapPick A 1 v` (landed: `fixedPairOwner_filter_i`).  Its per-category count
    of color-0 cards depends only on `(a0, b0)` — the per-color counts of the two
    picked card sets.  The honest math step of the G5capstone capstone. -/
theorem exch_pile0_colorZero (N : Nat) (color : Fin N → Fin 2) {m : Nat} (hm : m ≤ N)
    (A : Allocation N 2 (twoPileCap N m)) (k : Nat)
    (hij : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩)
    (u : Pick (twoPileCap N m ⟨0, by omega⟩) k)
    (v : Pick (twoPileCap N m ⟨1, by omega⟩) k) :
    (histObs N color (pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩) ⟨0, by omega⟩).val =
      (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val
        - Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0))
        + Finset.card (mapPick A ⟨1, by omega⟩ v |>.filter (fun x : Fin N => color x = 0)) := by
  have hpile : pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩ =
      (pileCard A ⟨0, by omega⟩ \ mapPick A ⟨0, by omega⟩ u) ∪ mapPick A ⟨1, by omega⟩ v :=
    fixedPairOwner_filter_i A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)
  have hfilter : ((pileCard A ⟨0, by omega⟩ \ mapPick A ⟨0, by omega⟩ u) ∪
      mapPick A ⟨1, by omega⟩ v).filter (fun x : Fin N => color x = 0) =
      ((pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 0) \
        (mapPick A ⟨0, by omega⟩ u).filter (fun x : Fin N => color x = 0)) ∪
      (mapPick A ⟨1, by omega⟩ v).filter (fun x : Fin N => color x = 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hx
      tauto
    · intro hx
      tauto
  have hsubU : (mapPick A ⟨0, by omega⟩ u).filter (fun x : Fin N => color x = 0) ⊆
      (pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 0) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx1 : x ∈ pileCard A ⟨0, by omega⟩ :=
      mapPick_subset A ⟨0, by omega⟩ u hx.1
    exact Finset.mem_filter.mpr ⟨hx1, hx.2⟩
  have hdisj : Disjoint ((pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 0) \
      (mapPick A ⟨0, by omega⟩ u).filter (fun x : Fin N => color x = 0))
      ((mapPick A ⟨1, by omega⟩ v).filter (fun x : Fin N => color x = 0)) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    have hxR' : x ∈ mapPick A ⟨1, by omega⟩ v := (Finset.mem_filter.mp hxR).1
    have hxR'' : x ∈ pileCard A ⟨1, by omega⟩ := mapPick_subset A ⟨1, by omega⟩ v hxR'
    rw [Finset.mem_sdiff] at hxL
    have hxL'' : x ∈ pileCard A ⟨0, by omega⟩ := (Finset.mem_filter.mp hxL.1).1
    exact (Finset.disjoint_right.mp (pileCard_disjoint A hij) hxR'') hxL''
  have hvelL : (histObs N color (pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩) ⟨0, by omega⟩).val =
      Finset.card ((pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩).filter (fun x : Fin N => color x = 0)) := rfl
  have hvelR : (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val =
      Finset.card ((pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 0)) := rfl
  rw [hvelL, hvelR, hpile, hfilter, Finset.card_union_of_disjoint hdisj,
    Finset.card_sdiff_of_subset hsubU]

end FiniteDeck
end Shufflemath
