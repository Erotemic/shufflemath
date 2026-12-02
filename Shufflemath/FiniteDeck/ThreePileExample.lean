module

public import Shufflemath.FiniteDeck.HistogramCounts

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

/-! A concrete 3-pile / 2-color worked example (`N = 6`, `p = 3`, `c = 2`).

Capacities `n = (2, 2, 2)`. Card `i` is colored `i % 2` (color 0 for even cards,
color 1 for odd cards), and is owned by pile `i // 2` (cards `{0, 1} → pile 0`,
`{2, 3} → pile 1`, `{4, 5} → pile 2`).  This is the G5 "compiled 3-pile example"
sketch: it exercises the reachable-margin machinery end to end on concrete data,
checking the two marginal identities (`histogramRowSumCapacity` /
`histogramColumnSumCategory`) and the exact per-cell counts. -/

/-- The concrete 2-coloring: even cards are color 0, odd cards are color 1. -/
def color3 : Fin 6 → Fin 2 := fun i => ⟨i.val % 2, by omega⟩

/-- The uniform two-card-per-pile capacities. -/
def n3 : Fin 3 → Nat := fun _ => 2

/-- The concrete owner: card `x` is owned by pile `x // 2`. -/
def owner3 : Fin 6 → Fin 3 := fun x => ⟨x.val / 2, by omega⟩

/-- The valid 3-pile allocation: pile `i` holds cards `{2i, 2i+1}`. -/
def A3 : Allocation 6 3 n3 := ⟨owner3, fun i => by decide +revert⟩

/-- Pile `i` holds exactly its two cards `{2i, 2i+1}`. -/
theorem A3_pAlloc (i : Fin 3) : (Finset.univ.filter (fun x : Fin 6 => owner3 x = i)).card = 2 := by
  decide +revert

/-- Color 0 is the even cards `{0, 2, 4}`. -/
theorem A3_col_card_0 : (Finset.univ.filter (fun x : Fin 6 => color3 x = 0)).card = 3 := by
  decide

/-- Color 1 is the odd cards `{1, 3, 5}`. -/
theorem A3_col_card_1 : (Finset.univ.filter (fun x : Fin 6 => color3 x = 1)).card = 3 := by
  decide

/-- Row marginal at concrete data: pile `i` holds exactly its capacity. -/
theorem A3_row_sum (i : Fin 3) : ∑ j, ownerHist color3 A3 (i, j) = 2 := by
  rw [histogramRowSumCapacity]
  rfl

/-- Column marginal at concrete data: color `j` has exactly three cards. -/
theorem A3_col_sum (j : Fin 2) : ∑ i, ownerHist color3 A3 (i, j) = 3 := by
  rw [histogramColumnSumCategory]
  show categoryCount color3 j = 3
  simp [categoryCount, colorPartition]
  decide +revert

/-- The exact per-cell counts: every `(i, j)` cell has exactly one card (even
    cards in color 0, odd cards in color 1, one of each per pile). -/
theorem A3_cells : ownerHist color3 A3 (0, 0) = 1 ∧ ownerHist color3 A3 (0, 1) = 1 ∧
    ownerHist color3 A3 (1, 0) = 1 ∧ ownerHist color3 A3 (1, 1) = 1 ∧
    ownerHist color3 A3 (2, 0) = 1 ∧ ownerHist color3 A3 (2, 1) = 1 := by
  decide

end FiniteDeck
end Shufflemath
