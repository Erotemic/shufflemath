module

public import Shufflemath.HumanTime.Layout
public import Shufflemath.HumanTime.Headline

@[expose] public section

/-!
# The planner's shuffle of 200 cards

Four piles of 50, three routes by a table of 12s and 13s, 12, 12, 12 and 10 passes.  The
script is legal, takes 708 s (moves free) and is a `Deals`, so `Deals.tv_le` applies.  What is
missing for an upper bound at 200 cards is `Mixes`: how fast the ideal chain mixes.
-/

namespace Shufflemath.HumanTime.FourPiles

open FiniteDeck

abbrev sizes : Fin 4 → ℕ := fun _ => 50

def table (i j : ℕ) : ℕ := if decide (i < 2) = decide (j % 2 = 0) then 13 else 12

def who (x : Fin 16) : Option (Fin 4) := if h : (x : ℕ) < 4 then some ⟨x, h⟩ else none

def slot : Fin 4 → Fin 16 := Fin.castLE (by decide)

def start : Script (Fin 16) := onSlots 15 [.cut 0 1 50, .cut 1 2 50, .cut 2 3 50]

def route : Script (Fin 16) := onSlots 15 (tableRoute 4 table)

def finish : Script (Fin 16) := onSlots 15 [.stack 0 1, .stack 0 2, .stack 0 3]

/-- Where the card now at position `i` was before the route. -/
def source (i : ℕ) : ℕ :=
  ((List.finRange 4).flatMap fun u => route.move (laid sizes who id) (slot u)).getD i 0

theorem exists_deals : ∃ K : Deck 200, (∀ i < 200, card K i = source i) ∧
    Deals 200 sizes who slot 0 0 start route finish K := by
  obtain ⟨K, hK⟩ := exists_shift (N := 200) (k := source) (by decide +kernel) (by decide +kernel)
  refine ⟨K, hK, ⟨(by decide : ∀ x u, who x = some u ↔ x = slot u), by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩⟩
  rw [laid_congr (by decide) hK]
  decide +kernel

/-- Passes per pile in the four phases. -/
def script : Script (Fin 16) :=
  start ++ deals slot route finish (fun _ => 12) [fun _ => 12, fun _ => 12, fun _ => 10]

theorem script_plays : script.Plays 50 200 0 0 := ⟨by decide +kernel, by decide +kernel⟩

theorem script_time : script.time reference 200 0 = 708 := by decide +kernel

end Shufflemath.HumanTime.FourPiles
