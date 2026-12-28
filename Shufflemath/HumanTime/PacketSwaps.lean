module

public import Shufflemath.HumanTime.PacketFifty
public import Shufflemath.HumanTime.SharpSwaps

@[expose] public section

/-!
# Five passes to start each half

The packet moment bounds apply to the first cut after five passes.
Both halves have the same instructions, including the middle phase.
-/

namespace Shufflemath.HumanTime

open FiniteDeck PacketMoment

variable {N r c : ℕ} {ε : ℚ}

def packetSwaps (r c : ℕ) := twoPiles 50 25 (5,5) [(r,r),(c,c)]

lemma packet_front {s : ℕ} (h : s = 49 ∨ s = 50) :
    (avg fun p => folded (slices s 25) (dens s 5) p ^ 2) ≤ ((1608/1000 : ℚ) : ℝ) := by
  rw [folded_moment (by omega) (by omega),Rat.cast_le]
  rcases h with rfl | rfl
  · exact forty_nine.le.trans (by norm_num)
  · exact fifty.le

private lemma packet_reaches (hn : N = 99 ∨ N = 100)
    (h : SharpSwaps N 50 25 5 (r,r) c (471/10^6) ε (1608/1000) (1608/1000))
    (legal : (packetSwaps r c).Legal 50 (newView N 0) ∧
      (∀ i ≠ 0, (packetSwaps r c).view (newView N 0) i = []) ∧
      (packetSwaps r c).total Action.tally (newView N 0) = (10 + 2*r + 2*c,5,5,2)) :
    (packetSwaps r c).Reaches 50 N ε (10 + 2*r + 2*c,5,5,2) :=
  ⟨⟨legal.1,legal.2.1⟩, h.with_front (packet_front (.inr rfl)) (packet_front (by omega))
    ⟨legal.1,legal.2.1⟩,legal.2.2⟩

theorem packet_third (h : N = 99 ∨ N = 100) :
    (packetSwaps 9 6).Reaches 50 N (1/3) (40,5,5,2) := by
  rcases h with rfl | rfl <;>
    refine packet_reaches (by omega) ?_ (by decide +kernel) <;>
    simp only [SharpSwaps,jointTV,jointDiff,labelFiberNum,Nat.choose_eq_descFactorial_div_factorial] <;>
    decide +kernel

theorem packet_tenth (h : N = 99 ∨ N = 100) :
    (packetSwaps 11 7).Reaches 50 N (1/10) (46,5,5,2) := by
  rcases h with rfl | rfl <;>
    refine packet_reaches (by omega) ?_ (by decide +kernel) <;>
    simp only [SharpSwaps,jointTV,jointDiff,labelFiberNum,Nat.choose_eq_descFactorial_div_factorial] <;>
    decide +kernel

end Shufflemath.HumanTime
