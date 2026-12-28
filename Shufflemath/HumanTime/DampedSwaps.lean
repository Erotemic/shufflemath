module

public import Shufflemath.HumanTime.OrderedMiddle
public import Shufflemath.HumanTime.PacketSwaps

@[expose] public section

/-! # Five passes, a balanced exchange, six to nine passes, the same
exchange and seven passes. All steps, capacities, counts and TV
thresholds refer to the physical four-slot script.
-/

namespace Shufflemath.HumanTime

open Equiv Finset FiniteDeck InputPacket

variable {N r : ℕ}

private lemma damped_middle (hn : N = 99 ∨ N = 100)
    (hm : 50 < N) (hk : 25 ≤ N-50)
    {M : ℚ} (hm0 : 0 ≤ M)
    (cost : budget 50 (N-50) 25 25 r (10816/10000) (1664/100000) ≤ (2*M)^2)
    {g : Deck N → ℝ} (hg : Within 1 g) (σ : Deck N) :
    let hs := twoPilePartition_sum N 50 hm.le
    let T := twoPileSwap N 50 25 hm.le (by decide) hk
    let G := fun τ => ex (phaseKernel hs (7,7) (τ * T)) g
    |ex (phaseKernel hs (r,r) σ) G - ex (pileIdealProtocol N 2 (caps N 50) hs σ) G| ≤ (M : ℝ) := by
  let hs := twoPilePartition_sum N 50 hm.le
  let sa := twoPilePartition_sum 50 25 (by decide)
  let sb := twoPilePartition_sum (N-50) 25 hk
  have bound : MomentBound (tensorKernel (finish sa 7) (finish sb 7))
      ((10816/10000 : ℚ) : ℝ) ((1664/100000 : ℚ) : ℝ) := by
    push_cast
    exact two_destinations (Or.inr rfl) (by omega) sa sb
  exact exchange_bound hs sa sb hm (by decide) (by decide) hk _ _
    (cross_exchange hm.le (by decide : 25 ≤ 50) hk hs sa sb) bound hm0 cost hg σ

private lemma ends_numbers (hn : N = 99 ∨ N = 100) :
    let X := (1608/1000 : ℚ) * (1608/1000) * focus N 50 25
    Swap N 50 25 (471/10^6) ∧ 1 < X ∧
      (X-1) * (471/10^6 + normFifty 7 / 10^10) ≤ (2 * (68/1000))^2 := by
  rcases hn with rfl | rfl <;> decide +kernel

/-- Two exchanges, five passes to start and seven to finish. -/
def fiveSeven (b : ℕ × ℕ) := twoPiles 50 25 (5,5) [b,(7,7)]

private theorem damped_reaches (hn : N = 99 ∨ N = 100)
    {M ε : ℚ} {b : ℕ × ℕ}
    (middle : ∀ (hm : 50 < N) (hk : 25 ≤ N-50) {g : Deck N → ℝ}, Within 1 g → ∀ σ,
      let hs := twoPilePartition_sum N 50 hm.le
      let T := twoPileSwap N 50 25 hm.le (by decide) hk
      let G := fun τ => ex (phaseKernel hs (7,7) (τ * T)) g
      |ex (phaseKernel hs b σ) G - ex (pileIdealProtocol N 2 (caps N 50) hs σ) G| ≤ (M : ℝ))
    (target : M + 68/1000 ≤ ε)
    (legal : (fiveSeven b).Legal 50 (newView N 0) ∧
      (∀ i ≠ 0, (fiveSeven b).view (newView N 0) i = []) ∧
      (fiveSeven b).total Action.tally (newView N 0) = (24 + b.1 + b.2,5,5,2)) :
    (fiveSeven b).Reaches 50 N ε (24 + b.1 + b.2,5,5,2) := by
  have hm : 50 < N := by omega
  have hk : 25 ≤ N-50 := by omega
  have ha : 25 ≤ 50 := by decide
  obtain ⟨route,large,small⟩ := ends_numbers hn
  have E := swap_ends route (by decide) (by omega) (by decide : 7 ∈ Icc 6 12)
    (packet_front (.inr rfl)) (packet_front (by omega)) large hm.le ha hk
  have hp : (fiveSeven b).Plays 50 N 0 0 := ⟨legal.1,legal.2.1⟩
  refine ⟨hp,two_swaps_of_plan hm ha hk ?_ hp,legal.2.2⟩
  intro g hg σ
  have near := three_phases_after_last E hm (b := b) (middle hm hk)
    (y := ((68/1000 : ℚ) : ℝ)) (by norm_num) (by exact_mod_cast small)
    (hg.comp (fixedCutDeck hm.le ha hk)) σ
  rw [avg_cut hm.le ha hk g] at near
  exact near.trans (by exact_mod_cast target)

/-- Either pile can take the shorter middle batch, independently
of whether the second pile has 49 or 50 cards. -/
theorem ordered_either (h : N = 99 ∨ N = 100) {r v : ℕ}
    (passes : (r,v) = (7,6) ∨ (r,v) = (6,7)) :
    (fiveSeven (r,v)).Reaches 50 N (1/3) (37,5,5,2) := by
  have count : 37 = 24 + r + v := by
    rcases passes with eq | eq <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq <;> rfl
  rw [count]
  refine damped_reaches (b := (r,v)) h (M := 254/1000) ?_ (by norm_num) ?_
  · intro hm hk g hg σ
    let hs := twoPilePartition_sum N 50 hm.le
    let sa := twoPilePartition_sum 50 25 (by decide)
    let sb := twoPilePartition_sum (N-50) 25 hk
    push_cast
    exact OutputPacket.after_exchange hs hm.le sa sb _ _
      (cross_exchange hm.le (by decide : 25 ≤ 50) hk hs sa sb) (by norm_num)
      (OutputPacket.ordered_budget passes (by omega) sa sb) hg σ
  · rcases passes with eq | eq <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq <;>
      rcases h with rfl | rfl <;> decide +kernel

theorem ordered_third (h : N = 99 ∨ N = 100) :
    (fiveSeven (7,6)).Reaches 50 N (1/3) (37,5,5,2) :=
  ordered_either h (.inl rfl)

theorem ordered_third_flip (h : N = 99 ∨ N = 100) :
    (fiveSeven (6,7)).Reaches 50 N (1/3) (37,5,5,2) :=
  ordered_either h (.inr rfl)

theorem damped_third (h : N = 99 ∨ N = 100) :
    (packetSwaps 7 7).Reaches 50 N (1/3) (38,5,5,2) := by
  refine damped_reaches (b := (7,7)) h (M := 149/1000)
    (fun hm hk => damped_middle h hm hk (by norm_num)
      (budget_seven (.inr rfl) (by omega))) (by norm_num) ?_
  rcases h with rfl | rfl <;> decide +kernel

theorem damped_tenth (h : N = 99 ∨ N = 100) :
    (packetSwaps 9 7).Reaches 50 N (1/10) (42,5,5,2) := by
  refine damped_reaches (b := (9,9)) h (M := 32/1000)
    (fun hm hk => damped_middle h hm hk (by norm_num)
      (budget_nine (.inr rfl) (by omega))) (by norm_num) ?_
  rcases h with rfl | rfl <;> decide +kernel

end Shufflemath.HumanTime
