module

public import Shufflemath.HumanTime.AnswerOnePile
public import Shufflemath.HumanTime.AnswerTwoPiles

@[expose] public section

/-!
# One routine for every deck of 51 to 100 cards

For players who can riffle the whole deck: 9 riffles are within 1/3 of uniform, 11 within 1/10 (`whole_deck`).

For players who riffle half a deck at a time: split the deck in halves (the top one takes the odd card).  Riffle each half 11 times, swap
half of each, riffle each 9 times, swap again, riffle each 9 times, and put them together: the deck is within 1/10 of uniform (`half_deck_tenth`).
With 10, 8 and 8 riffles it is within 1/3 (`half_deck_third`).
-/

namespace Shufflemath.HumanTime

open FiniteDeck

/-- Riffle both halves `a` times, swap half of each, `b` times, swap, `c` times. -/
def halfDeck (N a b c : ℕ) : Script (Fin 4) := twoPiles ((N + 1) / 2) ((N + 1) / 2 / 2) (a, a) [(b, b), (c, c)]

/-- `x` bounds both errors of `r` passes over any pile of `lo` to `hi` cards. -/
def PilesBelow (lo hi : ℕ) (v : ℚ) (r : ℕ) (x : ℚ × ℚ) : Prop := ∀ s ≤ hi, lo ≤ s → Covers s v x r

instance (lo hi : ℕ) (v : ℚ) (r : ℕ) (x : ℚ × ℚ) : Decidable (PilesBelow lo hi v r x) := inferInstanceAs (Decidable (∀ _ ≤ _, _))

/-- What a range of decks has to meet. -/
def Splits (lo hi : ℕ) (v q : ℚ) : Prop := ∀ N ≤ hi, lo ≤ N →
  (Junction ((N + 1) / 2 - (N + 1) / 2 / 2) ((N + 1) / 2 / 2) v ∧ Junction ((N + 1) / 2 / 2) (N - (N + 1) / 2 - (N + 1) / 2 / 2) v) ∧
    ChainsBelow N ((N + 1) / 2) ((N + 1) / 2 / 2) (2 ^ 400) [q]

instance (lo hi : ℕ) (v q : ℚ) : Decidable (Splits lo hi v q) := inferInstanceAs (Decidable (∀ _ ≤ _, _))

theorem halfDeck_near {lo hi N a b c : ℕ} {v q ε : ℚ} {x y z : ℚ × ℚ} (h4 : 4 ≤ lo) (hN : lo ≤ N ∧ N ≤ hi) (s : Splits lo hi v q)
    (ha : PilesBelow (lo / 2) ((hi + 1) / 2) v a x) (hb : PilesBelow (lo / 2) ((hi + 1) / 2) v b y)
    (hc : PilesBelow (lo / 2) ((hi + 1) / 2) v c z) (tv : planTV (fromTwo [q]) [x + x, y + y, z + z] ≤ ε)
    (h : (halfDeck N a b c).Plays 50 N 0 0) : (halfDeck N a b c).tv N 0 0 ≤ ε := by
  obtain ⟨j, ch⟩ := s N hN.2 hN.1
  have both : ∀ {r : ℕ} {e : ℚ × ℚ}, PilesBelow (lo / 2) ((hi + 1) / 2) v r e → PhaseBelow N ((N + 1) / 2) v (r, r) (e + e) := fun p =>
    have l := p ((N + 1) / 2) (by omega) (by omega)
    have r := p (N - (N + 1) / 2) (by omega) (by omega)
    ⟨add_le_add l.1 r.1, add_le_add l.2 r.2⟩
  refine two_piles_near (W := 2 ^ 400) (es := [y + y, z + z]) (by omega) j rfl ?_ ⟨ch, by simp, by simp⟩ tv h
  intro p hp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  exacts [both ha, both hb, both hc]

/-- The routine is legal, and takes these passes, cuts, stacks and carries. -/
def Fine (a b c : ℕ) (t : ℕ × ℕ × ℕ × ℕ) (N : ℕ) : Prop :=
  (halfDeck N a b c).Plays 50 N 0 0 ∧ (halfDeck N a b c).total Action.tally (newView N 0) = t

lemma fine_tenth : ∀ N ≤ 100, 51 ≤ N → Fine 11 9 9 (58, 5, 5, 2) N := by
  have h : ∀ N ≤ 100, 51 ≤ N → (halfDeck N 11 9 9).Legal 50 (newView N 0) ∧
      (∀ i ≠ 0, (halfDeck N 11 9 9).view (newView N 0) i = []) ∧ (halfDeck N 11 9 9).total Action.tally (newView N 0) = (58, 5, 5, 2) := by
    decide +kernel
  exact fun N h1 h2 => ⟨⟨(h N h1 h2).1, (h N h1 h2).2.1⟩, (h N h1 h2).2.2⟩

lemma fine_third : ∀ N ≤ 100, 51 ≤ N → Fine 10 8 8 (52, 5, 5, 2) N := by
  have h : ∀ N ≤ 100, 51 ≤ N → (halfDeck N 10 8 8).Legal 50 (newView N 0) ∧
      (∀ i ≠ 0, (halfDeck N 10 8 8).view (newView N 0) i = []) ∧ (halfDeck N 10 8 8).total Action.tally (newView N 0) = (52, 5, 5, 2) := by
    decide +kernel
  exact fun N h1 h2 => ⟨⟨(h N h1 h2).1, (h N h1 h2).2.1⟩, (h N h1 h2).2.2⟩

/-- Closes `PilesBelow` for numbers. -/
macro "piles" : tactic => `(tactic| (
  simp only [PilesBelow, Covers, rifflePassTV, localTVNum, eulerianCounts_eq, slicedTV, secondOrder, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel))

lemma piles_small_11 : PilesBelow 25 47 (59 / 250) 11 (9021 / 500000, 367 / 200000) := by piles
lemma piles_small_9 : PilesBelow 25 47 (59 / 250) 9 (18261 / 250000, 331 / 25000) := by piles
lemma piles_large_11 : PilesBelow 47 50 (171 / 1000) 11 (20291 / 1000000, 331 / 200000) := by piles
lemma piles_large_9 : PilesBelow 47 50 (171 / 1000) 9 (8067 / 100000, 2779 / 200000) := by piles
lemma piles_10 : PilesBelow 25 50 (59 / 250) 10 (40533 / 1000000, 5323 / 1000000) := by piles
lemma piles_8 : PilesBelow 25 50 (59 / 250) 8 (79121 / 500000, 49659 / 1000000) := by piles

lemma splits : Splits 51 100 (59 / 250) (533 / 100000) := by decide +kernel
lemma splits_large : Splits 95 100 (171 / 1000) (2699 / 1000000) := by decide +kernel

/-- **11, 9 and 9 riffles of each half, with two swaps: within 1/10, for every deck of 51 to 100 cards.** -/
theorem half_deck_tenth {N : ℕ} (hN : 51 ≤ N ∧ N ≤ 100) : (halfDeck N 11 9 9).Reaches 50 N (1 / 10) (58, 5, 5, 2) := by
  obtain ⟨h, t⟩ := fine_tenth N hN.2 hN.1
  refine ⟨h, ?_, t⟩
  rcases le_or_gt N 94 with c | c
  · exact halfDeck_near (lo := 51) (hi := 94) (by norm_num) ⟨hN.1, c⟩ (fun N h => splits N (h.trans (by norm_num)))
      piles_small_11 piles_small_9 piles_small_9 (by decide +kernel) h
  · exact halfDeck_near (lo := 95) (hi := 100) (by norm_num) ⟨c, hN.2⟩ splits_large
      piles_large_11 piles_large_9 piles_large_9 (by decide +kernel) h

/-- **10, 8 and 8 riffles of each half, with two swaps: within 1/3, for every deck of 51 to 100 cards.** -/
theorem half_deck_third {N : ℕ} (hN : 51 ≤ N ∧ N ≤ 100) : (halfDeck N 10 8 8).Reaches 50 N (1 / 3) (52, 5, 5, 2) := by
  obtain ⟨h, t⟩ := fine_third N hN.2 hN.1
  exact ⟨h, halfDeck_near (lo := 51) (hi := 100) (by norm_num) hN splits piles_10 piles_8 piles_8 (by decide +kernel) h, t⟩

lemma whole_deck_law : rifflePassTV 100 9 ≤ 1 / 3 ∧ rifflePassTV 100 11 ≤ 1 / 10 := by
  simp only [rifflePassTV, localTVNum, eulerianCounts_eq, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- **9 riffles of the whole deck are within 1/3 and 11 within 1/10, for every deck of at most 100 cards**, at any prices. -/
theorem whole_deck {N cap : ℕ} (hN : 2 ≤ N ∧ N ≤ 100) (hcap : N ≤ cap) (P : Profile) :
    Steps.Works [.riffle 0 9] cap N (1 / 3) P (9 * P.riffle N) ∧ Steps.Works [.riffle 0 11] cap N (1 / 10) P (11 * P.riffle N) :=
  ⟨one_pile_works (by omega) hcap ((rifflePassTV_mono (by omega) hN.2 9).trans whole_deck_law.1) (by norm_num),
    one_pile_works (by omega) hcap ((rifflePassTV_mono (by omega) hN.2 11).trans whole_deck_law.2) (by norm_num)⟩

end Shufflemath.HumanTime
