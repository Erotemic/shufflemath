module

public import Shufflemath.HumanTime.MiscountsSmall
public import Shufflemath.HumanTime.MiscountsLarge

@[expose] public section

/-! # Two halves without exact counts: within 1/3, or 1/6 -/

namespace Shufflemath.HumanTime

open Finset FiniteDeck

lemma middles : rifflePassTV 32 11 ≤ 1052 / 10 ^ 5 ∧ rifflePassTV 39 11 ≤ 15 / 1000 ∧ rifflePassTV 54 11 ≤ 2274 / 10 ^ 5 := by riffle_numbers

/-- **Two halves without exact counts.**  Split a deck of 51 to 100 cards roughly in half and riffle each half 7 times, cut each pile roughly in half and swap,
riffle 11 times, swap again, riffle 7 times.  If each of the five counts is off by at most 2 cards, the deck is within 1/3 of random. -/
theorem miscounted_third {N m a c a' c' : ℕ} (hN : 51 ≤ N ∧ N ≤ 100) (h : Miscount 2 N m a c a' c') :
    (miscounted m a c a' c' 7 (11, 11) 7).Plays 54 N 0 0 ∧ (miscounted m a c a' c' 7 (11, 11) 7).tv N 0 0 ≤ (1 / 3 : ℚ) := by
  refine ⟨h.plays le_rfl hN, ?_⟩
  have go : ∀ {lo hi M : ℕ} {y T : ℚ}, AllOk 2 lo hi y → rifflePassTV M 11 ≤ T → (N + 1) / 2 + 2 * 2 ≤ M → 0 ≤ y → 2 * T + y ≤ 1 / 3 → lo ≤ N → N ≤ hi →
      (miscounted m a c a' c' 7 (11, 11) 7).tv N 0 0 ≤ (1 / 3 : ℚ) := fun ok mid hM y0 sum h1 h2 =>
    h.near le_rfl hN hM riffle_54 (by norm_num) y0 (ok N h2 h1).1 (ok N h2 h1).2 mid sum
  obtain ⟨m1, m2, m3⟩ := middles
  rcases (by omega : N ≤ 56 ∨ 57 ≤ N ∧ N ≤ 63 ∨ 64 ≤ N ∧ N ≤ 70 ∨ 71 ≤ N ∧ N ≤ 77 ∨ 78 ≤ N ∧ N ≤ 84 ∨ 85 ≤ N ∧ N ≤ 92 ∨ 93 ≤ N) with h | h | h | h | h | h | h
  · exact go off_56 m1 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
  · exact go off_63 m2 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
  · exact go off_70 m2 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
  · exact go off_77 m3 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
  · exact go off_84 m3 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
  · exact go off_92 m3 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
  · exact go off_100 m3 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)

lemma middle_one : rifflePassTV 33 11 ≤ 1056 / 10 ^ 5 ∧ rifflePassTV 52 11 ≤ 2151 / 10 ^ 5 := by riffle_numbers

/-- The same with counts off by at most 1: within 1/6. -/
theorem miscounted_sixth {N m a c a' c' : ℕ} (hN : 51 ≤ N ∧ N ≤ 100) (h : Miscount 1 N m a c a' c') :
    (miscounted m a c a' c' 7 (11, 11) 7).Plays 54 N 0 0 ∧ (miscounted m a c a' c' 7 (11, 11) 7).tv N 0 0 ≤ (1 / 6 : ℚ) := by
  refine ⟨h.plays one_le_two hN, ?_⟩
  rcases (by omega : N ≤ 62 ∨ 63 ≤ N) with k | k
  · exact h.near one_le_two hN (by omega) riffle_54 (by norm_num) (by norm_num) (one_off_62 N k hN.1).1 (one_off_62 N k hN.1).2 middle_one.1 (by norm_num)
  · exact h.near one_le_two hN (by omega) riffle_54 (by norm_num) (by norm_num) (one_off_100 N hN.2 k).1 (one_off_100 N hN.2 k).2 middle_one.2 (by norm_num)

end Shufflemath.HumanTime
