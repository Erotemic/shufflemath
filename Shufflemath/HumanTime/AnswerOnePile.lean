module

public import Shufflemath.HumanTime.Answer
public import Shufflemath.HumanTime.Habits
public import Shufflemath.HumanTime.OneHand

@[expose] public section

/-!
# Answers without the catalogue

`one_pile_works` is the exact law of `m` riffles, for every deck that fits in one hand.  `at_least` gives a least time for every deck and
hand from what `Always` holds for the counts of riffles and cuts.
-/

namespace Shufflemath.HumanTime

open FiniteDeck

/-- **Riffling the whole deck `m` times** works if the exact distance of `m` riffles is small enough. -/
theorem one_pile_works {cap n m : ℕ} {ε U : ℚ} {P : Profile} (h2 : 2 ≤ n) (hcap : n ≤ cap) (tv : rifflePassTV n m ≤ ε) (cost : m * P.riffle n = U) :
    Steps.Works [.riffle 0 m] cap n ε P U := by
  have legal := riffles_legal (cap := cap) (0 : Fin 1) h2 hcap m (l := (List.range n).map some) (by simp)
  have say : ∀ m, Script.say (List.replicate m (.riffle (0 : Fin 1))) [0] = List.replicate m (.riffle 0 1) ∧
      Script.seats (List.replicate m (.riffle (0 : Fin 1))) [0] = [0] := fun m => by
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih => exact ⟨congrArg (Step.riffle 0 1 :: ·) ih.1, ih.2⟩
  refine Script.Plays.works (as := List.replicate m (.riffle (0 : Fin 1))) (ε := ε) ⟨legal.1, legal.2⟩
    ((riffles_tv_eq 0 h2 m).le.trans (by exact_mod_cast tv)) (by omega) le_rfl ?_ (say m).2 ⟨⟨h2, hcap⟩, rfl⟩ ?_
  · rw [(say m).1]; simp [Steps.expand]
  · simp only [Steps.cost, Step.cost, List.getD_cons_zero, add_zero]; exact cost

/-- Every script that gets `n` cards within `ε` of uniform has `x.2.2 ≤ x.1 * passes + x.2.1 * cuts`. -/
def Always (cap n : ℕ) (ε : ℚ) (x : ℕ × ℕ × ℕ) : Prop :=
  ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap n r r' → bs.tv n r r' ≤ ε →
    x.2.2 ≤ x.1 * bs.total Action.passCount (newView n r) + x.2.1 * bs.total Action.cutCount (newView n r)

/-- No pass can act on more cards than the deck contains. -/
lemma Script.Plays.cap_min {ι : Type*} [DecidableEq ι] [Fintype ι] {cap n : ℕ} {bs : Script ι} {r r' : ι}
    (h : bs.Plays cap n r r') : bs.Plays (min n cap) n r r' := by
  rcases le_total n cap with le | le
  · rw [min_eq_left le]; exact h.cap_le
  · rw [min_eq_right le]; exact h

/-- With at most `b` passes the coin strings cannot cover enough orders. -/
theorem known_support {cap n : ℕ} {ε : ℚ} (b : ℕ)
    (few : (2 : ℚ) ^ (min n cap * b) < (1 - ε) * n.factorial) : Always cap n ε (1, 0, b + 1) :=
  fun ι _ _ bs r r' play tv => by
    have coins := play.cap_min.coins_gt tv _ few
    have h := lt_of_mul_lt_mul_left (coins.trans_le (coins_le bs _ play.cap_min.legal)) (Nat.zero_le _)
    simpa using Nat.succ_le_of_lt h

/-- By the count of surviving neighbours. -/
theorem known_gaps {cap n : ℕ} {ε : ℚ} (ν b : ℕ) (ms : List ℕ) (hn : 0 < n) (gaps : allowance n ε ν ms + b < (ν + 2) * (n - 1 : ℕ)) :
    Always cap n ε (min n cap - 1, ν + 2, b + 1) := fun ι _ _ bs r r' play tv => by
  have play := play.cap_min
  exact (play.gaps_gt hn tv ν b ms gaps).trans_le (Nat.add_le_add_right (gaps_le bs _ play.legal) _)

/-- A deck that does not fit in one hand needs two cuts. -/
theorem known_two {cap n : ℕ} {ε : ℚ} (hcap : cap < n) (h5 : 5 ≤ n) (small : ε ≤ 1 / 3) : Always cap n ε (0, 1, 2) :=
  fun ι _ _ bs r r' play tv => by
    have := play.two_cuts hcap h5 tv (by have := (Rat.cast_le (K := ℝ)).mpr small; push_cast at this; exact this)
    simpa using this

/-- Two cuts leave some card unable to reach some place. -/
theorem known_three {cap n : ℕ} {ε : ℚ} (hcap : cap < n) (h2 : 2 ≤ n) (small : ε < 1 / n) :
    Always cap n ε (0, 1, 3) :=
  fun ι _ _ bs r r' play tv => by
    have := play.three_cuts hcap h2 tv (by have := (Rat.cast_lt (K := ℝ)).mpr small; push_cast at this; exact this)
    simpa using this

/-- At the usual thresholds, test the entire missing rectangle of cards and places. -/
theorem known_three_set {cap n : ℕ} {ε : ℚ} (hcap : cap < n) (h5 : 5 ≤ n) (small : ε ≤ 1 / 3)
    (gap : ε < 1 - cap.choose (n - cap) / (n.choose (n - cap) : ℚ)) : Always cap n ε (0, 1, 3) :=
  fun ι _ _ bs r r' play tv => by
    have need : 3 ≤ bs.total Action.cutCount (newView n r) := by
      by_contra! few
      rcases play.two_cut_bound (handled_expect r bs) hcap h5 (by omega) with far | far
      · exact absurd (tv.trans (by have := (Rat.cast_le (K := ℝ)).mpr small; push_cast at this; exact this : (ε : ℝ) ≤ 1 / 3)) (not_le.mpr far)
      · exact absurd (far.trans tv) (not_le.mpr (by have := (Rat.cast_lt (K := ℝ)).mpr gap; push_cast at this; exact this))
    simpa using need

/-- Two full hands need four. -/
theorem known_four {cap n : ℕ} {ε : ℚ} (c4 : 4 ≤ cap) (big : 2 * cap ≤ n + 1) (small : ε ≤ 1 / 3) : Always cap n ε (0, 1, 4) :=
  fun ι _ _ bs r r' play tv => by
    have := play.four_cuts c4 big tv (by have := (Rat.cast_le (K := ℝ)).mpr small; push_cast at this; exact this)
    simpa using this

/-- Smaller hands can only restrict the set of legal scripts. -/
theorem known_five {cap n : ℕ} {ε : ℚ} (hc : cap ≤ 50) (hn : n = 99 ∨ n = 100)
    (small : ε ≤ 381 / 1000) : Always cap n ε (0, 1, 5) :=
  fun ι _ _ bs r r' play tv => by
    have large : bs.Plays 50 n r r' := ⟨play.legal.mono hc, play.ends⟩
    have bound := (Rat.cast_le (K := ℝ)).mpr small
    push_cast at bound
    simpa using large.five_cuts hn tv bound

/-- Test the number of final packets and the earliest possible join
that can supply a final position. -/
theorem known_cover {cap n : ℕ} {ε : ℚ} (q k : ℕ) (hm : 0 < cap)
    (gap : ε < 1 - (k+1) * cap / (n : ℚ)) (hq : q * cap < n) :
    Always cap n ε (0, 1, 2*q+k+1) :=
  fun ι _ _ bs r r' play tv => by
    have bound := (Rat.cast_lt (K := ℝ)).mpr gap
    push_cast at bound
    simpa using play.cover_cuts hm tv q k bound hq

/-- A full-deck allocation witness. Use descending factorials so that
checking the binomial coefficient also works for large hands. -/
theorem known_allocation {cap n : ℕ} {ε : ℚ} (a b : ℕ) (hm : 0 < cap)
    (small : 1 < (1-ε)*n) (room : a*cap < n)
    (few : (↑((cap.descFactorial (cap/2) / (cap/2).factorial) ^ (b-1) *
        (cap.factorial ^ (n/cap) * (n%cap).factorial)) : ℚ) < (1-ε)*n.factorial) :
    Always cap n ε (0, 1, a+b) :=
  fun ι _ _ bs r r' play tv => by
    simpa using play.allocation_cuts hm tv small a b room
      (by rw [Nat.choose_eq_descFactorial_div_factorial]; exact few)

/-- Whoever does not cut riffles as often as the exact law asks. -/
theorem known_riffles {cap n m : ℕ} {ε : ℚ} (h2 : 2 ≤ n) (few : ∀ q < m, ε < rifflePassTV n q) : Always cap n ε (1, m, m) :=
  fun ι _ _ bs r r' play tv => by
    show m ≤ 1 * _ + m * _
    rcases play.riffles_or_cut h2 tv few with h | h
    · omega
    · exact (Nat.le_mul_of_pos_right m h).trans (Nat.le_add_left _ _)

/-- **Nothing is faster**, for any deck and hand at constant prices, by what is known of the counts. -/
theorem at_least {cap n : ℕ} {ε ρ x y c L : ℚ} {low : List (ℕ × ℕ × ℕ)} (most : ℕ) (hn : 0 < n) (c0 : 0 ≤ c)
    (known : ∀ z ∈ low, Always cap n ε z) (enough : Enough low ρ (x + y) L most) : AtLeast cap n ε (constant ρ x y c) L :=
  fun ι _ _ bs r r' play tv => play.time_constant_ge hn c0 (enough.le fun z hz => known z hz ι bs r r' play tv)

end Shufflemath.HumanTime
