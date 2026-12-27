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

/-- By the count of surviving neighbours. -/
theorem known_gaps {cap n : ℕ} {ε : ℚ} (ν b : ℕ) (ms : List ℕ) (hn : 0 < n) (gaps : allowance n ε ν ms + b < (ν + 2) * (n - 1 : ℕ)) :
    Always cap n ε (min n cap - 1, ν + 2, b + 1) := fun ι _ _ bs r r' play tv => by
  have play : bs.Plays (min n cap) n r r' := by
    rcases le_total n cap with h | h
    · rw [min_eq_left h]; exact play.cap_le
    · rw [min_eq_right h]; exact play
  exact (play.gaps_gt hn tv ν b ms gaps).trans_le (Nat.add_le_add_right (gaps_le bs _ play.legal) _)

/-- A deck that does not fit in one hand needs two cuts. -/
theorem known_two {cap n : ℕ} {ε : ℚ} (hcap : cap < n) (h5 : 5 ≤ n) (small : ε ≤ 1 / 3) : Always cap n ε (0, 1, 2) :=
  fun ι _ _ bs r r' play tv => by
    have := play.two_cuts hcap h5 tv (by have := (Rat.cast_le (K := ℝ)).mpr small; push_cast at this; exact this)
    simpa using this

/-- Two full hands need four. -/
theorem known_four {cap n : ℕ} {ε : ℚ} (c4 : 4 ≤ cap) (big : 2 * cap ≤ n + 1) (small : ε ≤ 1 / 3) : Always cap n ε (0, 1, 4) :=
  fun ι _ _ bs r r' play tv => by
    have := play.four_cuts c4 big tv (by have := (Rat.cast_le (K := ℝ)).mpr small; push_cast at this; exact this)
    simpa using this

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
