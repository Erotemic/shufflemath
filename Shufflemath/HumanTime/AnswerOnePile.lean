module

public import Shufflemath.HumanTime.Answer
public import Shufflemath.HumanTime.OneHand

@[expose] public section

/-!
# Answers for every deck that fits in one hand

No catalogue is needed here: `one_pile_works` is the exact law of `m` riffles, and `at_least_of_gaps` is the count of surviving
neighbours, both for all numbers.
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
    ((riffles_tv_eq 0 h2 m).trans (by exact_mod_cast tv)) (by omega) le_rfl ?_ (say m).2 ⟨⟨h2, hcap⟩, rfl⟩ ?_
  · rw [(say m).1]; simp [Steps.expand]
  · simp only [Steps.cost, Step.cost, List.getD_cons_zero, add_zero]; exact cost

/-- **Nothing is faster**, for any deck and hand at constant prices, by the count of surviving neighbours. -/
theorem at_least_of_gaps {cap n : ℕ} {ε ρ x y c L : ℚ} (ν b most : ℕ) (ms : List ℕ) (hn : 0 < n) (c0 : 0 ≤ c)
    (gaps : allowance n ε ν ms + b < (ν + 2) * (n - 1 : ℕ)) (enough : Enough [(min n cap - 1, ν + 2, b + 1)] ρ (x + y) L most) :
    AtLeast cap n ε (constant ρ x y c) L := fun ι _ _ bs r r' play tv => by
  have play : bs.Plays (min n cap) n r r' := by
    rcases le_total n cap with h | h
    · rw [min_eq_left h]; exact play.cap_le
    · rw [min_eq_right h]; exact play
  refine play.time_constant_ge hn c0 (enough.le fun z hz => ?_)
  rw [List.mem_singleton.mp hz]
  exact (play.gaps_gt hn tv ν b ms gaps).trans_le (Nat.add_le_add_right (gaps_le bs _ play.legal) _)

end Shufflemath.HumanTime
