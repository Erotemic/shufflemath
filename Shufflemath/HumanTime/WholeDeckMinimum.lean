module

public import Shufflemath.HumanTime.StepsAsScript
public import Shufflemath.HumanTime.AnswerOnePile

@[expose] public section

/-!
# Fewest whole-deck riffles by deck size

A list gives the largest deck size for each pass count in turn.
The two endpoints of each interval are enough by monotonicity in deck size.
-/

namespace Shufflemath.HumanTime

open FiniteDeck

/-- Start at m passes. Each exceeded limit costs one more pass. -/
def passesAt (n m : ℕ) : List ℕ → ℕ
  | [] => m
  | hi :: more => if n ≤ hi then m else passesAt n (m+1) more

/-- A table is valid when each interval [lo,hi] has a witness at the
upper end and rules out all shorter runs at the lower end. -/
def ValidLimits (ε : ℚ) (lo m : ℕ) : List ℕ → Prop
  | [] => True
  | hi :: more => lo ≤ hi ∧ (rifflePassTV hi m ≤ ε ∧ ∀ q < m, ε < rifflePassTV lo q) ∧
      ValidLimits ε (hi+1) (m+1) more

/-- Any verified table certifies the stated routine and rules out *all*
shorter cut-free scripts, even when the riffles are split into batches. -/
theorem ValidLimits.fewest {hand n lo m : ℕ} {limits : List ℕ} {ε : ℚ}
    (valid : ValidLimits ε lo m limits) (hlo : 2 ≤ lo) (hn : lo ≤ n)
    (covered : ∃ hi ∈ limits, n ≤ hi) (hold : n ≤ hand) :
    Shuffles hand n ε [.riffle 0 (passesAt n m limits)] ∧
    ∀ st : Steps, st.cuts = 0 → Shuffles hand n ε st → passesAt n m limits ≤ st.riffles := by
  induction limits generalizing lo m with
  | nil => simp at covered
  | cons hi more ih =>
    rw [ValidLimits] at valid
    rw [passesAt]
    split
    next h =>
      have upper := (rifflePassTV_mono (by omega) h m).trans valid.2.1.1
      refine ⟨(one_pile_works (P := constant 0 0 0 0) (by omega) hold upper rfl).shuffles
        (by omega), fun st only ok => ?_⟩
      obtain ⟨as, r', play, tv, passes, cuts⟩ := ok.script (by omega)
      rw [play.only_riffles (by omega) (cuts.trans only), passes] at tv
      by_contra! few
      exact (valid.2.1.2 _ few).not_ge
        ((rifflePassTV_mono (by omega) hn _).trans (Rat.cast_le.mp tv))
    next h =>
      apply ih valid.2.2 (by omega) (by omega)
      obtain ⟨k,hk,le⟩ := covered
      exact ⟨k,(List.mem_cons.mp hk).resolve_left (by omega),le⟩

private lemma thirds : ValidLimits (1/3) 2 1 [3,4,7,12,20,32,51,83,100] := by
  simp only [ValidLimits, rifflePassTV, localTVNum, labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

private lemma tenths : ValidLimits (1/10) 2 3 [3,5,9,13,22,36,57,92,100] := by
  simp only [ValidLimits, rifflePassTV, localTVNum, labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Fewest whole-deck passes at 1/3 for every deck of 2 to 100. -/
theorem fewest_third {hand n : ℕ} (h2 : 2 ≤ n) (h : n ≤ 100) (hold : n ≤ hand) :
    let r := passesAt n 1 [3,4,7,12,20,32,51,83,100]
    Shuffles hand n (1/3) [.riffle 0 r] ∧
    ∀ st : Steps, st.cuts = 0 → Shuffles hand n (1/3) st → r ≤ st.riffles := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    thirds.fewest le_rfl h2 ⟨100,by decide,h⟩ hold

/-- Fewest whole-deck passes at 1/10 for every deck of 2 to 100. -/
theorem fewest_tenth {hand n : ℕ} (h2 : 2 ≤ n) (h : n ≤ 100) (hold : n ≤ hand) :
    let r := passesAt n 3 [3,5,9,13,22,36,57,92,100]
    Shuffles hand n (1/10) [.riffle 0 r] ∧
    ∀ st : Steps, st.cuts = 0 → Shuffles hand n (1/10) st → r ≤ st.riffles := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    tenths.fewest le_rfl h2 ⟨100,by decide,h⟩ hold

end Shufflemath.HumanTime
