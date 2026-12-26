module

public import Shufflemath.HumanTime.Catalogue
public import Shufflemath.HumanTime.Steps

@[expose] public section

/-!
# Checking an answer of the planner

The planner is a Python program and may have bugs.  So every answer it gives comes with a small Lean file that states the printed steps,
prices and numbers, and proves them with `Entry.Good.works` and `Entry.Good.fastest`.  What remains to be done is evaluation, by the kernel.
-/

namespace Shufflemath.HumanTime

/-- The printed steps can be done with at most `cap` cards in a riffle, start and end with one pile of `n` cards, leave them within `ε` of
uniform, and take `U` seconds. -/
structure Steps.Works (steps : Steps) (cap n : ℕ) (ε : ℚ) (P : Profile) (U : ℚ) : Prop where
  ok : steps.Ok cap [n] [n]
  close : steps.tv n ≤ ε
  cost : steps.cost P [n] = U

/-- No legal way to get `n` cards within `ε` of uniform takes less than `L` seconds. -/
def AtLeast (cap n : ℕ) (ε : ℚ) (P : Profile) (L : ℚ) : Prop :=
  ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap n r r' → bs.tv n r r' ≤ ε → L ≤ bs.time P n r

/-- Steps that say what a proved script does. -/
theorem Script.Plays.works {cap cap' n t : ℕ} {as : Script (Fin (t + 1))} {ε ε' : ℚ} {P : Profile} {U : ℚ} {steps : Steps} (h : as.Plays cap n 0 0)
    (close : as.tv n 0 0 ≤ ε) (hn : 0 < n) (hε : ε ≤ ε') (said : as.say [0] = steps.expand) (ends : as.seats [0] = [0])
    (ok : steps.Ok cap' [n] [n]) (cost : steps.cost P [n] = U) : steps.Works cap' n ε' P U :=
  ⟨ok, by rw [h.steps_tv hn said ends]; exact close.trans (by exact_mod_cast hε), cost⟩

lemma Script.Legal.mono {ι : Type*} [DecidableEq ι] {cap cap' : ℕ} (hc : cap ≤ cap') {as : Script ι} {D : ι → List (Option ℕ)} (h : as.Legal cap D) :
    as.Legal cap' D := by
  induction as generalizing D with
  | nil => trivial
  | cons a as ih =>
    refine ⟨?_, ih h.2⟩
    have := h.1
    cases a with
    | riffle i => exact ⟨this.1, this.2.trans hc⟩
    | _ => exact this

/-- `L` seconds are needed at `ρ` a pass and `h` a cut with its stack, whatever the number of cuts. -/
def Enough (low : List (ℕ × ℕ × ℕ)) (ρ h L : ℚ) (most : ℕ) : Prop :=
  0 ≤ ρ ∧ 0 ≤ h ∧ L ≤ h * most ∧ ∀ C < most, ∃ x ∈ low, x.1 = 0 ∧ x.2.1 * C < x.2.2 ∨
    L ≤ ρ * ((x.2.2 - x.2.1 * C + x.1 - 1) / x.1 : ℕ) + h * C

instance (low : List (ℕ × ℕ × ℕ)) (ρ h L : ℚ) (most : ℕ) : Decidable (Enough low ρ h L most) := inferInstanceAs (Decidable (_ ∧ _))

lemma Enough.le {low : List (ℕ × ℕ × ℕ)} {ρ h L : ℚ} {most A C : ℕ} (e : Enough low ρ h L most) (needs : ∀ x ∈ low, x.2.2 ≤ x.1 * A + x.2.1 * C) :
    L ≤ ρ * A + h * C := by
  obtain ⟨ρ0, h0, big, each⟩ := e
  by_cases c : C < most
  · obtain ⟨x, hx, e⟩ := each C c
    have n := needs x hx
    obtain ⟨z, l⟩ | l := e
    · rw [z] at n; omega
    · refine l.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) ρ0) _)
      obtain z | z := Nat.eq_zero_or_pos x.1
      · simp [z]
      · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul z).mpr ?_)
        rw [Nat.succ_mul, mul_comm A]; omega
  · have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ).mpr (not_lt.mp c)) h0
    have := mul_nonneg ρ0 (Nat.cast_nonneg (α := ℚ) A)
    linarith

namespace Entry.Good

variable {e : Entry} (g : e.Good)
include g

/-- **Printed steps work** if they are those of the entry. -/
theorem works {cap : ℕ} {ε : ℚ} {P : Profile} {U : ℚ} {steps : Steps} (hn : 0 < e.cards) (hε : e.ε ≤ ε)
    (said : e.plan.say [0] = steps.expand) (ends : e.plan.seats [0] = [0]) (ok : steps.Ok cap [e.cards] [e.cards])
    (cost : steps.cost P [e.cards] = U) : steps.Works cap e.cards ε P U :=
  g.plays.works g.close hn hε said ends ok cost

/-- **Nothing is faster**, at constant prices. -/
theorem fastest {cap : ℕ} {ε ρ x y c L : ℚ} (most : ℕ) (hn : 0 < e.cards) (hc : cap ≤ e.cap) (hε : ε ≤ e.ε) (c0 : 0 ≤ c) (enough : Enough e.low ρ (x + y) L most) :
    AtLeast cap e.cards ε (constant ρ x y c) L := fun ι _ _ bs r r' play tv => by
  have play : bs.Plays e.cap e.cards r r' := ⟨play.legal.mono hc, play.ends⟩
  exact play.time_constant_ge hn c0 (enough.le (g.needs ι bs r r' play (tv.trans (by exact_mod_cast hε))).1)

/-- The same at the prices by size. -/
theorem fastest_sized {cap : ℕ} {ε L t : ℚ} (hc : cap ≤ e.cap) (hε : ε ≤ e.ε) (ht : e.sized = some t) (hL : L ≤ t) :
    AtLeast cap e.cards ε sizeDependent L := fun ι _ _ bs r r' play tv =>
  hL.trans ((g.needs ι bs r r' ⟨play.legal.mono hc, play.ends⟩ (tv.trans (by exact_mod_cast hε))).2 t ht)

end Entry.Good

end Shufflemath.HumanTime
