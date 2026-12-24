module

public import Shufflemath.HumanTime.Passes

@[expose] public section

/-!
# Errors are damped from both sides

A plan alternates phases `A r` with one fixed bijection `κ`.  Compare it with the plan
whose phases are all `P`, when both keep the uniform law, `A r` is within `e r` of `P`,
and `n + 1` rounds of the ideal plan are within `q n` of uniform.  An error matters only
as far as the ideal rounds after it (`early`) or before it (`late`) let it: `plan_near`.
Behind an ideal round it is enough to bound the error averaged over that round, `e'`.
Nothing here is about cards.
-/

namespace Shufflemath.HumanTime

open Function

variable {α ρ : Type*} [Fintype α]

lemma ex_const (p : Dist α) (z : ℝ) : ex p (fun _ => z) = z := by
  simp [ex, ← Finset.sum_mul, sum_mass]

lemma ex_sub (p : Dist α) (g h : α → ℝ) : ex p g - ex p h = ex p fun x => g x - h x := by
  simp [ex, mul_sub]

lemma abs_ex_le (p : Dist α) {g : α → ℝ} {δ : ℝ} (h : ∀ x, |g x| ≤ δ) : |ex p g| ≤ δ :=
  abs_le.mpr ⟨(ex_const p (-δ)).ge.trans (ex_mono p fun x => (abs_le.mp (h x)).1),
    (ex_mono p fun x => (abs_le.mp (h x)).2).trans (ex_const p δ).le⟩

lemma abs_ex_sub_le (p : Dist α) {g h : α → ℝ} {δ : ℝ} (d : ∀ x, |g x - h x| ≤ δ) :
    |ex p g - ex p h| ≤ δ := by rw [ex_sub]; exact abs_ex_le p d

omit [Fintype α] in
lemma Within.of_near {w δ z : ℝ} {g : α → ℝ} (h : ∀ x, |g x - z| ≤ δ) (hw : 2 * δ ≤ w) :
    Within w g :=
  ⟨z - δ, fun x => by have := abs_le.mp (h x); constructor <;> linarith⟩

omit [Fintype α] in
lemma Within.near {w δ : ℝ} {g h : α → ℝ} (hg : Within w g) (d : ∀ x, |h x - g x| ≤ δ) :
    Within (w + 2 * δ) h := by
  obtain ⟨lo, hg⟩ := hg
  exact ⟨lo - δ, fun x => by have := abs_le.mp (d x); have := hg x; constructor <;> linarith⟩

variable (P : α → Dist α) (κ : α → α) (A : ρ → α → Dist α) (h : α → ℝ)

/-- One ideal phase, then `κ`, then `G`. -/
noncomputable def idealStep (G : α → ℝ) (x : α) : ℝ := ex (P x) fun y => G (κ y)

/-- The plan with phases `l`, each followed by `κ`, read by `h`. -/
noncomputable def plan : List ρ → α → ℝ
  | [] => h
  | r :: l => fun x => ex (A r x) fun y => plan l (κ y)

/-- How far a statistic can still depend on what lies beyond `n` ideal rounds. -/
def reach (q : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => min 1 (2 * q n)

/-- Errors of the phases before the split, damped by the `n` rounds after the split and
those in between; `E` is the total error after the split. -/
def early (q : ℕ → ℚ) (n : ℕ) (E : ℚ) : List ℚ → ℚ
  | [] => 0
  | e :: l => (reach q (l.length + n) + 2 * E) * e + early q n E l

/-- Errors of the phases after `n` rounds, damped by the rounds before them.  The second
error of a phase is the one that counts once a round precedes it. -/
def late (q : ℕ → ℚ) : ℕ → List (ℚ × ℚ) → ℚ
  | _, [] => 0
  | 0, e :: l => e.1 + late q 1 l
  | n + 1, e :: l => reach q (n + 1) * e.2 + late q (n + 2) l

variable {P κ A h} {e e' : ρ → ℚ} {q : ℕ → ℚ}

lemma step_sub (n : ℕ) (g g' : α → ℝ) (x : α) :
    (idealStep P κ)^[n] g x - (idealStep P κ)^[n] g' x =
      (idealStep P κ)^[n] (fun y => g y - g' y) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply']
    simp only [idealStep, ex_sub, ih]

lemma abs_step_le (n : ℕ) {g : α → ℝ} {δ : ℝ} (hg : ∀ x, |g x| ≤ δ) (x : α) :
    |(idealStep P κ)^[n] g x| ≤ δ := by
  induction n generalizing x with
  | zero => exact hg x
  | succ n ih => rw [iterate_succ_apply']; exact abs_ex_le _ fun y => ih (κ y)

section

variable (hA : ∀ r (G : α → ℝ), avg (fun x => ex (A r x) G) = avg G)
  (hP : ∀ G : α → ℝ, avg (fun x => ex (P x) G) = avg G)
  (he : ∀ r (G : α → ℝ) (w : ℝ), Within w G → ∀ x, |ex (A r x) G - ex (P x) G| ≤ w * e r)
  (hq : ∀ n (G : α → ℝ) (w : ℝ), Within w G → ∀ x,
    |(idealStep P κ)^[n + 1] G x - avg G| ≤ w * q n)
  (hh : Within 1 h)

include hh in
lemma plan_within (l : List ρ) : Within 1 (plan κ A h l) := by
  induction l with
  | nil => exact hh
  | cons r l ih => exact (ih.comp κ).ex (A r)

include hh in
lemma step_within_one (n : ℕ) : Within 1 ((idealStep P κ)^[n] h) := by
  induction n with
  | zero => exact hh
  | succ n ih => rw [iterate_succ']; exact (ih.comp κ).ex P

include hq hh in
lemma step_within (n : ℕ) : Within (reach q n : ℚ) ((idealStep P κ)^[n] h) := by
  cases n with
  | zero => simpa [reach] using hh
  | succ n =>
    rw [reach]; push_cast
    rcases min_choice (1 : ℝ) (2 * (q n : ℚ)) with m | m <;> rw [m]
    · exact step_within_one hh _
    · exact .of_near (hq n h 1 hh) (by linarith)

include he hh in
/-- Undamped comparison. -/
lemma plan_sub_le (l : List ρ) (x : α) :
    |plan κ A h l x - (idealStep P κ)^[l.length] h x| ≤ ((l.map e).sum : ℚ) := by
  induction l generalizing x with
  | nil => simp [plan]
  | cons r l ih =>
    rw [List.length_cons, iterate_succ_apply', List.map_cons, List.sum_cons, plan, idealStep]
    have a := abs_ex_sub_le (A r x) fun y => ih (κ y)
    have b := he r _ 1 ((step_within_one (P := P) (κ := κ) hh l.length).comp κ) x
    rw [Rat.cast_add]
    linarith [abs_sub_le (ex (A r x) fun y => plan κ A h l (κ y))
      (ex (A r x) fun y => (idealStep P κ)^[l.length] h (κ y))
      (ex (P x) fun y => (idealStep P κ)^[l.length] h (κ y))]

variable (hκ : Bijective κ) (hPP : ∀ (G : α → ℝ) x, ex (P x) (fun y => ex (P y) G) = ex (P x) G)
  (he' : ∀ r (G : α → ℝ) (w : ℝ), Within w G → ∀ x,
    |idealStep P κ (fun y => ex (A r y) G - ex (P y) G) x| ≤ w * e' r)

include hP hq hκ hPP in
/-- After `n + 1` rounds, a statistic of mean 0 counts for what one round leaves of it. -/
lemma damped {d : α → ℝ} {δ : ℝ} (mean : avg d = 0) (hd : ∀ x, |idealStep P κ d x| ≤ δ)
    (n : ℕ) (x : α) : |(idealStep P κ)^[n + 1] d x| ≤ (reach q (n + 1) : ℚ) * δ := by
  set e := Equiv.ofBijective κ hκ
  set G : α → ℝ := fun y => idealStep P κ d (e.symm y)
  have cut : ∀ F : α → ℝ, avg (fun y => F (κ y)) = avg F := fun F =>
    congrArg (· / _) (Equiv.sum_comp e F)
  have same : idealStep P κ G = idealStep P κ d := by
    funext y
    have back : ∀ z, e.symm (κ z) = z := e.symm_apply_apply
    simp only [G, idealStep, back]
    exact hPP _ y
  have zero : avg G = 0 := by
    have inv : avg G = avg fun y => idealStep P κ d y := by
      rw [← cut]; exact congrArg avg (funext fun y => congrArg (idealStep P κ d) (e.symm_apply_apply y))
    rw [inv, ← mean, ← cut d]; exact hP fun y => d (κ y)
  have a : |(idealStep P κ)^[n + 1] d x| ≤ δ := by
    rw [iterate_succ_apply]; exact abs_step_le n hd x
  have b := hq n G (2 * δ) (.of_near (z := 0) (fun y => by simpa using hd (e.symm y)) le_rfl) x
  rw [zero, sub_zero, iterate_succ_apply, same, ← iterate_succ_apply (idealStep P κ)] at b
  rw [reach]; push_cast
  rcases min_choice (1 : ℝ) (2 * (q n : ℚ)) with m | m <;> rw [m] <;> linarith

include hA hP he hq hh hκ hPP he' in
lemma late_le (l : List ρ) (n : ℕ) (x : α) :
    |(idealStep P κ)^[n] (plan κ A h l) x - (idealStep P κ)^[n + l.length] h x| ≤
      (late q n (l.map fun r => (e r, e' r)) : ℚ) := by
  induction l generalizing n with
  | nil => simp [plan, late]
  | cons r l ih =>
    set G : α → ℝ := fun y => plan κ A h l (κ y)
    have hG : Within 1 G := (plan_within hh l).comp κ
    set d : α → ℝ := fun y => ex (A r y) G - ex (P y) G
    have mean : avg d = 0 := by
      have : avg d = avg (fun x => ex (A r x) G) - avg fun x => ex (P x) G := by
        simp [avg, d, Finset.sum_sub_distrib, sub_div]
      rw [this, hA, hP, sub_self]
    have split := step_sub (P := P) (κ := κ) n (plan κ A h (r :: l))
      (idealStep P κ (plan κ A h l)) x
    have next := ih (n + 1)
    rw [iterate_succ_apply] at next
    have tri := abs_sub_le ((idealStep P κ)^[n] (plan κ A h (r :: l)) x)
      ((idealStep P κ)^[n] (idealStep P κ (plan κ A h l)) x)
      ((idealStep P κ)^[n + 1 + l.length] h x)
    rw [split] at tri
    rw [List.length_cons, List.map_cons, show n + (l.length + 1) = n + 1 + l.length by ring]
    refine tri.trans ?_
    cases n with
    | zero =>
      rw [late]; push_cast
      have one := he r G 1 hG x
      rw [one_mul] at one
      exact add_le_add one next
    | succ n =>
      rw [late]; push_cast
      have small : ∀ y, |idealStep P κ d y| ≤ (e' r : ℚ) := fun y => by
        simpa using he' r G 1 hG y
      exact add_le_add (damped hP hq hκ hPP mean small n x) next

include he hq hh in
lemma early_le (l l' : List ρ) (x : α) :
    |plan κ A h (l ++ l') x - (idealStep P κ)^[l.length] (plan κ A h l') x| ≤
      (early q l'.length (l'.map e).sum (l.map e) : ℚ) := by
  induction l generalizing x with
  | nil => simp [early]
  | cons r l ih =>
    have w : Within ((reach q (l.length + l'.length) + 2 * (l'.map e).sum : ℚ) : ℝ)
        ((idealStep P κ)^[l.length] (plan κ A h l')) := by
      push_cast
      refine (step_within hq hh (l.length + l'.length)).near fun x => ?_
      rw [iterate_add_apply, step_sub]
      exact_mod_cast abs_step_le l.length (plan_sub_le he hh l') x
    have a := abs_ex_sub_le (A r x) fun y => ih (κ y)
    have b := he r _ _ (w.comp κ) x
    rw [List.length_cons, iterate_succ_apply', List.map_cons, early, List.length_map,
      List.cons_append, plan, idealStep]
    push_cast at a b ⊢
    linarith [abs_sub_le (ex (A r x) fun y => plan κ A h (l ++ l') (κ y))
      (ex (A r x) fun y => (idealStep P κ)^[l.length] (plan κ A h l') (κ y))
      (ex (P x) fun y => (idealStep P κ)^[l.length] (plan κ A h l') (κ y))]

include hA hP he hq hh hκ hPP he' in
/-- A plan of `n + 1` phases, split anywhere, is near uniform. -/
theorem plan_near (l l' : List ρ) {n : ℕ} (hn : l.length + l'.length = n + 1) (x : α) :
    |plan κ A h (l ++ l') x - avg h| ≤ ((q n + early q l'.length (l'.map e).sum (l.map e) +
      late q l.length (l'.map fun r => (e r, e' r)) : ℚ) : ℝ) := by
  have a := early_le he hq hh l l' x
  have b := late_le hA hP he hq hh hκ hPP he' l' l.length x
  have c := hq n h 1 hh x
  rw [hn] at b
  rw [abs_le] at a b c ⊢
  push_cast
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

end

lemma avg_mem [Nonempty α] {lo w : ℝ} {g : α → ℝ} (hg : ∀ x, lo ≤ g x ∧ g x ≤ lo + w) :
    lo ≤ avg g ∧ avg g ≤ lo + w := by
  have := abs_le.mp (abs_ex_sub_le (GSR.uniformDist α) (g := g) (h := fun _ => lo + w / 2) (δ := w / 2)
    fun x => abs_le.mpr ⟨by linarith [(hg x).1], by linarith [(hg x).2]⟩)
  rw [ex_uniform, ex_const, ← avg] at this
  constructor <;> linarith

/-- One round tells nothing beyond the window itself. -/
lemma one_step_near [Nonempty α] {w : ℝ} {G : α → ℝ} (hG : Within w G) (x : α) :
    |idealStep P κ G x - avg G| ≤ w := by
  obtain ⟨lo, h⟩ := hG
  have a := avg_mem h
  have b : lo ≤ idealStep P κ G x ∧ idealStep P κ G x ≤ lo + w :=
    ⟨(ex_const (P x) _).ge.trans (ex_mono _ fun y => (h _).1),
      (ex_mono _ fun y => (h _).2).trans (ex_const (P x) _).le⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Shufflemath.HumanTime
