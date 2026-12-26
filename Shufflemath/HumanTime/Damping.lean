module

public import Shufflemath.HumanTime.Passes

@[expose] public section

/-!
# Errors are damped from both sides

A plan alternates phases `A r` with bijections, in the simplest case one bijection `κ` (`plan`), in general
`κ m` when `m` phases are still to come (`plans`).  Compare it with the plan whose phases are all `P`, when both keep the uniform law, `A r` is within `e r` of `P`,
and `n + 1` rounds of the ideal plan are within `q n` of uniform.  An error matters only
as far as the ideal rounds before it and what the rest of the plan can still see let it:
`plan_near`.  Behind an ideal round it is enough to bound the error averaged over that round, `e'`.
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

/-- The same with the route `κ m` in front of the last `m` phases. -/
noncomputable def plans (κ : ℕ → α → α) (A : ρ → α → Dist α) (h : α → ℝ) : List ρ → α → ℝ
  | [] => h
  | r :: l => fun x => ex (A r x) fun y => plans κ A h l (κ l.length y)

/-- `n` ideal rounds in front of the last `m` ones. -/
noncomputable def chain (P : α → Dist α) (κ : ℕ → α → α) (m : ℕ) : ℕ → (α → ℝ) → α → ℝ
  | 0, G => G
  | n + 1, G => idealStep P (κ (m + n)) (chain P κ m n G)

lemma plans_const (l : List ρ) : plans (fun _ => κ) A h l = plan κ A h l := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [plans, plan, ih]

lemma chain_const (m n : ℕ) (G : α → ℝ) : chain P (fun _ => κ) m n G = (idealStep P κ)^[n] G := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain, ih, iterate_succ_apply']

/-- How far a statistic can still depend on what lies beyond `n` ideal rounds. -/
def reach (q : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => min 1 (2 * q n)

/-- What the errors `l` add behind `n` ideal rounds.  Each counts for its size (the second one, once a
round precedes it), times what those rounds leave, times how far the rest of the plan, errors
included, can still tell decks apart. -/
def drift (q : ℕ → ℚ) : ℕ → List (ℚ × ℚ) → ℚ
  | _, [] => 0
  | n, e :: l => (if n = 0 then e.1 else reach q n * e.2) *
      min 1 (reach q l.length + 2 * drift q 0 l) + drift q (n + 1) l

/-- How far the plan with errors `l` can tell decks apart. -/
def sight (q : ℕ → ℚ) (l : List (ℚ × ℚ)) : ℚ := min 1 (reach q l.length + 2 * drift q 0 l)

lemma drift_cons (q : ℕ → ℚ) (n : ℕ) (e : ℚ × ℚ) (l : List (ℚ × ℚ)) : drift q n (e :: l) =
    (if n = 0 then e.1 else reach q n * e.2) * sight q l + drift q (n + 1) l := rfl

/-- Total bound for a plan with phase errors `l`. -/
def planTV (q : ℕ → ℚ) (l : List (ℚ × ℚ)) : ℚ := q (l.length - 1) + drift q 0 l

variable {P κ A h} {e e' : ρ → ℚ} {q : ℕ → ℚ}

lemma step_abs_le {κ : α → α} {g : α → ℝ} {δ : ℝ} (hg : ∀ x, |g x| ≤ δ) (x : α) : |idealStep P κ g x| ≤ δ :=
  abs_ex_le _ fun y => hg (κ y)

section Constant

variable (he : ∀ r (G : α → ℝ) (w : ℝ), Within w G → ∀ x, |ex (A r x) G - ex (P x) G| ≤ w * e r) (hh : Within 1 h)

include hh in
lemma step_within_one (n : ℕ) : Within 1 ((idealStep P κ)^[n] h) := by
  induction n with
  | zero => exact hh
  | succ n ih => rw [iterate_succ']; exact (ih.comp κ).ex P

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

end Constant

variable {κ : ℕ → α → α}

lemma chain_sub (m n : ℕ) (g g' : α → ℝ) (x : α) :
    chain P κ m n g x - chain P κ m n g' x = chain P κ m n (fun y => g y - g' y) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [chain, idealStep, ex_sub, ih]

lemma chain_front (m n : ℕ) (G : α → ℝ) :
    chain P κ m (n + 1) G = chain P κ (m + 1) n (idealStep P (κ m) G) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain, ih, chain, show m + (n + 1) = m + 1 + n by ring]

lemma abs_chain_le (m n : ℕ) {g : α → ℝ} {δ : ℝ} (hg : ∀ x, |g x| ≤ δ) (x : α) : |chain P κ m n g x| ≤ δ := by
  induction n generalizing x with
  | zero => exact hg x
  | succ n ih => exact step_abs_le ih x

section

variable (hA : ∀ r (G : α → ℝ), avg (fun x => ex (A r x) G) = avg G)
  (hP : ∀ G : α → ℝ, avg (fun x => ex (P x) G) = avg G)
  (hq : ∀ m n (G : α → ℝ) (w : ℝ), Within w G → ∀ x, |chain P κ m (n + 1) G x - avg G| ≤ w * q n)
  (hh : Within 1 h)

include hh in
lemma plans_within (l : List ρ) : Within 1 (plans κ A h l) := by
  induction l with
  | nil => exact hh
  | cons r l ih => exact (ih.comp _).ex (A r)

include hh in
lemma chain_within_one (m n : ℕ) : Within 1 (chain P κ m n h) := by
  induction n with
  | zero => exact hh
  | succ n ih => exact (ih.comp _).ex P

include hq hh in
lemma chain_within (m n : ℕ) : Within (reach q n : ℚ) (chain P κ m n h) := by
  cases n with
  | zero => simpa [reach, chain] using hh
  | succ n =>
    rw [reach]; push_cast
    rcases min_choice (1 : ℝ) (2 * (q n : ℚ)) with c | c <;> rw [c]
    · exact chain_within_one hh _ _
    · exact .of_near (hq m n h 1 hh) (by linarith)

variable (hκ : ∀ m, Bijective (κ m)) (hPP : ∀ (G : α → ℝ) x, ex (P x) (fun y => ex (P y) G) = ex (P x) G)

include hP hq hκ hPP in
/-- After `n + 1` rounds, a statistic of mean 0 counts for what one round leaves of it. -/
lemma damped {d : α → ℝ} {δ : ℝ} (mean : avg d = 0) (m : ℕ) (hd : ∀ x, |idealStep P (κ m) d x| ≤ δ)
    (n : ℕ) (x : α) : |chain P κ m (n + 1) d x| ≤ (reach q (n + 1) : ℚ) * δ := by
  set e := Equiv.ofBijective (κ m) (hκ m)
  set G : α → ℝ := fun y => idealStep P (κ m) d (e.symm y)
  have cut : ∀ F : α → ℝ, avg (fun y => F (κ m y)) = avg F := fun F =>
    congrArg (· / _) (Equiv.sum_comp e F)
  have back : ∀ z, e.symm (κ m z) = z := e.symm_apply_apply
  have same : idealStep P (κ m) G = idealStep P (κ m) d := by
    funext y
    simp only [G, idealStep, back]
    exact hPP _ y
  have zero : avg G = 0 := by
    have inv : avg G = avg fun y => idealStep P (κ m) d y := by
      rw [← cut]; exact congrArg avg (funext fun y => congrArg (idealStep P (κ m) d) (back y))
    rw [inv, ← mean, ← cut d]; exact hP fun y => d (κ m y)
  have a : |chain P κ m (n + 1) d x| ≤ δ := by
    rw [chain_front]; exact abs_chain_le _ n hd x
  have b := hq m n G (2 * δ) (.of_near (z := 0) (fun y => by simpa using hd (e.symm y)) le_rfl) x
  rw [zero, sub_zero, chain_front, same, ← chain_front] at b
  rw [reach]; push_cast
  rcases min_choice (1 : ℝ) (2 * (q n : ℚ)) with c | c <;> rw [c] <;> linarith

include hA hP hq hh hκ hPP in
lemma drift_le (l : List ρ)
    (he : ∀ r ∈ l, ∀ (G : α → ℝ) (w : ℝ), Within w G → ∀ x, |ex (A r x) G - ex (P x) G| ≤ w * e r)
    (he' : ∀ m, ∀ r ∈ l, ∀ (G : α → ℝ) (w : ℝ), Within w G → ∀ x,
      |idealStep P (κ m) (fun y => ex (A r y) G - ex (P y) G) x| ≤ w * e' r) (n : ℕ) (x : α) :
    |chain P κ l.length n (plans κ A h l) x - chain P κ 0 (n + l.length) h x| ≤
      (drift q n (l.map fun r => (e r, e' r)) : ℚ) := by
  induction l generalizing n x with
  | nil => simp [plans, drift]
  | cons r l ih =>
    have ih := ih (fun r h => he r (.tail _ h)) fun m r h => he' m r (.tail _ h)
    set L := l.map fun r => (e r, e' r)
    set G : α → ℝ := fun y => plans κ A h l (κ l.length y)
    have hG : Within (sight q L : ℚ) G := by
      refine Within.comp ?_ _
      rw [sight]; push_cast
      rcases min_choice (1 : ℝ) (reach q L.length + 2 * drift q 0 L : ℚ) with m | m <;>
        push_cast at m <;> rw [m]
      · exact plans_within hh l
      · rw [List.length_map]
        exact (chain_within hq hh 0 l.length).near fun x => by simpa [chain] using ih 0 x
    set d : α → ℝ := fun y => ex (A r y) G - ex (P y) G
    have mean : avg d = 0 := by
      have : avg d = avg (fun x => ex (A r x) G) - avg fun x => ex (P x) G := by
        simp [avg, d, Finset.sum_sub_distrib, sub_div]
      rw [this, hA, hP, sub_self]
    have split := chain_sub (P := P) (κ := κ) (l.length + 1) n (plans κ A h (r :: l))
      (idealStep P (κ l.length) (plans κ A h l)) x
    have next := ih (n + 1) x
    rw [chain_front] at next
    have tri := abs_sub_le (chain P κ (l.length + 1) n (plans κ A h (r :: l)) x)
      (chain P κ (l.length + 1) n (idealStep P (κ l.length) (plans κ A h l)) x)
      (chain P κ 0 (n + 1 + l.length) h x)
    rw [split] at tri
    rw [List.length_cons, List.map_cons, show n + (l.length + 1) = n + 1 + l.length by ring, drift_cons]
    refine tri.trans ?_
    push_cast
    refine add_le_add ?_ next
    cases n with
    | zero => exact (he r (.head _) G _ hG x).trans (mul_comm _ _).le
    | succ n =>
      refine (damped hP hq hκ hPP mean _ (he' _ r (.head _) G _ hG) n x).trans (le_of_eq ?_)
      rw [ite_eq_right n.succ_ne_zero]; push_cast; ring

include hA hP hq hh hκ hPP in
/-- A plan is near uniform. -/
theorem plans_near (r : ρ) (l : List ρ)
    (he : ∀ y ∈ r :: l, ∀ (G : α → ℝ) (w : ℝ), Within w G → ∀ x, |ex (A y x) G - ex (P x) G| ≤ w * e y)
    (he' : ∀ m, ∀ y ∈ r :: l, ∀ (G : α → ℝ) (w : ℝ), Within w G → ∀ x,
      |idealStep P (κ m) (fun z => ex (A y z) G - ex (P z) G) x| ≤ w * e' y) (x : α) :
    |plans κ A h (r :: l) x - avg h| ≤ (planTV q ((r :: l).map fun r => (e r, e' r)) : ℚ) := by
  have b := drift_le hA hP hq hh hκ hPP (r :: l) he he' 0 x
  have c := hq 0 l.length h 1 hh x
  rw [zero_add, List.length_cons] at b
  rw [abs_le] at b c ⊢
  rw [planTV, List.length_map, List.length_cons, Nat.add_sub_cancel]
  push_cast
  simp only [chain] at b c
  constructor <;> linarith [b.1, b.2, c.1, c.2]

end

/-- The same for one route. -/
theorem plan_near {κ : α → α} (hA : ∀ r (G : α → ℝ), avg (fun x => ex (A r x) G) = avg G)
    (hP : ∀ G : α → ℝ, avg (fun x => ex (P x) G) = avg G)
    (hq : ∀ n (G : α → ℝ) (w : ℝ), Within w G → ∀ x, |(idealStep P κ)^[n + 1] G x - avg G| ≤ w * q n)
    (hh : Within 1 h) (hκ : Bijective κ) (hPP : ∀ (G : α → ℝ) x, ex (P x) (fun y => ex (P y) G) = ex (P x) G)
    (r : ρ) (l : List ρ)
    (he : ∀ y ∈ r :: l, ∀ (G : α → ℝ) (w : ℝ), Within w G → ∀ x, |ex (A y x) G - ex (P x) G| ≤ w * e y)
    (he' : ∀ y ∈ r :: l, ∀ (G : α → ℝ) (w : ℝ), Within w G → ∀ x,
      |idealStep P κ (fun z => ex (A y z) G - ex (P z) G) x| ≤ w * e' y) (x : α) :
    |plan κ A h (r :: l) x - avg h| ≤ (planTV q ((r :: l).map fun r => (e r, e' r)) : ℚ) := by
  rw [← plans_const]
  exact plans_near (κ := fun _ => κ) hA hP (fun m n G w hG x => by rw [chain_const]; exact hq n G w hG x) hh
    (fun _ => hκ) hPP r l he (fun _ => he') x

lemma avg_mem [Nonempty α] {lo w : ℝ} {g : α → ℝ} (hg : ∀ x, lo ≤ g x ∧ g x ≤ lo + w) :
    lo ≤ avg g ∧ avg g ≤ lo + w := by
  have := abs_le.mp (abs_ex_sub_le (GSR.uniformDist α) (g := g) (h := fun _ => lo + w / 2) (δ := w / 2)
    fun x => abs_le.mpr ⟨by linarith [(hg x).1], by linarith [(hg x).2]⟩)
  rw [ex_uniform, ex_const, ← avg] at this
  constructor <;> linarith

/-- One round tells nothing beyond the window itself. -/
lemma one_step_near [Nonempty α] {κ : α → α} {w : ℝ} {G : α → ℝ} (hG : Within w G) (x : α) :
    |idealStep P κ G x - avg G| ≤ w := by
  obtain ⟨lo, h⟩ := hG
  have a := avg_mem h
  have b : lo ≤ idealStep P κ G x ∧ idealStep P κ G x ≤ lo + w :=
    ⟨(ex_const (P x) _).ge.trans (ex_mono _ fun y => (h _).1),
      (ex_mono _ fun y => (h _).2).trans (ex_const (P x) _).le⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Shufflemath.HumanTime
