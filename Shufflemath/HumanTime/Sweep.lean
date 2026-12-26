module

public import Shufflemath.HumanTime.ByDegree

@[expose] public section

/-!
# A sweep of overlapping windows

Shuffle the cards in places `i b, ..., (i + 2) b - 1` for `i = 0, ..., m - 1`: windows of two blocks, each sharing a block with the next.
Every order is a product of `m (m + 1) / 2` moves inside windows (`word_all`), and what a move inside a window changes of a statistic is
bounded by what the sweep loses of it.  So a sweep shrinks the mean square of a statistic of mean 0 by `1 - 1 / R` at least, with
`R = m ^ 3 (m + 1) ^ 2` (`sweep_contract`).  There is no condition on the size of the deck.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ}

/-! ### Averages over windows -/

/-- `P` averages over moves in `W`, as far as is needed here. -/
structure Averages (P : (Perm (Fin N) → ℝ) → Perm (Fin N) → ℝ) (W : Set (Perm (Fin N))) : Prop where
  still : ∀ f, ∀ w ∈ W, ∀ σ, P f (σ * w) = P f σ
  split : ∀ f, size (P f) ^ 2 + size (fun σ => f σ - P f σ) ^ 2 = size f ^ 2
  mean : ∀ f, avg (P f) = avg f

lemma size_tri {α : Type*} [Fintype α] {f g h : α → ℝ} (e : ∀ x, h x = f x + g x) : size h ≤ size f + size g := by
  refine size_le (add_nonneg (size_nonneg _) (size_nonneg _)) ?_
  have := (abs_le.mp (avg_mul_le f g)).2
  have x : (avg fun x => h x ^ 2) = (avg fun x => f x ^ 2) + 2 * (avg fun x => f x * g x) + avg fun x => g x ^ 2 := by
    rw [← avg_mul, ← avg_add, ← avg_add]; exact congrArg avg (funext fun x => by rw [e]; ring)
  rw [x, ← size_sq, ← size_sq]; nlinarith

/-- The windows of `l`, the first one first. -/
def sweeps {κ : Type*} (P : κ → (Perm (Fin N) → ℝ) → Perm (Fin N) → ℝ) (f : Perm (Fin N) → ℝ) : List κ → Perm (Fin N) → ℝ
  | [] => f
  | i :: l => P i (sweeps P f l)

variable {κ : Type*} {P : κ → (Perm (Fin N) → ℝ) → Perm (Fin N) → ℝ} {W : κ → Set (Perm (Fin N))}

section

variable (hP : ∀ i, Averages (P i) (W i))
include hP

lemma avg_sweeps (f : Perm (Fin N) → ℝ) (l : List κ) : avg (sweeps P f l) = avg f := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ((hP i).mean _).trans ih

lemma sweeps_le (f : Perm (Fin N) → ℝ) (l : List κ) : size (sweeps P f l) ^ 2 ≤ size f ^ 2 := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => have := (hP i).split (sweeps P f l); rw [sweeps]; nlinarith [sq_nonneg (size fun σ => sweeps P f l σ - P i (sweeps P f l) σ)]

/-- What a sweep moves a statistic by, against what it loses. -/
lemma sweeps_far (f : Perm (Fin N) → ℝ) (l : List κ) :
    size (fun σ => f σ - sweeps P f l σ) ^ 2 ≤ l.length * (size f ^ 2 - size (sweeps P f l) ^ 2) := by
  induction l with
  | nil => simp [sweeps, size, avg]
  | cons i l ih =>
    have s := (hP i).split (sweeps P f l)
    have t := size_tri (f := fun σ => f σ - sweeps P f l σ) (g := fun σ => sweeps P f l σ - P i (sweeps P f l) σ)
      (h := fun σ => f σ - P i (sweeps P f l) σ) fun σ => by ring
    have d := sweeps_le hP f l
    rw [sweeps, List.length_cons]
    push_cast
    set a := size fun σ => f σ - sweeps P f l σ
    set b := size fun σ => sweeps P f l σ - P i (sweeps P f l) σ
    set D := size f ^ 2 - size (sweeps P f l) ^ 2
    have D0 : 0 ≤ D := by linarith
    have e : size f ^ 2 - size (P i (sweeps P f l)) ^ 2 = D + b ^ 2 := by simp only [D]; linarith
    rw [e]
    have c0 : 0 ≤ size fun σ => f σ - P i (sweeps P f l) σ := size_nonneg _
    have a0 : 0 ≤ a := size_nonneg _
    have b0 : 0 ≤ b := size_nonneg _
    refine (pow_le_pow_left₀ c0 t 2).trans ?_
    -- (a + b)² ≤ (n + 1) (D + b²) from a² ≤ n D
    have n0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have key : 2 * a * b ≤ D + l.length * b ^ 2 := by
      have h1 : (2 * a * b) ^ 2 ≤ (D + l.length * b ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (D - l.length * b ^ 2), mul_le_mul_of_nonneg_right ih (sq_nonneg b)]
      exact le_of_sq_le_sq h1 (by positivity)
    nlinarith

/-- A move inside a window. -/
lemma move_far (f : Perm (Fin N) → ℝ) (l : List κ) {i : κ} (hi : i ∈ l) {w : Perm (Fin N)} (hw : w ∈ W i) :
    size (fun σ => f (σ * w) - f σ) ≤ 2 * √(l.length * (size f ^ 2 - size (sweeps P f l) ^ 2)) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    by_cases h : i ∈ l
    · refine (ih h).trans ?_
      have a := (hP j).split (sweeps P f l)
      have b := sq_nonneg (size fun σ => sweeps P f l σ - P j (sweeps P f l) σ)
      have c := sweeps_le hP f l
      change _ ≤ 2 * √(_ * (_ - size (P j (sweeps P f l)) ^ 2))
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul ?_ (by linarith) (by linarith) (Nat.cast_nonneg _))) zero_le_two
      simp
    · obtain rfl : i = j := by simpa [h] using hi
      have far := Real.le_sqrt_of_sq_le (sweeps_far hP f (i :: l))
      set g := sweeps P f (i :: l) with hg
      have t := size_tri (f := fun σ => f (σ * w) - g (σ * w)) (g := fun σ => -(f σ - g σ)) (h := fun σ => f (σ * w) - f σ)
        fun σ => by have : g (σ * w) = g σ := (hP i).still _ w hw σ
                    rw [this]; ring
      have a := size_turn (fun σ => f σ - g σ) w
      have b : size (fun σ => -(f σ - g σ)) = size fun σ => f σ - g σ := by
        unfold size; exact congrArg (fun x => √(avg x)) (funext fun σ => by ring)
      rw [a, b] at t
      linarith

end

/-- Products of `n` moves inside the windows of `l`. -/
inductive Word (W : κ → Set (Perm (Fin N))) (l : List κ) : ℕ → Perm (Fin N) → Prop
  | one : Word W l 0 1
  | cons {n π} (i : κ) (hi : i ∈ l) (w : Perm (Fin N)) (hw : w ∈ W i) (h : Word W l n π) : Word W l (n + 1) (w * π)

/-- **A sweep contracts** if every order is a product of `n` moves. -/
theorem sweeps_contract (hP : ∀ i, Averages (P i) (W i)) {l : List κ} {n : ℕ} (hn : 0 < n) (hl : l ≠ [])
    (all : ∀ π, ∃ m ≤ n, Word W l m π) {f : Perm (Fin N) → ℝ} (h0 : avg f = 0) :
    size (sweeps P f l) ^ 2 ≤ (1 - 1 / (4 * n ^ 2 * l.length : ℕ)) * size f ^ 2 := by
  set s := √(l.length * (size f ^ 2 - size (sweeps P f l) ^ 2)) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have word : ∀ {m π}, Word W l m π → size (fun σ => f (σ * π) - f σ) ≤ m * (2 * s) := by
    intro m π h
    induction h with
    | one => simp [size, avg]
    | @cons m π i hi w hw _ ih =>
      have t := size_tri (f := fun σ => f (σ * w * π) - f (σ * w)) (g := fun σ => f (σ * w) - f σ)
        (h := fun σ => f (σ * (w * π)) - f σ) fun σ => by rw [mul_assoc]; ring
      have a := size_turn (fun σ => f (σ * π) - f σ) w
      rw [a] at t
      have := move_far hP f l hi hw
      push_cast; linarith
  have bound : size f ≤ n * (2 * s) := by
    refine size_le (by positivity) ?_
    have each : ∀ σ, f σ ^ 2 ≤ avg fun π => (f (σ * π) - f σ) ^ 2 := fun σ => by
      have a : (avg fun π => f (σ * π)) = 0 := (avg_equiv (Equiv.mulLeft σ) f).trans h0
      have b : (avg fun π => (f (σ * π) - f σ) ^ 2) = (avg fun π => f (σ * π) ^ 2) + f σ ^ 2 := by
        have e : ∀ π, (f (σ * π) - f σ) ^ 2 = f (σ * π) ^ 2 + (-2 * f σ * f (σ * π) + f σ ^ 2) := fun π => by ring
        simp only [e]
        rw [avg_add, avg_add, avg_mul, a, avg_same]; ring
      rw [b]; linarith [mean_sq_nonneg fun π => f (σ * π)]
    refine (avg_le_avg each).trans ?_
    rw [avg_comm]
    refine (avg_le_avg fun π => ?_).trans (avg_same _).le
    obtain ⟨m, hm, h⟩ := all π
    rw [← size_sq]
    refine pow_le_pow_left₀ (size_nonneg _) ((word h).trans ?_) 2
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    gcongr
  have L0 : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_of_ne_nil hl
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d := sweeps_le hP f l
  have sq : s ^ 2 = l.length * (size f ^ 2 - size (sweeps P f l) ^ 2) := Real.sq_sqrt (mul_nonneg L0.le (by linarith))
  have b2 := pow_le_pow_left₀ (size_nonneg f) bound 2
  have : size f ^ 2 ≤ 4 * n ^ 2 * l.length * (size f ^ 2 - size (sweeps P f l) ^ 2) := by
    calc _ ≤ _ := b2
      _ = 4 * n ^ 2 * s ^ 2 := by ring
      _ = _ := by rw [sq]; ring
  push_cast
  rw [sub_mul, one_mul, le_sub_comm, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

/-! ### Every order is a product of moves inside windows -/

/-- Moves inside window `i`. -/
def inWindow (N b i : ℕ) : Set (Perm (Fin N)) := {w | ∀ x : Fin N, ¬(i * b ≤ (x : ℕ) ∧ (x : ℕ) < (i + 2) * b) → w x = x}

/-- A permutation with given values on some places. -/
lemma exists_extend {S : Finset (Fin N)} {f : Fin N → Fin N} (h : Set.InjOn f S) : ∃ g : Perm (Fin N), ∀ x ∈ S, g x = f x := by
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin N) (t := (univ : Finset (Fin N))) (by simp) (s := S) (f := f)
    (subset_univ _) h
  exact ⟨g.trans (Equiv.subtypeUnivEquiv fun x => mem_univ x), fun x hx => hg x hx⟩

/-- Push the cards that belong in block `k` from block `j` on to block `j + 1`; the last push puts them in order. -/
lemma push_block {b k j : ℕ} (hj : j < k) {π : Perm (Fin N)} (fix : ∀ x : Fin N, (k + 1) * b ≤ (x : ℕ) → π x = x)
    (up : ∀ x : Fin N, k * b ≤ (x : ℕ) → j * b ≤ (π x : ℕ)) :
    ∃ w ∈ inWindow N b j, (∀ x : Fin N, (k + 1) * b ≤ (x : ℕ) → (w * π) x = x) ∧
      (∀ x : Fin N, k * b ≤ (x : ℕ) → (j + 1) * b ≤ ((w * π) x : ℕ)) ∧
      (j + 1 = k → ∀ x : Fin N, k * b ≤ (x : ℕ) → (w * π) x = x) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, k = j + 1 + d := ⟨k - (j + 1), by omega⟩
  have e1 : (j + 1 + d) * b = j * b + b + d * b := by ring
  have e2 : (j + 1 + d + 1) * b = j * b + 2 * b + d * b := by ring
  have e3 : (j + 2) * b = j * b + 2 * b := by ring
  have e4 : (j + 1) * b = j * b + b := by ring
  rw [e2] at fix ⊢
  rw [e1] at up ⊢
  -- cards to move, and where
  let S : Finset (Fin N) := {y | ¬(j * b ≤ (y : ℕ) ∧ (y : ℕ) < (j + 2) * b) ∨ j * b + b + d * b ≤ (π⁻¹ y : ℕ)}
  let f : Fin N → Fin N := fun y => if j * b ≤ (y : ℕ) ∧ (y : ℕ) < (j + 2) * b then ⟨(π⁻¹ y : ℕ) - d * b, by have := (π⁻¹ y).isLt; omega⟩ else y
  have low : ∀ y : Fin N, (y : ℕ) < (j + 2) * b → (π⁻¹ y : ℕ) < j * b + 2 * b + d * b := fun y hy => by
    by_contra h
    have := fix (π⁻¹ y) (by omega)
    rw [show π (π⁻¹ y) = y from π.apply_symm_apply y] at this
    have := congrArg Fin.val this
    omega
  have inj : Set.InjOn f S := fun y hy z hz h => by
    have hy : _ ∨ _ := (mem_filter.mp hy).2
    have hz : _ ∨ _ := (mem_filter.mp hz).2
    have ly := low y
    have lz := low z
    simp only [f] at h
    split_ifs at h with a c c
    · have hy := hy.resolve_left (not_not.mpr a)
      have hz := hz.resolve_left (not_not.mpr c)
      have h := congrArg Fin.val h
      simp only at h
      exact π⁻¹.injective (Fin.ext (by omega))
    · have hy := hy.resolve_left (not_not.mpr a)
      have ly := ly a.2
      have h := congrArg Fin.val h
      simp only at h
      omega
    · have hz := hz.resolve_left (not_not.mpr c)
      have lz := lz c.2
      have h := congrArg Fin.val h
      simp only at h
      omega
    · exact h
  obtain ⟨w, hw⟩ := exists_extend inj
  have out : w ∈ inWindow N b j := fun x hx => by
    rw [hw x (mem_filter.mpr ⟨mem_univ _, .inl hx⟩)]; exact ite_eq_right hx
  have move : ∀ x : Fin N, j * b + b + d * b ≤ (x : ℕ) → (π x : ℕ) < (j + 2) * b → (w (π x) : ℕ) = x - d * b := fun x hx h => by
    have a : j * b ≤ (π x : ℕ) ∧ (π x : ℕ) < (j + 2) * b := ⟨up x hx, h⟩
    rw [hw (π x) (mem_filter.mpr ⟨mem_univ _, .inr (by rwa [show π⁻¹ (π x) = x from π.symm_apply_apply x])⟩)]
    simp only [f, ite_eq_left a, show π⁻¹ (π x) = x from π.symm_apply_apply x]
  have stay : ∀ x : Fin N, ¬(π x : ℕ) < (j + 2) * b → w (π x) = π x := fun x h => out _ fun a => h a.2
  refine ⟨w, out, fun x hx => ?_, fun x hx => ?_, fun last x hx => ?_⟩
  · rw [Perm.mul_apply, fix x hx]; exact out _ (by omega)
  · rw [Perm.mul_apply]
    by_cases h : (π x : ℕ) < (j + 2) * b
    · rw [move x hx h]; omega
    · rw [stay x h]; omega
  · have d0 : d = 0 := by omega
    subst d0
    rw [Perm.mul_apply]
    by_cases h : (π x : ℕ) < (j + 2) * b
    · exact Fin.ext (by rw [move x hx h]; omega)
    · rw [stay x h]
      by_contra ne
      by_cases c : j * b + 2 * b + 0 * b ≤ (x : ℕ)
      · exact ne (fix x c)
      · have := fix (π x) (by omega)
        exact ne (π.injective this)

lemma Word.undo {W : κ → Set (Perm (Fin N))} {l : List κ} {n : ℕ} {i : κ} {w π : Perm (Fin N)} (inv : ∀ i, ∀ w ∈ W i, w⁻¹ ∈ W i)
    (hi : i ∈ l) (hw : w ∈ W i) (h : Word W l n (w * π)) : Word W l (n + 1) π := by
  have := Word.cons i hi w⁻¹ (inv i w hw) h
  rwa [inv_mul_cancel_left] at this

lemma inWindow_inv {b i : ℕ} {w : Perm (Fin N)} (h : w ∈ inWindow N b i) : w⁻¹ ∈ inWindow N b i := fun x hx => by
  rw [Perm.inv_eq_iff_eq, h x hx]

/-- All orders of the first `k + 1` blocks. -/
lemma word_first {b m : ℕ} {k : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) {π : Perm (Fin N)} (fix : ∀ x : Fin N, (k + 1) * b ≤ (x : ℕ) → π x = x) :
    Word (inWindow N b) (List.range m) (∑ i ∈ range k, (i + 1)) π := by
  induction k, hk using Nat.le_induction generalizing π with
  | base =>
    have := Word.cons (W := inWindow N b) (l := List.range m) 0 (List.mem_range.mpr (by omega)) π (fun x hx => fix x (by omega)) .one
    simpa using this
  | succ k hk ih =>
    have go : ∀ c j, j + c = k + 1 → ∀ π : Perm (Fin N), (∀ x : Fin N, (k + 1 + 1) * b ≤ (x : ℕ) → π x = x) →
        (∀ x : Fin N, (k + 1) * b ≤ (x : ℕ) → j * b ≤ (π x : ℕ)) → 0 < c →
        Word (inWindow N b) (List.range m) (∑ i ∈ range k, (i + 1) + c) π := fun c => by
      induction c with
      | zero => intro _ _ _ _ _ h; omega
      | succ c ih' =>
        intro j hj π fix up _
        obtain ⟨w, hw, a, b', last⟩ := push_block (by omega) fix up
        rw [← add_assoc]
        refine Word.undo (fun i w h => inWindow_inv h) (i := j) (List.mem_range.mpr (by omega)) hw ?_
        rcases Nat.eq_zero_or_pos c with rfl | c0
        · exact ih (by omega) (last (by omega))
        · exact ih' (j + 1) (by omega) _ a b' c0
    rw [sum_range_succ]
    exact go (k + 1) 0 (by omega) π fix (fun x _ => by omega) (by omega)

/-- Every order is a product of `m (m + 1) / 2` moves inside windows. -/
theorem word_all {b m : ℕ} (hm : 1 ≤ m) (hN : N ≤ (m + 1) * b) (π : Perm (Fin N)) :
    Word (inWindow N b) (List.range m) (∑ i ∈ range m, (i + 1)) π :=
  word_first hm le_rfl fun x hx => absurd x.isLt (by omega)

end Shufflemath.HumanTime
