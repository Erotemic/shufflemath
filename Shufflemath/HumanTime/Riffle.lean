module

public import Shufflemath.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# One riffle as a word, and what it does to adjacent pairs

A forward GSR riffle of a pile `l` of `s` cards is `riffle w l` (`Definitions.lean`) for a uniform
word `w` of `s` coins: letter `k` says which half the `k`-th output card comes
from.  `coin s F` is the expectation of `F w`.

`src w h` is the input place of the card dealt at output place `h`: a permutation for every
word.  `Survive.lean` has what a riffle does to neighbours.
-/

namespace Shufflemath.HumanTime

variable {α : Type*}

/-! ### Fair coins -/

/-- Expectation of `F w` over `s` fair coins. -/
noncomputable def coin : ℕ → (List Bool → ℝ) → ℝ
  | 0, F => F []
  | s + 1, F => (coin s (fun w => F (false :: w)) + coin s (fun w => F (true :: w))) / 2

lemma coin_add (s : ℕ) (F G : List Bool → ℝ) :
    coin s (fun w => F w + G w) = coin s F + coin s G := by
  induction s generalizing F G with
  | zero => rfl
  | succ s ih => simp only [coin, ih]; ring

lemma coin_mul (s : ℕ) (c : ℝ) (F : List Bool → ℝ) :
    coin s (fun w => c * F w) = c * coin s F := by
  induction s generalizing F with
  | zero => rfl
  | succ s ih => simp only [coin, ih]; ring

lemma coin_const (s : ℕ) (c : ℝ) : coin s (fun _ => c) = c := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [coin, ih]; ring

lemma coin_sum {ι : Type*} (t : Finset ι) (s : ℕ) (F : ι → List Bool → ℝ) :
    coin s (fun w => ∑ i ∈ t, F i w) = ∑ i ∈ t, coin s (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using coin_const s 0
  | insert a t ha ih => simp only [Finset.sum_insert ha, coin_add, ih]

lemma coin_mono {s : ℕ} {F G : List Bool → ℝ} (h : ∀ w, w.length = s → F w ≤ G w) :
    coin s F ≤ coin s G := by
  induction s generalizing F G with
  | zero => exact h [] rfl
  | succ s ih =>
    have h0 := ih (F := fun w => F (false :: w)) (G := fun w => G (false :: w))
      fun w hw => h _ (by simp [hw])
    have h1 := ih (F := fun w => F (true :: w)) (G := fun w => G (true :: w))
      fun w hw => h _ (by simp [hw])
    simp only [coin]; linarith

lemma coin_congr {s : ℕ} {F G : List Bool → ℝ} (h : ∀ w, w.length = s → F w = G w) :
    coin s F = coin s G :=
  le_antisymm (coin_mono fun w hw => (h w hw).le) (coin_mono fun w hw => (h w hw).ge)

/-- The expectation is the average over all words. -/
lemma coin_eq_sum {s : ℕ} (F : List Bool → ℝ) :
    coin s F = (∑ w : Fin s → Bool, F (List.ofFn w)) / 2 ^ s := by
  induction s generalizing F with
  | zero => simp [coin]
  | succ s ih =>
    rw [coin, ih, ih, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, pow_succ]
    ring

/-! ### Riffling a pile -/

lemma merge_perm (w : List Bool) (x y : List α) (hx : x.length = w.count false)
    (hy : y.length = w.count true) : (merge w x y).Perm (x ++ y) := by
  induction w generalizing x y with
  | nil => simp_all [merge]
  | cons b w ih =>
    cases b
    · obtain _ | ⟨a, x⟩ := x
      · simp at hx
      · exact (ih x y (by simpa using hx) (by simpa using hy)).cons a
    · obtain _ | ⟨a, y⟩ := y
      · simp at hy
      · refine ((ih x y (by simpa using hx) (by simpa using hy)).cons a).trans ?_
        exact List.perm_middle.symm

lemma count_false_add_true (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

lemma riffle_perm {w : List Bool} {l : List α} (h : w.length = l.length) :
    (riffle w l).Perm l := by
  have := count_false_add_true w
  simpa [riffle] using merge_perm w (l.take (w.count false)) (l.drop (w.count false))
    (by simp; omega) (by simp; omega)

@[simp] lemma length_riffle {w : List Bool} {l : List α} (h : w.length = l.length) :
    (riffle w l).length = l.length := (riffle_perm h).length_eq

lemma merge_getElem? (u v : List Bool) (b : Bool) (x y : List α)
    (hx : x.length = (u ++ b :: v).count false) (hy : y.length = (u ++ b :: v).count true) :
    (merge (u ++ b :: v) x y)[u.length]? =
      if b then y[u.count true]? else x[u.count false]? := by
  induction u generalizing x y with
  | nil =>
    cases b
    · obtain _ | ⟨a, x⟩ := x
      · simp at hx
      · simp [merge]
    · obtain _ | ⟨a, y⟩ := y
      · simp at hy
      · simp [merge]
  | cons c u ih =>
    cases c
    · obtain _ | ⟨a, x⟩ := x
      · simp at hx
      · have := ih x y (by simpa using hx) (by simpa using hy)
        cases b <;> simpa [merge] using this
    · obtain _ | ⟨a, y⟩ := y
      · simp at hy
      · have := ih x y (by simpa using hx) (by simpa using hy)
        cases b <;> simpa [merge] using this

/-- Input index of the card that `u ++ b :: v` deals at output index `u.length`. -/
def source (u v : List Bool) (b : Bool) : ℕ :=
  if b then (u ++ b :: v).count false + u.count true else u.count false

lemma riffle_getElem? (u v : List Bool) (b : Bool) (l : List α)
    (h : (u ++ b :: v).length = l.length) :
    (riffle (u ++ b :: v) l)[u.length]? = l[source u v b]? := by
  have hc := count_false_add_true (u ++ b :: v)
  rw [riffle, merge_getElem? _ _ _ _ _ (by simp only [List.length_take]; omega)
    (by simp only [List.length_drop]; omega)]
  cases b
  · simp [source]
  · simp [source, List.getElem?_drop]

/-- Input index of the card that `w` deals at output index `h`. -/
def src (w : List Bool) (h : ℕ) : ℕ :=
  source (w.take h) (w.drop (h + 1)) (w[h]?.getD false)

lemma split_word {w : List Bool} {h : ℕ} (hh : h < w.length) :
    w = w.take h ++ w[h]?.getD false :: w.drop (h + 1) := by
  simp [List.getElem?_eq_getElem hh]

lemma riffle_src {w : List Bool} {l : List α} (hl : w.length = l.length) {h : ℕ}
    (hh : h < w.length) : (riffle w l)[h]? = l[src w h]? := by
  have hw := split_word hh
  have := riffle_getElem? (w.take h) (w.drop (h + 1)) (w[h]?.getD false) l (by rw [← hw, hl])
  rw [← hw] at this
  rwa [List.length_take, Nat.min_eq_left hh.le] at this

/-- For every word, the output positions read the input positions once each. -/
lemma sum_src {m : ℕ} {w : List Bool} (hw : w.length = m) (f : ℕ → ℝ) :
    ∑ h ∈ Finset.range m, f (src w h) = ∑ g ∈ Finset.range m, f g := by
  have hl : w.length = (List.range m).length := by simpa using hw
  have hp := riffle_perm hl
  have hin : ∀ h < m, src w h < m := by
    intro h hh
    by_contra hc
    have h1 := riffle_src hl (hw ▸ hh)
    rw [List.getElem?_eq_none (l := List.range m) (by simpa using hc),
      List.getElem?_eq_none_iff, length_riffle hl, List.length_range] at h1
    omega
  have he : riffle w (List.range m) = (List.range m).map (src w) := by
    apply List.ext_getElem?
    intro h
    by_cases hh : h < m
    · rw [riffle_src hl (hw ▸ hh)]
      simp [List.getElem?_range hh, List.getElem?_range (hin h hh)]
    · rw [List.getElem?_eq_none, List.getElem?_eq_none] <;> simp [length_riffle hl] <;> omega
  have := ((he ▸ hp).map f).sum_eq
  simpa [Finset.sum, Finset.range, Multiset.range, List.map_map, Function.comp_def] using this

/-! ### Adjacent pairs -/

/-- Positions `g`, `g + 1` hold some card `x` and its original successor `x + 1`. -/
def Adj (l : List ℕ) (g : ℕ) : Prop := ∃ x, l[g]? = some x ∧ l[g + 1]? = some (x + 1)

/-- Double letter `h`. -/
def dup (h : ℕ) (w : List Bool) : List Bool := w.take (h + 1) ++ w.drop h

end Shufflemath.HumanTime
