module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# One riffle as a word, and what it does to adjacent pairs

A forward GSR riffle of a pile `l` of `s` cards is `riffle w l` for a uniform
word `w` of `s` coins: letter `k` says which half the `k`-th output card comes
from.  `coin s F` is the expectation of `F w`.

Key fact (`adj_riffle_dup`): doubling letter `h` of a word on `m` letters gives a
word on `m + 1` letters whose output gap `h` holds the input gap `src w h`.  So
the kernel on the `m` gaps of a pile contains `1/2 *` an ordinary riffle of `m`
objects, which is a permutation for every word.  No counting is needed.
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

/-- Jensen for `log`. -/
lemma coin_log_le {s : ℕ} {F : List Bool → ℝ} (h : ∀ w, 0 < F w) :
    0 < coin s F ∧ coin s (fun w => Real.log (F w)) ≤ Real.log (coin s F) := by
  induction s generalizing F with
  | zero => exact ⟨h [], le_rfl⟩
  | succ s ih =>
    obtain ⟨p0, h0⟩ := ih (F := fun w => F (false :: w)) fun w => h _
    obtain ⟨p1, h1⟩ := ih (F := fun w => F (true :: w)) fun w => h _
    simp only [coin]
    set a := coin s fun w => F (false :: w)
    set b := coin s fun w => F (true :: w)
    refine ⟨by positivity, ?_⟩
    have key : Real.log (a * b) ≤ Real.log (((a + b) / 2) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (a - b)])
    rw [Real.log_mul p0.ne' p1.ne', Real.log_pow] at key
    push_cast at key
    linarith

/-! ### Riffling a pile -/

/-- Interleave `x` and `y` as told by `w`. -/
def merge : List Bool → List α → List α → List α
  | false :: w, a :: x, y => a :: merge w x y
  | true :: w, x, b :: y => b :: merge w x y
  | _, _, _ => []

/-- The forward GSR riffle with word `w`: cut off `count false w` cards, merge. -/
def riffle (w : List Bool) (l : List α) : List α :=
  merge w (l.take (w.count false)) (l.drop (w.count false))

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

lemma adj_riffle_dup {w : List Bool} {l : List ℕ} (hl : l.length = w.length + 1) {h : ℕ}
    (hh : h < w.length) : Adj (riffle (dup h w) l) h ↔ Adj l (src w h) := by
  obtain ⟨u, b, v, rfl, rfl⟩ : ∃ u b v, w = u ++ b :: v ∧ u.length = h :=
    ⟨_, _, _, split_word hh, by simp [hh.le]⟩
  have hd : dup u.length (u ++ b :: v) = u ++ b :: b :: v := by
    simp [dup, List.take_append]
  have hs : src (u ++ b :: v) u.length = source u v b := by simp [src]
  have h0 := riffle_getElem? u (b :: v) b l (by simp at hl ⊢; omega)
  have h1 := riffle_getElem? (u ++ [b]) v b l (by simp at hl ⊢; omega)
  have e0 : source u (b :: v) b = source u v b := by
    cases b <;> simp [source]
  have e1 : source (u ++ [b]) v b = source u v b + 1 := by
    cases b <;> simp [source]; omega
  simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]
    at h1
  rw [hd, hs, Adj, Adj, h0, h1, e0, e1]

lemma half_coin_dup_le {m h : ℕ} (hh : h < m) {F : List Bool → ℝ} (hF : ∀ w, 0 ≤ F w) :
    coin m (fun w => F (dup h w)) / 2 ≤ coin (m + 1) F := by
  induction h generalizing m F with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have p : ∀ b c : Bool, 0 ≤ coin m fun w => F (b :: c :: w) := fun b c => by
      simpa [coin_const] using coin_mono (s := m) (F := fun _ => 0) fun w _ => hF (b :: c :: w)
    have := p false true; have := p true false
    simp only [coin, dup, List.take_succ_cons, List.take_zero, List.drop_zero,
      List.singleton_append]
    linarith
  | succ h ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have p := fun b : Bool => ih (m := m) (F := fun w => F (b :: w)) (by omega) fun w => hF _
    have := p false; have := p true
    rw [coin, coin]
    simp only [dup, List.take_succ_cons, List.drop_succ_cons, List.cons_append] at *
    linarith

/-- **A riffle of `m + 1` cards costs at most `m` bits of adjacency.**  If the new
gap values dominate what the old ones send them, the log-potential falls by at
most `m * log 2`. -/
theorem riffle_potential {m : ℕ} {z : ℝ} (hz : 0 ≤ z) {φ φ' : ℕ → ℝ} (h0 : ∀ g, 0 ≤ φ g)
    (h : ∀ g < m, coin m (fun w => φ (src w g)) / 2 ≤ φ' g) :
    ∑ g ∈ Finset.range m, Real.log (1 + z * φ g) ≤
      ∑ g ∈ Finset.range m, Real.log (1 + z * φ' g) + m * Real.log 2 := by
  have step : ∀ g ∈ Finset.range m, coin m (fun w => Real.log (1 + z * φ (src w g))) ≤
      Real.log (1 + z * φ' g) + Real.log 2 := by
    intro g hg
    have pos : ∀ w, 0 < 1 + z * φ (src w g) := fun w => by have := h0 (src w g); positivity
    obtain ⟨p, le⟩ := coin_log_le (s := m) pos
    refine le.trans ?_
    have e : coin m (fun w => 1 + z * φ (src w g)) = 1 + z * coin m fun w => φ (src w g) := by
      rw [coin_add, coin_const, coin_mul]
    have hc : 0 ≤ coin m fun w => φ (src w g) := by
      simpa [coin_const] using coin_mono (s := m) (F := fun _ => 0) fun w _ => h0 (src w g)
    have hm := mul_le_mul_of_nonneg_left (h g (Finset.mem_range.mp hg)) hz
    have q : 0 < 1 + z * φ' g := by nlinarith [mul_nonneg hz hc]
    rw [← Real.log_mul q.ne' two_ne_zero]
    exact Real.log_le_log p (by rw [e]; nlinarith)
  calc ∑ g ∈ Finset.range m, Real.log (1 + z * φ g)
      = coin m fun w => ∑ g ∈ Finset.range m, Real.log (1 + z * φ (src w g)) := by
        rw [← coin_const m (∑ g ∈ Finset.range m, Real.log (1 + z * φ g))]
        exact coin_congr fun w hw => (sum_src hw fun g => Real.log (1 + z * φ g)).symm
    _ ≤ _ := by
        rw [coin_sum]
        refine (Finset.sum_le_sum step).trans ?_
        simp [Finset.sum_add_distrib]

end Shufflemath.HumanTime
