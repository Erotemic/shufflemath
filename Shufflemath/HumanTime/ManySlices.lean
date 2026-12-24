module

public import Shufflemath.HumanTime.Rounds

@[expose] public section

/-!
# Riffle errors behind a route, for any number of slices

Behind an ideal phase and a route every pile consists of slices of uniform order, one for each
pile the cards come from (`d`).  By `slices_near` the first-order error of the riffles
then counts only by its deviation at the junctions.  `sum_var` gives the variance of any
weighted sum of signs of pairs, `kept_var` that of the junctions, and `sliced_phase` the
error of a whole phase.
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

/-! ### Variance of sums of signs -/

section Signs

variable {s : ℕ}

/-- `1` on the diagonal. -/
def one' (x y : Fin s) : ℝ := if x = y then 1 else 0

lemma corr_sg {x y u v : Fin s} (xy : x ≠ y) (uv : u ≠ v) :
    avg (fun p : Perm (Fin s) => sg p x y * sg p u v) =
      1 / 3 * (one' x u + one' y v - one' x v - one' y u + one' x u * one' y v -
        one' x v * one' y u) := by
  by_cases h : u = y ∨ v = x
  · have uy : v ≠ y := by rcases h with rfl | rfl; exacts [uv.symm, xy]
    have vx : u ≠ x := by rcases h with rfl | rfl; exacts [xy.symm, uv]
    have e : ∀ p : Perm (Fin s), sg p x y * sg p u v = -(sg p x y * sg p v u) := fun p => by
      rw [sg_swap p uv.symm]; ring
    simp only [e, avg_neg]
    rw [corr_image xy uy vx uv.symm]
    simp only [one', Prod.mk.injEq, vx.symm, uy.symm, ite_false, eq_comm (a := x), eq_comm (a := y)]
    by_cases a : v = x <;> by_cases b : u = y <;> simp [a, b]
    norm_num
  · push Not at h
    rw [corr_image xy h.1 h.2 uv]
    simp only [one', Prod.mk.injEq, h.1.symm, h.2.symm, ite_false, eq_comm (a := x), eq_comm (a := y)]
    by_cases a : u = x <;> by_cases b : v = y <;> simp [a, b]

/-- Variance of a weighted sum of signs. -/
theorem sum_var {m : Fin s → Fin s → ℝ} (m0 : ∀ x, m x x = 0) :
    avg (fun p : Perm (Fin s) => (∑ x, ∑ y, m x y * sg p x y) * ∑ x, ∑ y, m x y * sg p x y) =
      1 / 3 * (∑ x, (∑ y, m x y - ∑ y, m y x) ^ 2 + ∑ x, ∑ y, (m x y ^ 2 - m x y * m y x)) := by
  have expand : avg (fun p : Perm (Fin s) =>
      (∑ x, ∑ y, m x y * sg p x y) * ∑ x, ∑ y, m x y * sg p x y) =
      ∑ x, ∑ y, ∑ u, ∑ v, m x y * m u v * avg fun p : Perm (Fin s) => sg p x y * sg p u v := by
    simp only [← avg_mul, sum_mul, mul_sum, ← avg_fintype_sum]
    congr 1; funext p
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ =>
      sum_congr rfl fun v _ => by ring
  have each : ∀ x y u v, m x y * m u v * avg (fun p : Perm (Fin s) => sg p x y * sg p u v) =
      1 / 3 * (m x y * m u v * one' x u + m x y * m u v * one' y v - m x y * m u v * one' x v -
        m x y * m u v * one' y u + m x y * m u v * one' x u * one' y v -
        m x y * m u v * one' x v * one' y u) := by
    intro x y u v
    by_cases xy : x = y
    · subst xy; simp [m0]
    by_cases uv : u = v
    · subst uv; simp [m0]
    rw [corr_sg xy uv]; ring
  rw [expand]
  simp only [each, ← mul_sum]
  congr 1
  simp only [sum_add_distrib, sum_sub_distrib]
  have t1 : ∑ x, ∑ y, ∑ u, ∑ v, m x y * m u v * one' x u = ∑ x, (∑ y, m x y) * ∑ v, m x v := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single x (fun u _ h => by simp [one', h.symm]) (by simp), mul_sum]
    simp [one']
  have t2 : ∑ x, ∑ y, ∑ u, ∑ v, m x y * m u v * one' y v = ∑ y, (∑ x, m x y) * ∑ u, m u y := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single y (fun v _ h => by simp [one', h.symm]) (by simp)]
    simp [one']
  have t3 : ∑ x, ∑ y, ∑ u, ∑ v, m x y * m u v * one' x v = ∑ x, (∑ y, m x y) * ∑ u, m u x := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single x (fun v _ h => by simp [one', h.symm]) (by simp)]
    simp [one']
  have t4 : ∑ x, ∑ y, ∑ u, ∑ v, m x y * m u v * one' y u = ∑ y, (∑ x, m x y) * ∑ v, m y v := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single y (fun u _ h => by simp [one', h.symm]) (by simp), mul_sum]
    simp [one']
  have t5 : ∑ x, ∑ y, ∑ u, ∑ v, m x y * m u v * one' x u * one' y v = ∑ x, ∑ y, m x y ^ 2 := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sum_eq_single x (fun u _ h => by simp [one', h.symm]) (by simp),
      sum_eq_single y (fun v _ h => by simp [one', h.symm]) (by simp)]
    simp [one', sq]
  have t6 : ∑ x, ∑ y, ∑ u, ∑ v, m x y * m u v * one' x v * one' y u =
      ∑ x, ∑ y, m x y * m y x := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sum_eq_single y (fun u _ h => by simp [one', h.symm]) (by simp),
      sum_eq_single x (fun v _ h => by simp [one', h.symm]) (by simp)]
    simp [one']
  rw [t1, t2, t3, t4, t5, t6]
  have sq' : ∑ x, (∑ y, m x y - ∑ y, m y x) ^ 2 = ∑ x, (∑ y, m x y) * ∑ v, m x v +
      ∑ x, (∑ y, m y x) * ∑ y, m y x - ∑ x, (∑ y, m x y) * ∑ u, m u x -
      ∑ x, (∑ y, m y x) * ∑ y, m x y := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [sq']; ring

/-! ### Junctions -/

variable {C : Type*} [Fintype C] [DecidableEq C] (d : Fin s → C)

/-- Reorderings inside the slices. -/
def inside : Subgroup (Perm (Fin s)) where
  carrier := {π | ∀ x, d (π x) = d x}
  mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
  one_mem' := fun _ => rfl
  inv_mem' := fun {a} ha x => by
    have := ha (a⁻¹ x)
    rwa [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, eq_comm] at this

/-- Cards in slice `c`. -/
def width (c : C) : ℕ := #(univ.filter fun x => d x = c)

/-- Junctions of `c` with `c'` below it, per pair of cards. -/
def joint (c c' : C) : ℚ := (∑ i : Fin (s - 1),
  if d ⟨i, by omega⟩ = c ∧ d ⟨i + 1, by omega⟩ = c' ∧ c ≠ c' then 1 else 0) / (width d c * width d c')

/-- Variance of the junctions. -/
def junctionVar : ℚ := 1 / 3 * (∑ c, width d c * (∑ c', (joint d c c' - joint d c' c) * width d c') ^ 2 +
  ∑ c, ∑ c', width d c * width d c' * (joint d c c' ^ 2 - joint d c c' * joint d c' c))

/-- Number of places where `c` is followed by `c' ≠ c`. -/
def meets (c c' : C) : ℕ := #(univ.filter fun i : Fin (s - 1) =>
  d ⟨i, by omega⟩ = c ∧ d ⟨i + 1, by omega⟩ = c' ∧ c ≠ c')

/-- `junctionVar`, from the places where slices meet. -/
def meetVar : ℚ := 1 / 3 * (
  ∑ c, ((#(univ.filter fun i : Fin (s - 1) => d ⟨i, by omega⟩ = c ∧ c ≠ d ⟨i + 1, by omega⟩) : ℚ) -
    #(univ.filter fun i : Fin (s - 1) => d ⟨i + 1, by omega⟩ = c ∧ d ⟨i, by omega⟩ ≠ c)) ^ 2 / width d c +
  ∑ i : Fin (s - 1), if d ⟨i, by omega⟩ = d ⟨i + 1, by omega⟩ then 0 else
    ((meets d (d ⟨i, by omega⟩) (d ⟨i + 1, by omega⟩) : ℚ) -
      meets d (d ⟨i + 1, by omega⟩) (d ⟨i, by omega⟩)) /
      (width d (d ⟨i, by omega⟩) * width d (d ⟨i + 1, by omega⟩)))

theorem junctionVar_eq : junctionVar d = meetVar d := by
  have j : ∀ c c', joint d c c' = meets d c c' / (width d c * width d c') := fun c c' => by
    rw [joint, meets, sum_boole]
  have w0 : ∀ x, (width d (d x) : ℚ) ≠ 0 := fun x => by
    exact_mod_cast (card_pos.mpr ⟨x, by simp⟩).ne'
  have m0 : ∀ c c', (width d c : ℚ) = 0 ∨ (width d c' : ℚ) = 0 → (meets d c c' : ℚ) = 0 := by
    intro c c' h
    rw [Nat.cast_eq_zero, meets, card_eq_zero, filter_eq_empty_iff]
    rintro i - ⟨a, b, -⟩
    rcases h with h | h
    · exact w0 _ (a ▸ h)
    · exact w0 _ (b ▸ h)
  have sum1 : ∀ c, (∑ c', meets d c c' : ℕ) =
      #(univ.filter fun i : Fin (s - 1) => d ⟨i, by omega⟩ = c ∧ c ≠ d ⟨i + 1, by omega⟩) := by
    intro c
    rw [card_eq_sum_card_fiberwise (f := fun i : Fin (s - 1) => d ⟨i + 1, by omega⟩) (t := univ)
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun c' _ => ?_
    rw [meets, filter_filter]
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a, b, n⟩; exact ⟨⟨a, b ▸ n⟩, b⟩
    · rintro ⟨⟨a, n⟩, b⟩; exact ⟨a, b, b ▸ n⟩
  have sum2 : ∀ c, (∑ c', meets d c' c : ℕ) =
      #(univ.filter fun i : Fin (s - 1) => d ⟨i + 1, by omega⟩ = c ∧ d ⟨i, by omega⟩ ≠ c) := by
    intro c
    rw [card_eq_sum_card_fiberwise (f := fun i : Fin (s - 1) => d ⟨i, by omega⟩) (t := univ)
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun c' _ => ?_
    rw [meets, filter_filter]
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a, b, n⟩; exact ⟨⟨b, a ▸ n⟩, a⟩
    · rintro ⟨⟨a, n⟩, b⟩; exact ⟨b, a, b ▸ n⟩
  rw [junctionVar, meetVar]
  congr 2
  · refine sum_congr rfl fun c _ => ?_
    rw [← sum1, ← sum2]
    push_cast
    by_cases h : (width d c : ℚ) = 0
    · rw [h]; simp
    have : ∀ c', (joint d c c' - joint d c' c) * width d c' =
        ((meets d c c' : ℚ) - meets d c' c) / width d c := by
      intro c'
      rw [j, j]
      by_cases h' : (width d c' : ℚ) = 0
      · rw [m0 c c' (.inr h'), m0 c' c (.inl h'), h']; simp
      · field_simp
    simp only [this, ← sum_div, sum_sub_distrib]
    field_simp
  · have each : ∀ c c', (width d c * width d c' : ℚ) * (joint d c c' ^ 2 - joint d c c' * joint d c' c) =
        ∑ i : Fin (s - 1), if d ⟨i, by omega⟩ = c ∧ d ⟨i + 1, by omega⟩ = c' ∧ c ≠ c' then
          ((meets d c c' : ℚ) - meets d c' c) / (width d c * width d c') else 0 := by
      intro c c'
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      change _ = (meets d c c' : ℚ) * _
      rw [j, j]
      by_cases h : (width d c : ℚ) = 0
      · rw [h]; simp
      by_cases h' : (width d c' : ℚ) = 0
      · rw [h']; simp
      field_simp
    simp only [each]
    rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (d ⟨i, by omega⟩) (fun c _ h => sum_eq_zero fun c' _ => by simp [Ne.symm h]) (by simp),
      sum_eq_single (d ⟨i + 1, by omega⟩) (fun c _ h => by simp [Ne.symm h]) (by simp)]
    by_cases h : d ⟨i, by omega⟩ = d ⟨i + 1, by omega⟩ <;> simp [h]
variable {d}

omit [Fintype C] [DecidableEq C] in
lemma swap_inside {x y : Fin s} (h : d x = d y) : swap x y ∈ inside d := fun z => by
  by_cases zx : z = x
  · subst zx; rw [swap_apply_left]; exact h.symm
  by_cases zy : z = y
  · subst zy; rw [swap_apply_right]; exact h
  · rw [swap_apply_of_ne_of_ne zx zy]

lemma sum_class (F : C → ℝ) : ∑ x, F (d x) = ∑ c, width d c * F c := by
  rw [← sum_fiberwise_of_maps_to (g := d) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]; rfl

omit [Fintype C] in
/-- Two places in different slices are, after reordering, any two places of these slices. -/
lemma avg_inside [Fintype (inside d)] {i j : Fin s} (h : d i ≠ d j) (g : Fin s → Fin s → ℝ) :
    avg (fun w : inside d => g ((w : Perm (Fin s)) i) ((w : Perm (Fin s)) j)) =
      ∑ x, ∑ y, if d i = d x ∧ d j = d y then g x y / (width d (d i) * width d (d j)) else 0 := by
  let A : Fin s → Fin s → ℝ := fun x y =>
    avg fun w : inside d => g ((w : Perm (Fin s)) x) ((w : Perm (Fin s)) y)
  have move : ∀ x y, d i = d x → d j = d y → A x y = A i j := by
    intro x y hx hy
    have ne : ∀ {a b}, d a = d i → d b = d j → a ≠ b := fun ha hb e => h (by rw [← ha, ← hb, e])
    let v : inside d := ⟨swap i x, swap_inside hx⟩ * ⟨swap j y, swap_inside hy⟩
    have vi : (v : Perm (Fin s)) i = x := by
      change swap i x (swap j y i) = x
      rw [swap_apply_of_ne_of_ne (ne rfl rfl) (ne rfl hy.symm), swap_apply_left]
    have vj : (v : Perm (Fin s)) j = y := by
      change swap i x (swap j y j) = y
      rw [swap_apply_left, swap_apply_of_ne_of_ne (ne rfl hy.symm).symm (ne hx.symm hy.symm).symm]
    have := avg_equiv (Equiv.mulRight v) fun w : inside d =>
      g ((w : Perm (Fin s)) i) ((w : Perm (Fin s)) j)
    simp only [Equiv.coe_mulRight, Subgroup.coe_mul, Perm.mul_apply, vi, vj] at this
    exact this
  have n0 : ∀ i, (width d (d i) : ℝ) ≠ 0 := fun i =>
    Nat.cast_ne_zero.mpr (card_pos.mpr ⟨i, by simp⟩).ne'
  have cnt : ∀ (i : Fin s) (z : ℝ), (∑ x, if d i = d x then z else 0) = width d (d i) * z := by
    intro i z
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp only [width, eq_comm (a := d i)]
  have both : (∑ x, ∑ y, if d i = d x ∧ d j = d y then A x y else 0) =
      width d (d i) * (width d (d j) * A i j) := by
    rw [← cnt]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : d i = d x
    · rw [ite_eq_left hx, ← cnt]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : d j = d y
      · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left hy, move x y hx hy]
      · rw [ite_eq_right fun h => hy h.2, ite_eq_right hy]
    · rw [ite_eq_right hx]
      exact sum_eq_zero fun y _ => ite_eq_right fun h => hx h.1
  have same : (∑ x, ∑ y, if d i = d x ∧ d j = d y then A x y else 0) =
      ∑ x, ∑ y, if d i = d x ∧ d j = d y then g x y else 0 := by
    have : ∀ x y, (if d i = d x ∧ d j = d y then A x y else 0) = avg fun w : inside d =>
        if d i = d x ∧ d j = d y then g ((w : Perm (Fin s)) x) ((w : Perm (Fin s)) y) else 0 := by
      intro x y; split_ifs
      · rfl
      · exact (avg_same _).symm
    simp only [this, ← avg_fintype_sum]
    refine (congrArg avg (funext fun w => ?_)).trans (avg_same _)
    refine Eq.trans ?_ (Equiv.sum_comp (w : Perm (Fin s)) fun x =>
      ∑ y, if d i = d x ∧ d j = d y then g x y else 0)
    refine sum_congr rfl fun x _ => ?_
    refine Eq.trans ?_ (Equiv.sum_comp (w : Perm (Fin s)) fun y =>
      if d i = d ((w : Perm (Fin s)) x) ∧ d j = d y then g ((w : Perm (Fin s)) x) y else 0)
    exact sum_congr rfl fun y _ => by simp only [w.2 x, w.2 y]
  have div : (∑ x, ∑ y, if d i = d x ∧ d j = d y then g x y / (width d (d i) * width d (d j)) else 0) =
      (∑ x, ∑ y, if d i = d x ∧ d j = d y then g x y else 0) / (width d (d i) * width d (d j)) := by
    simp only [sum_div]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [div, ← same, both]
  change A i j = _
  have := n0 i; have := n0 j
  field_simp

theorem kept_var [Fintype (inside d)] :
    avg (fun p => keptOver (inside d) p * keptOver (inside d) p) = (junctionVar d : ℝ) := by
  have form : ∀ p, keptOver (inside d) p = ∑ x, ∑ y, (joint d (d x) (d y) : ℝ) * sg p x y := by
    intro p
    have : keptOver (inside d) p =
        avg fun w : inside d => kept (p * (w : Perm (Fin s))) := by unfold keptOver; congr!
    simp only [this, kept]
    rw [avg_fintype_sum]
    have each : ∀ i : Fin (s - 1), avg (fun w : inside d => sg (p * (w : Perm (Fin s)))
        ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = ∑ x, ∑ y,
        (if d ⟨i, by omega⟩ = d x ∧ d ⟨i + 1, by omega⟩ = d y ∧ d x ≠ d y then (1 : ℝ) else 0) /
          (width d (d x) * width d (d y)) * sg p x y := by
      intro i
      by_cases h : d ⟨i, by omega⟩ = d ⟨i + 1, by omega⟩
      · rw [avg_sg_eq_zero _ (by simp) (swap_inside h) p]
        refine (sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_).symm
        rw [ite_eq_right fun c => c.2.2 (by rw [← c.1, ← c.2.1, h])]; simp
      · refine (avg_inside h fun x y => sg p x y).trans
          (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
        by_cases c : d ⟨i, by omega⟩ = d x ∧ d ⟨i + 1, by omega⟩ = d y
        · rw [ite_eq_left c, ite_eq_left ⟨c.1, c.2, by rw [← c.1, ← c.2]; exact h⟩, c.1, c.2]; ring
        · rw [ite_eq_right c, ite_eq_right fun e => c ⟨e.1, e.2.1⟩]; simp
    rw [sum_congr rfl fun i _ => each i, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, ← sum_div, joint]
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, apply_ite (Rat.cast (K := ℝ)),
      Rat.cast_one, Rat.cast_zero]
  simp only [form]
  rw [sum_var fun x => by simp [joint], junctionVar]
  push_cast
  congr 1
  have a : ∀ x : Fin s, (∑ y, (joint d (d x) (d y) : ℝ) - ∑ y, (joint d (d y) (d x) : ℝ)) =
      ∑ c', ((joint d (d x) c' : ℝ) - joint d c' (d x)) * width d c' := by
    intro x
    rw [← sum_sub_distrib, sum_class fun c => (joint d (d x) c : ℝ) - joint d c (d x)]
    exact sum_congr rfl fun c _ => mul_comm _ _
  simp only [a]
  rw [sum_class fun c => (∑ c', ((joint d c c' : ℝ) - joint d c' c) * width d c') ^ 2]
  congr 1
  have b : ∀ x : Fin s, (∑ y, ((joint d (d x) (d y) : ℝ) ^ 2 - joint d (d x) (d y) * joint d (d y) (d x))) =
      ∑ c', width d c' * ((joint d (d x) c' : ℝ) ^ 2 - joint d (d x) c' * joint d c' (d x)) :=
    fun x => sum_class fun c => (joint d (d x) c : ℝ) ^ 2 - joint d (d x) c * joint d c (d x)
  simp only [b]
  rw [sum_class fun c => ∑ c', width d c' * ((joint d c c' : ℝ) ^ 2 - joint d c c' * joint d c' c)]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun c' _ => by ring

end Signs

/-! ### A phase behind a round -/

section Phase

variable {N p : ℕ} {n : Fin p → ℕ} (hs : ∑ i, n i = N) {u : Fin N → Fin p}
  (hu : ∀ v j, u (posn hs v j) = v) (K : Deck N)

/-- The pile the card at place `j` of pile `v` comes from. -/
def origin (u : Fin N → Fin p) (v : Fin p) (j : Fin (n v)) : Fin p := u (K (posn hs v j))

lemma ex_add (P : Dist (Deck N)) (f g : Deck N → ℝ) :
    ex P (fun y => f y + g y) = ex P f + ex P g := by
  simp [ex, mul_add, sum_add_distrib]

include hu in
/-- An ideal phase and the route hide the order inside every slice. -/
lemma behind_round (v : Fin p) [Fintype (inside (origin hs K u v))] {f : Deck N → ℝ} {δ : ℝ}
    (h : ∀ σ, |avg fun x : inside (origin hs K u v) => f (σ * embedOneDeck N p n hs v x)| ≤ δ)
    (σ : Deck N) : |ex (ideal hs σ) fun y => f (y * K)| ≤ δ := by
  have hide : ∀ ρ ∈ keeps u, ∀ F : Deck N → ℝ,
      ex (ideal hs σ) (fun y => F (y * ρ)) = ex (ideal hs σ) F := by
    intro ρ hρ F
    simp only [ideal_eq hs hu, mean_apply, mul_inv_rev, inv_inv]
    congr 1
    rw [sum_keeps_inv fun π => F (σ * π * ρ), sum_keeps_inv fun π => F (σ * π)]
    simp only [mul_assoc]
    exact sum_keeps_mul hρ fun π => F (σ * π)
  have conj : ∀ x : inside (origin hs K u v), K * embedOneDeck N p n hs v x * K⁻¹ ∈ keeps u := by
    intro x
    refine mem_keeps.mpr fun z => ?_
    rw [Perm.mul_apply, Perm.mul_apply]
    have hz : z = K (K⁻¹ z) := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    obtain ⟨w, j, e⟩ := exists_posn hs (K⁻¹ z)
    rw [e]
    by_cases hw : w = v
    · subst hw
      rw [embed_same]
      refine (x.2 j).trans ?_
      rw [origin, ← e, ← hz]
    · rw [embed_other hs hw, ← e, ← hz]
  have e : ex (ideal hs σ) (fun y => f (y * K)) = ex (ideal hs σ) fun y =>
      avg fun x : inside (origin hs K u v) => f (y * K * embedOneDeck N p n hs v x) := by
    have swap : ex (ideal hs σ) (fun y => avg fun x : inside (origin hs K u v) =>
        f (y * K * embedOneDeck N p n hs v x)) = avg fun x : inside (origin hs K u v) =>
          ex (ideal hs σ) fun y => f (y * K * embedOneDeck N p n hs v x) := by
      simp only [ex, ← avg_mul, avg_fintype_sum]
    rw [swap]
    refine ((congrArg avg (funext fun x => ?_)).trans (avg_same _)).symm
    rw [← hide _ (conj x) fun y => f (y * K)]
    congr 1; funext y
    simp [mul_assoc]
  rw [e]
  exact abs_ex_le _ fun y => h _

/-- `M` does not touch pile `v`. -/
def Spares (M : FiniteKernel (Deck N) (Deck N)) (v : Fin p) : Prop :=
  ∀ y q (F : Deck N → ℝ), ex (M (y * embedOneDeck N p n hs v q)) F =
    ex (M y) fun z => F (z * embedOneDeck N p n hs v q)

lemma passes_spare {w v : Fin p} (h : w ≠ v) (r : ℕ) : Spares hs (pilePasses hs w r) v := by
  intro y q F
  rw [pilePasses, ex_map, pilePasses, ex_map]
  congr 1; funext q'
  change F (y * _ * _) = F (y * _ * _)
  rw [mul_assoc, mul_assoc, embed_commute hs h]

/-- The error of the riffles of pile `v` alone, averaged over its slices. -/
lemma pile_sliced (v : Fin p) (hv : 0 < n v) (W : Subgroup (Perm (Fin (n v)))) [Fintype W] {q : ℚ}
    (q0 : 0 < q) (var : avg (fun p => keptOver W p * keptOver W p) ≤ (q : ℝ) ^ 2) (r : ℕ)
    {G : Deck N → ℝ} {w : ℝ} (hG : Within w G) (σ : Deck N) :
    |avg fun x : W => (ex (pilePasses hs v r (σ * embedOneDeck N p n hs v x)) G -
      ex (pileIdealKernel N p n hs v (σ * embedOneDeck N p n hs v x)) G)| ≤
      w * (slicedTV (n v) q r : ℚ) := by
  have move : ∀ (x : W) q, (embedOneDeck N p n hs v q).trans (σ * embedOneDeck N p n hs v x) =
      (embedOneDeck N p n hs v (x * q)).trans σ := fun x q => by
    rw [embedOneDeck_mul]; rfl
  have := slices_near hv W q0 var r (hG.comp fun q => (embedOneDeck N p n hs v q).trans σ)
  simp only [pilePasses, ex_map, ex_ideal, move]
  have e : ∀ x : W, avg (fun q => G ((embedOneDeck N p n hs v (x * q)).trans σ)) =
      avg fun q => G ((embedOneDeck N p n hs v q).trans σ) := fun x =>
    avg_mul_left _ fun q => G ((embedOneDeck N p n hs v q).trans σ)
  simpa only [e] using this

include hu in
lemma sliced_sweep (hn : ∀ v, 0 < n v) {q : ℚ} (q0 : 0 < q)
    (var : ∀ v, junctionVar (origin hs K u v) ≤ q ^ 2) (r : Fin p → ℕ) {G : Deck N → ℝ} {w : ℝ}
    (hG : Within w G) (vs : List (Fin p)) (nd : vs.Nodup) (M : FiniteKernel (Deck N) (Deck N))
    (hM : ∀ v ∈ vs, Spares hs M v) (σ : Deck N) :
    |ex (ideal hs σ) fun y => ex (M (y * K)) fun z =>
      ex (sweep (fun v => pilePasses hs v (r v)) vs z) G - ex (sweep (pileIdealKernel N p n hs) vs z) G| ≤
      w * ((vs.map fun v => slicedTV (n v) q (r v)).sum : ℚ) := by
  classical
  induction vs generalizing M with
  | nil => simp [sweep, ex_const]
  | cons v vs ih =>
    obtain ⟨hv, nd⟩ := List.nodup_cons.mp nd
    set G' : Deck N → ℝ := fun z => ex (sweep (pileIdealKernel N p n hs) vs z) G
    have hG' : Within w G' := hG.ex _
    set D : Deck N → ℝ := fun z => ex (sweep (fun v => pilePasses hs v (r v)) vs z) G - G' z
    set B : Deck N → ℝ := fun z => ex (pilePasses hs v (r v) z) G' - ex (pileIdealKernel N p n hs v z) G'
    have split : ∀ z, ex (sweep (fun v => pilePasses hs v (r v)) (v :: vs) z) G -
        ex (sweep (pileIdealKernel N p n hs) (v :: vs) z) G =
        ex (pilePasses hs v (r v) z) D + B z := fun z => by
      rw [sweep, sweep, ex_comp, ex_comp, ← ex_sub]
      simp only [B, G']
      ring
    simp only [split, ex_add]
    have one := ih nd (FiniteKernel.comp M (pilePasses hs v (r v))) (fun x hx y q F => by
      rw [ex_comp, ex_comp, hM x (.tail _ hx)]
      congr 1; funext z
      exact passes_spare hs (ne_of_mem_of_not_mem hx hv).symm (r v) z q F)
    simp only [ex_comp] at one
    let := Fintype.ofFinite (inside (origin hs K u v))
    have two := behind_round hs hu K v (f := fun y => ex (M y) B) (δ := w * (slicedTV (n v) q (r v) : ℚ))
      (fun σ => by
        have swap : (avg fun x : inside (origin hs K u v) => ex (M (σ * embedOneDeck N p n hs v x)) B) =
            ex (M σ) fun z => avg fun x : inside (origin hs K u v) => B (z * embedOneDeck N p n hs v x) := by
          rw [show (fun x : inside (origin hs K u v) => ex (M (σ * embedOneDeck N p n hs v x)) B) =
            fun x : inside (origin hs K u v) => ex (M σ) fun z => B (z * embedOneDeck N p n hs v x)
            from funext fun x => hM v (.head _) σ x B]
          simp only [ex, ← avg_mul, avg_fintype_sum]
        rw [swap]
        exact abs_ex_le _ fun z => pile_sliced hs v (hn v) _ q0
          (by rw [kept_var]; exact_mod_cast var v) (r v) hG' z) σ
    rw [List.map_cons, List.sum_cons]
    push_cast at one two ⊢
    refine (abs_add_le _ _).trans ?_
    linarith

/-- Errors of one phase behind a round, added up. -/
def slicedSum (n : Fin p → ℕ) (q : ℚ) (r : Fin p → ℕ) : ℚ :=
  ((List.finRange p).map fun v => slicedTV (n v) q (r v)).sum

include hu in
/-- The error of a phase behind an ideal round. -/
theorem sliced_phase (hn : ∀ v, 0 < n v) {q : ℚ} (q0 : 0 < q)
    (var : ∀ v, junctionVar (origin hs K u v) ≤ q ^ 2) :
    Behind hs K (slicedSum n q) := by
  intro r G w hG σ
  have := sliced_sweep hs hu K hn q0 var r hG (List.finRange p) (List.nodup_finRange p)
    FiniteKernel.identity (fun v _ y q F => by
      change ex (Dist.pointMass _) _ = ex (Dist.pointMass _) _
      rw [ex_pointMass, ex_pointMass]; rfl) σ
  refine le_trans (le_of_eq (congrArg abs (congrArg (ex _) (funext fun y => ?_)))) this
  exact (ex_pointMass (y * K) fun z => ex (phases hs r z) G - ex (ideal hs z) G).symm

end Phase

end Shufflemath.HumanTime
