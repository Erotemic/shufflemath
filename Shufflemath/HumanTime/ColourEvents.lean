module

public import Shufflemath.HumanTime.FewCuts
public import Shufflemath.HumanTime.Colours

@[expose] public section

/-!
# What two colours show about a uniform deck

Colour the cards with two colours, both in use.  Some events that hold for sure after a few cuts fail for more than a third of all decks:

* the numbers of `true` cards in the first `p` and in the first `q` places are given, where the middle `p ≤ n / 2 ≤ q` part holds about half the
  deck at most (`few_counts`),
* a place never has a colour that about half the cards have (`many_place`),
* half the places have at most one card of such a colour (`many_few`).

The first rests on `top_flow`: exchanging a `false` card of the first `p` places with a `true` one behind them.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {n : ℕ}

/-- Cards of one colour. -/
def hue (n : ℕ) (b : ℕ → Bool) (v : Bool) : ℕ := #((range n).filter fun c => b c = v)

/-- Both colours occur. -/
def Both (n : ℕ) (b : ℕ → Bool) : Prop := ∀ v, ∃ c < n, b c = v

lemma Both.hue_pos {b : ℕ → Bool} (h : Both n b) (v : Bool) : 0 < hue n b v := by
  obtain ⟨c, hc, e⟩ := h v; exact card_pos.mpr ⟨c, by simp [hc, e]⟩

lemma hue_add_hue (n : ℕ) (b : ℕ → Bool) (v : Bool) : hue n b v + hue n b (!v) = n := by
  have := card_filter_add_card_filter_not (s := range n) fun c => b c = v
  rw [card_range] at this
  rw [hue, hue]
  refine Eq.trans (congrArg _ (congrArg card (filter_congr fun c _ => ?_))) this
  cases b c <;> cases v <;> simp

lemma hue_eq_room (b : ℕ → Bool) (v : Bool) : hue n b v = room (fun c : Fin n => b c) v := by
  rw [hue, room]
  refine (card_bij (fun (c : Fin n) _ => (c : ℕ)) (fun c hc => ?_) (fun _ _ _ _ e => Fin.ext e) fun c hc => ?_).symm
  · simpa using hc
  · obtain ⟨h, e⟩ := mem_filter.mp hc
    exact ⟨⟨c, mem_range.mp h⟩, by simpa using e, rfl⟩

lemma hue_perm (b : ℕ → Bool) (v : Bool) (σ : Perm (Fin n)) : #{i | b (σ i) = v} = hue n b v := by
  rw [hue_eq_room, room]
  exact card_bij (fun i _ => σ i) (fun i hi => by simpa using hi) (fun _ _ _ _ e => σ.injective e)
    fun c hc => ⟨σ.symm c, by simpa using hc, by simp⟩

/-- Decks with given colours at two places. -/
lemma card_colours_two (b : ℕ → Bool) {x y : Fin n} (xy : x ≠ y) (v w : Bool) :
    #{σ : Perm (Fin n) | b (σ x) = v ∧ b (σ y) = w} = (n - 2).factorial * (hue n b v * (hue n b w - if v = w then 1 else 0)) := by
  classical
  have e : #{σ : Perm (Fin n) | b (σ x) = v ∧ b (σ y) = w} =
      wears (fun c : Fin n => b c) {x, y} fun c => if c = x then v else w := by
    refine congrArg card (filter_congr fun σ _ => ?_)
    simp [Wears, xy.symm]
  rw [e, count_colours, card_pair xy]
  have wa : ∀ a, want {x, y} (fun c => if c = x then v else w) a = (if v = a then 1 else 0) + if w = a then 1 else 0 := by
    intro a
    rw [want, filter_insert, filter_singleton]
    simp only [ite_true, xy.symm, ite_false]
    by_cases h1 : v = a <;> by_cases h2 : w = a <;> simp [h1, h2, xy]
  congr 1
  rw [Fintype.prod_bool, wa, wa, ← hue_eq_room, ← hue_eq_room]
  cases v <;> cases w <;> simp [Nat.descFactorial, mul_comm]

/-- Three places, the last of colour `v`. -/
lemma card_colours_three (b : ℕ → Bool) {x y z : Fin n} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (v : Bool) :
    #{σ : Perm (Fin n) | b (σ x) = v ∧ b (σ y) = !v ∧ b (σ z) = v} =
      (n - 3).factorial * (hue n b v * (hue n b v - 1) * hue n b (!v)) := by
  classical
  have e : #{σ : Perm (Fin n) | b (σ x) = v ∧ b (σ y) = !v ∧ b (σ z) = v} =
      wears (fun c : Fin n => b c) {x, y, z} fun c => if c = y then !v else v := by
    refine congrArg card (filter_congr fun σ _ => ?_)
    simp [Wears, xy, yz.symm]
  have three : #({x, y, z} : Finset (Fin n)) = 3 := card_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩
  rw [e, count_colours, three]
  have w1 : want {x, y, z} (fun c => if c = y then !v else v) v = 2 := by
    rw [want, show ({x, y, z} : Finset (Fin n)).filter (fun c => (if c = y then !v else v) = v) = {x, z} by
      ext c; simp only [mem_filter, mem_insert, mem_singleton]
      by_cases h : c = y
      · subst h; cases v <;> simp [xy.symm, yz]
      · simp [h], card_pair xz]
  have w2 : want {x, y, z} (fun c => if c = y then !v else v) (!v) = 1 := by
    rw [want, show ({x, y, z} : Finset (Fin n)).filter (fun c => (if c = y then !v else v) = !v) = {y} by
      ext c; simp only [mem_filter, mem_insert, mem_singleton]
      by_cases h : c = y
      · subst h; simp
      · cases v <;> simp [h], card_singleton]
  congr 1
  rw [Fintype.prod_bool, ← hue_eq_room, ← hue_eq_room]
  have d (m : ℕ) : m.descFactorial 2 = m * (m - 1) := by simp [Nat.descFactorial, mul_comm]
  cases v
  · simp only [Bool.not_false] at w1 w2 ⊢; rw [w1, w2, d, Nat.descFactorial_one, mul_comm]
  · simp only [Bool.not_true] at w1 w2 ⊢; rw [w1, w2, d, Nat.descFactorial_one]

/-! ### Numbers of `true` cards in the first places -/

/-- `true` cards in the first `p` places. -/
def top (b : ℕ → Bool) (p : ℕ) (σ : Perm (Fin n)) : ℕ := #{i : Fin n | (i : ℕ) < p ∧ b (σ i) = true}

lemma countP_take (b : ℕ → Bool) (p : ℕ) (σ : Perm (Fin n)) : ((deck σ).take p).countP b = top b p σ := by
  have e : (deck σ).take p = ((List.finRange n).take p).map fun i => (σ i : ℕ) := by
    rw [deck, List.ofFn_eq_map, List.map_take]
  have e' : (List.finRange n).take p = (List.finRange n).filter fun i : Fin n => decide ((i : ℕ) < p) := by
    conv_rhs => rw [← List.take_append_drop p (List.finRange n)]
    rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
    · intro i hi
      obtain ⟨j, hj, e⟩ := List.mem_drop_iff_getElem.mp hi
      rw [← e]; simp
    · intro i hi
      obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.mp hi
      rw [← e]; simp at hj ⊢; omega
  rw [e, e', List.countP_map, List.countP_filter, top, card_def, filter_val, ← Multiset.countP_eq_card_filter]
  change _ = Multiset.countP _ (List.finRange n : Multiset (Fin n))
  rw [Multiset.coe_countP]
  exact List.countP_congr fun i _ => by simp [and_comm]

lemma card_first {p : ℕ} (hp : p ≤ n) : #{i : Fin n | (i : ℕ) < p} = p := by
  rw [Fin.card_filter_val_lt, min_eq_right hp]

lemma top_not {p : ℕ} (hp : p ≤ n) (b : ℕ → Bool) (σ : Perm (Fin n)) :
    #{i : Fin n | (i : ℕ) < p ∧ b (σ i) = false} = p - top b p σ := by
  have := card_filter_add_card_filter_not (s := ({i | (i : ℕ) < p} : Finset (Fin n))) fun i => b (σ i) = true
  simp only [filter_filter, Bool.not_eq_true, card_first hp] at this
  rw [top]; omega

lemma rest_true (p : ℕ) (b : ℕ → Bool) (σ : Perm (Fin n)) :
    #{i : Fin n | ¬(i : ℕ) < p ∧ b (σ i) = true} = hue n b true - top b p σ := by
  have := card_filter_add_card_filter_not (s := ({i | b (σ i) = true} : Finset (Fin n))) fun i => (i : ℕ) < p
  simp only [filter_filter, hue_perm] at this
  simp only [top, and_comm (a := (_ : ℕ) < p), and_comm (a := ¬_)]; omega

lemma rest_false {p : ℕ} (hp : p ≤ n) (b : ℕ → Bool) (σ : Perm (Fin n)) :
    #{i : Fin n | ¬(i : ℕ) < p ∧ b (σ i) = false} = n - p - (hue n b true - top b p σ) := by
  have := card_filter_add_card_filter_not (s := ({i | ¬(i : ℕ) < p} : Finset (Fin n))) fun i => b (σ i) = true
  have all := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => (i : ℕ) < p
  rw [card_first hp, card_univ, Fintype.card_fin] at all
  simp only [filter_filter, Bool.not_eq_true, rest_true] at this
  omega

/-- **Exchanges** of a `false` card in the first `p` places with a `true` one behind them. -/
lemma top_flow {p : ℕ} (hp : p ≤ n) (b : ℕ → Bool) (k : ℕ) :
    #{σ : Perm (Fin n) | top b p σ = k} * ((p - k) * (hue n b true - k)) =
      #{σ : Perm (Fin n) | top b p σ = k + 1} * ((k + 1) * (n - p - (hue n b true - (k + 1)))) := by
  classical
  let A (σ : Perm (Fin n)) (v : Bool) : Finset (Fin n) := {i | (i : ℕ) < p ∧ b (σ i) = v}
  let B (σ : Perm (Fin n)) (v : Bool) : Finset (Fin n) := {i | ¬(i : ℕ) < p ∧ b (σ i) = v}
  have l : #(({σ | top b p σ = k} : Finset (Perm (Fin n))).sigma fun σ => A σ false ×ˢ B σ true) =
      #{σ : Perm (Fin n) | top b p σ = k} * ((p - k) * (hue n b true - k)) := by
    rw [card_sigma, sum_const_nat fun σ hσ => ?_]
    rw [card_product, top_not hp, rest_true, (mem_filter.mp hσ).2]
  have r : #(({σ | top b p σ = k + 1} : Finset (Perm (Fin n))).sigma fun σ => A σ true ×ˢ B σ false) =
      #{σ : Perm (Fin n) | top b p σ = k + 1} * ((k + 1) * (n - p - (hue n b true - (k + 1)))) := by
    rw [card_sigma, sum_const_nat fun σ hσ => ?_]
    rw [card_product, rest_false hp, (mem_filter.mp hσ).2]
    exact congrArg (· * _) (mem_filter.mp hσ).2
  have up : ∀ (σ : Perm (Fin n)) (x y : Fin n), (x : ℕ) < p → ¬(y : ℕ) < p → b (σ x) = false → b (σ y) = true →
      top b p (σ * swap x y) = top b p σ + 1 := by
    intro σ x y hx hy bx by'
    rw [top, top, ← card_insert_of_notMem (a := x) (by simp [bx])]
    congr 1; ext i
    rw [mem_insert, mem_filter, mem_filter, Perm.mul_apply]
    by_cases ix : i = x
    · subst ix; simp [hx, by']
    by_cases iy : i = y
    · subst iy; simp [hy, ix]
    · rw [swap_apply_of_ne_of_ne ix iy]; simp [ix]
  rw [← l, ← r]
  refine card_nbij' (fun a => ⟨a.1 * swap a.2.1 a.2.2, a.2⟩) (fun a => ⟨a.1 * swap a.2.1 a.2.2, a.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨σ, x, y⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and, mem_product, A, B] at h ⊢
    obtain ⟨h, ⟨hx, bx⟩, hy, by'⟩ := h
    exact ⟨by rw [up σ x y hx hy bx by', h], ⟨hx, by simpa using by'⟩, hy, by simpa using bx⟩
  · rintro ⟨σ, x, y⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and, mem_product, A, B] at h ⊢
    obtain ⟨h, ⟨hx, bx⟩, hy, by'⟩ := h
    have := up (σ * swap x y) x y hx hy (by simpa using by') (by simpa using bx)
    rw [mul_assoc, swap_mul_self, mul_one, h] at this
    exact ⟨by omega, ⟨hx, by simpa using by'⟩, hy, by simpa using bx⟩
  · rintro ⟨σ, x, y⟩ -; simp [mul_assoc]
  · rintro ⟨σ, x, y⟩ -; simp [mul_assoc]

/-- With both colours on both sides, no number of `true` cards has two thirds of the decks. -/
lemma few_inner {p k : ℕ} (hp : p ≤ n) (h5 : 5 ≤ n) (b : ℕ → Bool) (k0 : 0 < k) (kp : k < p) (kh : k < hue n b true)
    (hk : hue n b true - k < n - p) : 3 * #{σ : Perm (Fin n) | top b p σ = k} < 2 * n.factorial := by
  classical
  have s := hue_add_hue n b true
  have not : ∀ σ : Perm (Fin n), top (fun c => !b c) p σ = p - top b p σ := fun σ => by
    rw [← top_not hp, top]; simp
  have hn : hue n (fun c => !b c) true = hue n b false := by simp [hue]
  simp only [Bool.not_true] at s
  have le : ∀ σ : Perm (Fin n), top b p σ ≤ p := fun σ =>
    (card_le_card fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1).trans (card_first hp).le
  have e1 := top_flow hp b k
  have e2 := top_flow hp (fun c => !b c) (p - k)
  simp only [not, hn] at e2
  have same : ∀ j ≤ p, ({σ | p - top b p σ = p - j} : Finset (Perm (Fin n))) = ({σ | top b p σ = j} : Finset (Perm (Fin n))) := fun j hj =>
    filter_congr fun σ _ => by have := le σ; omega
  rw [show p - k + 1 = p - (k - 1) by omega, same k kp.le, same (k - 1) (by omega)] at e2
  have sum : #{σ : Perm (Fin n) | top b p σ = k - 1} + #{σ : Perm (Fin n) | top b p σ = k} + #{σ : Perm (Fin n) | top b p σ = k + 1} ≤
      n.factorial := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun σ _ h h' => by omega),
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_filter.mpr fun σ _ h h' => by omega, disjoint_filter.mpr fun σ _ h h' => by omega⟩)]
    exact (card_le_univ _).trans (by rw [Fintype.card_perm, Fintype.card_fin])
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le' k0
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_of_lt kp
  obtain ⟨C, hC⟩ := Nat.exists_eq_add_of_lt kh
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_lt hk
  rw [show p - (A + 1) = B + 1 by omega, show hue n b true - (A + 1) = C + 1 by omega,
    show n - p - (hue n b true - (A + 1 + 1)) = D + 2 by omega] at e1
  rw [show p - (p - (A + 1)) = A + 1 by omega, show hue n b false - (p - (A + 1)) = D + 1 by omega,
    show p - (A + 1 - 1) = B + 2 by omega, show n - p - (hue n b false - (B + 2)) = C + 2 by omega] at e2
  generalize #{σ : Perm (Fin n) | top b p σ = A + 1} = S at *
  generalize #{σ : Perm (Fin n) | top b p σ = A + 1 + 1} = U at *
  generalize #{σ : Perm (Fin n) | top b p σ = A + 1 - 1} = V at *
  have big : 1 ≤ A + B + C + D := by omega
  have fpos := Nat.factorial_pos n
  obtain rfl | S0 := Nat.eq_zero_or_pos S
  · omega
  suffices S < 2 * (U + V) by omega
  have X : (B + 2) * (C + 2) ≤ 4 * ((B + 1) * (C + 1)) := by nlinarith [Nat.zero_le (B * C)]
  have Y : (A + 2) * (D + 2) ≤ 4 * ((A + 1) * (D + 1)) := by nlinarith [Nat.zero_le (A * D)]
  have XY : (B + 2) * (C + 2) + (A + 2) * (D + 2) < 4 * ((B + 1) * (C + 1)) + 4 * ((A + 1) * (D + 1)) := by
    nlinarith [Nat.zero_le (A * D), Nat.zero_le (B * C)]
  have x0 : 0 < (B + 2) * (C + 2) := by positivity
  have y0 : 0 < (A + 2) * (D + 2) := by positivity
  rw [show A + 1 + 1 = A + 2 from rfl] at e1
  generalize (B + 2) * (C + 2) = x at *
  generalize (A + 2) * (D + 2) = y at *
  generalize (B + 1) * (C + 1) = u at *
  generalize (A + 1) * (D + 1) = v at *
  have key : x * y < 2 * u * x + 2 * v * y := by
    obtain h | h : x < 4 * u ∨ y < 4 * v := by omega
    · nlinarith [Nat.mul_lt_mul_of_pos_right h x0, Nat.mul_le_mul_right y Y, sq_nonneg ((x : ℤ) - y)]
    · nlinarith [Nat.mul_le_mul_right x X, Nat.mul_lt_mul_of_pos_right h y0, sq_nonneg ((x : ℤ) - y)]
  refine lt_of_mul_lt_mul_right (a := x * y) ?_ (Nat.zero_le _)
  calc S * (x * y) < S * (2 * u * x + 2 * v * y) := Nat.mul_lt_mul_of_pos_left key S0
    _ = 2 * (S * u) * x + 2 * (S * v) * y := by ring
    _ = 2 * (U + V) * (x * y) := by rw [e1, e2]; ring

/-- A card that always lies in a set of places. -/
lemma card_in {E : Finset (Perm (Fin n))} (M : Finset (Fin n)) {c : Fin n} (h : ∀ σ ∈ E, ∀ i, σ i = c → i ∈ M) :
    #E ≤ #M * (n - 1).factorial := by
  classical
  have sub : E ⊆ M.biUnion fun i => {σ : Perm (Fin n) | σ i = c} := fun σ hσ =>
    mem_biUnion.mpr ⟨σ.symm c, h σ hσ _ (by simp), by simp⟩
  refine (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun i _ => le_of_eq ?_)
  have n0 : n ≠ 0 := by have := c.pos; omega
  have := card_value i c
  rw [← Nat.mul_factorial_pred n0] at this
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

/-- One colour on one side of place `p`: what else a number of `true` cards can mean but both colours on both sides. -/
lemma mono_or {p k : ℕ} (hp : p ≤ n) (h5 : 5 ≤ n) (b : ℕ → Bool) (E : Finset (Perm (Fin n))) (hE : ∀ σ ∈ E, top b p σ = k) :
    3 * #E < 2 * n.factorial ∨ (∃ v, ∀ σ ∈ E, ∀ i : Fin n, (i : ℕ) < p → b (σ i) = v) ∨
      ∃ v, ∀ σ ∈ E, ∀ i : Fin n, ¬(i : ℕ) < p → b (σ i) = v := by
  have none : ∀ {P : Fin n → Prop} [DecidablePred P] {v : Bool} {σ : Perm (Fin n)}, #{i : Fin n | P i ∧ b (σ i) = !v} = 0 →
      ∀ i, P i → b (σ i) = v := fun {P} _ v σ h i hi => by
    by_contra c
    exact absurd (mem_filter.mpr ⟨mem_univ i, hi, by revert c; cases b (σ i) <;> cases v <;> simp⟩) (card_eq_zero.mp h ▸ notMem_empty i)
  by_cases k0 : k = 0
  · exact .inr (.inl ⟨false, fun σ hσ => none ((hE σ hσ).trans k0)⟩)
  by_cases kp : k < p
  · by_cases kh : k < hue n b true
    · by_cases hk : hue n b true - k < n - p
      · exact .inl ((Nat.mul_le_mul_left 3 (card_le_card fun σ hσ => by simpa using hE σ hσ)).trans_lt
          (few_inner hp h5 b (by omega) kp kh hk))
      · exact .inr (.inr ⟨true, fun σ hσ => none (by rw [Bool.not_true, rest_false hp, hE σ hσ]; omega)⟩)
    · exact .inr (.inr ⟨false, fun σ hσ => none (by rw [Bool.not_false, rest_true, hE σ hσ]; omega)⟩)
  · exact .inr (.inl ⟨true, fun σ hσ => none (by rw [Bool.not_true, top_not hp, hE σ hσ]; omega)⟩)

/-- **Given numbers of `true` cards** in the first `p` and `q` places, around the middle, are too much to ask of a third of all decks. -/
lemma few_counts {b : ℕ → Bool} (hb : Both n b) (h5 : 5 ≤ n) {p q : ℕ} (pq : p ≤ q) (qn : q ≤ n) (hp : 2 * p ≤ n + 1) (hq : 2 * (n - q) ≤ n + 1)
    (hs : 2 * (q - p) ≤ n + 1) (u w : ℕ) : 3 * #{σ : Perm (Fin n) | top b p σ = u ∧ top b q σ = w} < 2 * n.factorial := by
  classical
  set E : Finset (Perm (Fin n)) := {σ | top b p σ = u ∧ top b q σ = w}
  have hE : ∀ σ ∈ E, top b p σ = u ∧ top b q σ = w := fun σ hσ => (mem_filter.mp hσ).2
  have f : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
  have fpos := Nat.factorial_pos (n - 1)
  -- some card has at most half the places
  have half : ∀ {M : Finset (Fin n)} {v : Bool}, 2 * #M ≤ n + 1 → (∀ σ ∈ E, ∀ i, b (σ i) = v → i ∈ M) → 3 * #E < 2 * n.factorial := by
    intro M v hM h
    obtain ⟨c, hc, e⟩ := hb v
    have := card_in M (c := ⟨c, hc⟩) (E := E) fun σ hσ i hi => h σ hσ i (by rw [hi]; exact e)
    rw [f]
    calc 3 * #E ≤ 3 * (#M * (n - 1).factorial) := Nat.mul_le_mul_left 3 this
      _ = 3 * #M * (n - 1).factorial := by ring
      _ < 2 * n * (n - 1).factorial := Nat.mul_lt_mul_of_pos_right (by omega) fpos
      _ = _ := by ring
  have last : #{i : Fin n | ¬(i : ℕ) < q} = n - q := by
    have all := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => (i : ℕ) < q
    rw [card_first qn, card_univ, Fintype.card_fin] at all; omega
  have mid : #{i : Fin n | ¬(i : ℕ) < p ∧ (i : ℕ) < q} = q - p := by
    have := card_filter_add_card_filter_not (s := ({i | (i : ℕ) < q} : Finset (Fin n))) fun i => (i : ℕ) < p
    simp only [filter_filter, card_first qn] at this
    rw [show ({i | (i : ℕ) < q ∧ (i : ℕ) < p} : Finset (Fin n)) = ({i | (i : ℕ) < p} : Finset (Fin n)) from
      filter_congr fun i _ => by omega, card_first (pq.trans qn)] at this
    simp only [and_comm (a := ¬_)]; omega
  have ne : ∀ v : Bool, v ≠ !v := by decide
  obtain h | ⟨v, h⟩ | ⟨v, h⟩ := mono_or (pq.trans qn) h5 b E fun σ hσ => (hE σ hσ).1
  · exact h
  · obtain h' | ⟨v', h'⟩ | ⟨v', h'⟩ := mono_or qn h5 b E fun σ hσ => (hE σ hσ).2
    · exact h'
    · exact half (M := {i | ¬(i : ℕ) < q}) (v := !v') (by rwa [last]) fun σ hσ i hi => by
        simp only [mem_filter, mem_univ, true_and]; intro c; rw [h' σ hσ i c] at hi; exact ne v' hi
    · by_cases vv : v' = v
      · subst vv
        exact half (M := {i | ¬(i : ℕ) < p ∧ (i : ℕ) < q}) (v := !v') (by rwa [mid]) fun σ hσ i hi => by
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨fun c => ?_, by_contra fun c => ?_⟩
          · rw [h σ hσ i c] at hi; exact ne v' hi
          · rw [h' σ hσ i c] at hi; exact ne v' hi
      by_cases p0 : p = 0
      · exact half (M := {i | ¬(i : ℕ) < p ∧ (i : ℕ) < q}) (v := !v') (by rwa [mid]) fun σ hσ i hi => by
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨by omega, by_contra fun c => ne v' (by rw [h' σ hσ i c] at hi; exact hi)⟩
      by_cases q0 : q = n
      · exact half (M := {i | ¬(i : ℕ) < p ∧ (i : ℕ) < q}) (v := !v) (by rwa [mid]) fun σ hσ i hi => by
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun c => ne v (by rw [h σ hσ i c] at hi; exact hi), by omega⟩
      -- two places of different colours
      let x : Fin n := ⟨0, by omega⟩
      let y : Fin n := ⟨q, by omega⟩
      have xy : x ≠ y := fun e => by have := congrArg Fin.val e; simp [x, y] at this; omega
      have le : #E ≤ #{σ : Perm (Fin n) | b (σ x) = v ∧ b (σ y) = v'} := card_le_card fun σ hσ => by
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨h σ hσ x (by simp only [x]; omega), h' σ hσ y (by simp [y])⟩
      rw [card_colours_two b xy, ite_eq_right (Ne.symm vv), Nat.sub_zero] at le
      have s := hue_add_hue n b v
      rw [(by decide : ∀ v v' : Bool, ¬v' = v → (!v) = v') v v' vv] at s
      have f' : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
        rw [show n - 2 = n - 1 - 1 by omega, Nat.mul_factorial_pred (by omega)]
      have quarter : 4 * (hue n b v * hue n b v') ≤ n * n := by
        have := four_mul_le_sq_add (hue n b v) (hue n b v')
        rw [s] at this; linarith
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h5
      have small : 3 * (hue (5 + m) b v * hue (5 + m) b v') < 2 * ((5 + m) * (5 + m - 1)) := by
        rw [show 5 + m - 1 = 4 + m by omega]; nlinarith
      rw [f, f']
      calc 3 * #E ≤ 3 * ((5 + m - 2).factorial * (hue (5 + m) b v * hue (5 + m) b v')) := Nat.mul_le_mul_left 3 le
        _ = 3 * (hue (5 + m) b v * hue (5 + m) b v') * (5 + m - 2).factorial := by ring
        _ < 2 * ((5 + m) * (5 + m - 1)) * (5 + m - 2).factorial := Nat.mul_lt_mul_of_pos_right small (Nat.factorial_pos _)
        _ = _ := by ring
  · exact half (M := {i | (i : ℕ) < p}) (v := !v) (by rwa [card_first (pq.trans qn)]) fun σ hσ i hi => by
      simp only [mem_filter, mem_univ, true_and]; by_contra c; rw [h σ hσ i c] at hi; exact ne v hi

/-- What fewer than two thirds of all decks do, more than a third do not. -/
lemma many_not {P : Perm (Fin n) → Prop} [DecidablePred P] (h : 3 * #{σ | P σ} < 2 * n.factorial) : n.factorial < 3 * #{σ | ¬P σ} := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Perm (Fin n)))) P
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at this
  change 3 * #(univ.filter P) < _ at h
  change _ < 3 * #(univ.filter fun σ => ¬P σ)
  omega

/-- A colour at a place. -/
lemma many_place {b : ℕ → Bool} {v : Bool} (n3 : 2 ≤ n) (h : n < 3 * hue n b (!v)) {g : ℕ} (hg : g < n) :
    n.factorial < 3 * #{σ : Perm (Fin n) | ¬∀ c, (deck σ)[g]? = some c → b c = v} := by
  classical
  let x : Fin n := ⟨g, hg⟩
  obtain ⟨y, xy⟩ : ∃ y, x ≠ y := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr n3
    exact (exists_ne x).imp fun _ => Ne.symm
  have e : ({σ | ¬∀ c, (deck σ)[g]? = some c → b c = v} : Finset (Perm (Fin n))) =
      ({σ | b (σ x) = !v ∧ b (σ y) = !v} : Finset (Perm (Fin n))) ∪ ({σ | b (σ x) = !v ∧ b (σ y) = v} : Finset (Perm (Fin n))) := by
    ext σ
    have : (deck σ)[g]? = some (σ x : ℕ) := by simp [deck, hg, x]
    simp only [mem_filter, mem_univ, true_and, mem_union, this, Option.some.injEq, forall_eq']
    cases b (σ x) <;> cases b (σ y) <;> cases v <;> simp
  have ne : ¬(!v) = v := by cases v <;> simp
  rw [e, card_union_of_disjoint (disjoint_filter.mpr fun σ _ h h' => ne (h.2.symm.trans h'.2)),
    card_colours_two b xy, card_colours_two b xy]
  have s := hue_add_hue n b (!v)
  rw [Bool.not_not] at s
  simp only [ite_true, ne, ite_false, Nat.sub_zero]
  rw [← mul_add, ← mul_add, show hue n b (!v) - 1 + hue n b v = n - 1 by omega, ← Nat.mul_factorial_pred (by omega : n ≠ 0),
    ← Nat.mul_factorial_pred (by omega : n - 1 ≠ 0), show n - 1 - 1 = n - 2 by omega]
  have p := Nat.mul_pos (by omega : 0 < n - 1) (Nat.factorial_pos (n - 2))
  calc n * ((n - 1) * (n - 2).factorial) < 3 * hue n b (!v) * ((n - 1) * (n - 2).factorial) := Nat.mul_lt_mul_of_pos_right h p
    _ = _ := by ring

/-- At most one card of a common colour in half the places is too much to ask. -/
lemma many_few {b : ℕ → Bool} {v : Bool} {h p f : ℕ} (h3 : 3 ≤ h) (hn : n = 2 * h + 1) (hs : h ≤ hue n b v) (hf : 3 ≤ f) (hp : p + f ≤ n) :
    n.factorial < 3 * #{σ : Perm (Fin n) | ¬(((deck σ).drop p).take f).countP (fun c => b c == v) ≤ 1} := by
  classical
  let x : Fin n := ⟨p, by omega⟩
  let y : Fin n := ⟨p + 1, by omega⟩
  let z : Fin n := ⟨p + 2, by omega⟩
  have xy : x ≠ y := fun h => by have := congrArg Fin.val h; simp [x, y] at this
  have xz : x ≠ z := fun h => by have := congrArg Fin.val h; simp [x, z] at this
  have yz : y ≠ z := fun h => by have := congrArg Fin.val h; simp [y, z] at this
  let two (i j k : Fin n) : Finset (Perm (Fin n)) := {σ | b (σ i) = v ∧ b (σ j) = !v ∧ b (σ k) = v}
  let both : Finset (Perm (Fin n)) := {σ | b (σ x) = v ∧ b (σ y) = v}
  have ne : ¬v = !v := by cases v <;> simp
  have sub : both ∪ (two x y z ∪ two y x z) ⊆
      ({σ | ¬(((deck σ).drop p).take f).countP (fun c => b c == v) ≤ 1} : Finset (Perm (Fin n))) := by
    intro σ hσ
    simp only [mem_union, both, two, mem_filter, mem_univ, true_and] at hσ
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have l : (deck σ).length = n := by simp [deck]
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le hf
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      show 3 + f = f + 1 + 1 + 1 by ring, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.countP_cons, List.countP_cons,
      List.countP_cons]
    have e1 : (deck σ)[p]'(by omega) = σ x := by simp [deck, x]
    have e2 : (deck σ)[p + 1]'(by omega) = σ y := by simp [deck, y]
    have e3 : (deck σ)[p + 1 + 1]'(by omega) = σ z := by simp [deck, z]
    rw [e1, e2, e3]
    obtain ⟨h1, h2⟩ | ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ := hσ
    · rw [h1, h2]; simp
    · rw [h1, h3]; simp <;> omega
    · rw [h1, h3]; simp <;> omega
  have le := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨disjoint_filter.mpr fun σ _ h h' => ne (h.2.symm.trans h'.2.1),
      disjoint_filter.mpr fun σ _ h h' => ne (h.1.symm.trans h'.2.1)⟩),
    card_union_of_disjoint (disjoint_filter.mpr fun σ _ h h' => ne (h.1.symm.trans h'.2.1)), card_colours_two b xy,
    card_colours_three b xy xz yz, card_colours_three b xy.symm yz xz, ite_eq_left rfl] at le
  have s := hue_add_hue n b v
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h3
  have f1 : n.factorial = n * ((n - 1) * ((n - 2) * (n - 3).factorial)) := by
    rw [show n - 3 = n - 2 - 1 by omega, Nat.mul_factorial_pred (by omega), show n - 2 = n - 1 - 1 by omega, Nat.mul_factorial_pred (by omega),
      Nat.mul_factorial_pred (by omega)]
  have f2 : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
    rw [show n - 3 = n - 2 - 1 by omega, Nat.mul_factorial_pred (by omega)]
  have pos := Nat.factorial_pos (n - 3)
  rw [f2] at le
  rw [f1]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 3 le)
  generalize (n - 3).factorial = g at pos ⊢
  obtain ⟨d, hd⟩ : ∃ d, hue n b (!v) = d := ⟨_, rfl⟩
  rw [ha, hd] at s ⊢
  rw [show 3 + m + a - 1 = 2 + m + a by omega, show n - 1 = 6 + 2 * m by omega, show n - 2 = 5 + 2 * m by omega, show n = 7 + 2 * m by omega]
  have da : d + a = 4 + m := by omega
  have key : (7 + 2 * m) * ((6 + 2 * m) * (5 + 2 * m)) < 3 * ((5 + 2 * m) * ((3 + m + a) * (2 + m + a)) + 2 * ((3 + m + a) * (2 + m + a) * d)) := by
    have dz : (d : ℤ) = 4 + m - a := by omega
    have a4 : a ≤ 4 + m := by omega
    zify; rw [dz]
    have a4 : (a : ℤ) ≤ 4 + m := by exact_mod_cast a4
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) a) (sub_nonneg.mpr a4), mul_nonneg (Nat.cast_nonneg (α := ℤ) m) (Nat.cast_nonneg (α := ℤ) a),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℤ) m) (Nat.cast_nonneg (α := ℤ) a)) (sub_nonneg.mpr a4),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℤ) a) (Nat.cast_nonneg (α := ℤ) a)) (sub_nonneg.mpr a4),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℤ) m) (Nat.cast_nonneg (α := ℤ) m)) (Nat.cast_nonneg (α := ℤ) a),
      mul_nonneg (Nat.cast_nonneg (α := ℤ) m) (Nat.cast_nonneg (α := ℤ) m)]
  calc _ = (7 + 2 * m) * ((6 + 2 * m) * (5 + 2 * m)) * g := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right key pos
    _ = _ := by ring

end Shufflemath.HumanTime
