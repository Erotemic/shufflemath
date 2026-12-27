module

public import Shufflemath.HumanTime.Uneven
public import Shufflemath.HumanTime.SwapNumbers

@[expose] public section

/-!
# An uneven exchange between two piles, in numbers

`T i j` cards go from pile `j` to pile `i`; the piles may change their sizes.  `Leaves T l` lists what the kernel has to check, and `exchange_small` says that
then such an exchange leaves at most the share `l` of the mean square of a statistic.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ}

/-- The cards of pile `j` before the exchange. -/
def cardsBefore (T : Fin 2 → Fin 2 → ℕ) (j : Fin 2) : ℕ := ∑ i, T i j

/-- The cards of pile `i` behind it. -/
def cardsAfter (T : Fin 2 → Fin 2 → ℕ) (i : Fin 2) : ℕ := ∑ j, T i j

/-- How far pile `j` is from sending the share `α` to everyone. -/
def uneven (T : Fin 2 → Fin 2 → ℕ) (α : ℚ) (j : Fin 2) : ℚ := ∑ i, |(T i j : ℚ) - α * cardsAfter T i|

/-- One way: `x` bounds what is left of statistics of one card, `y` of two. -/
def OneWay (T : Fin 2 → Fin 2 → ℕ) (α : Fin 2 → ℚ) (x z y : ℚ) : Prop :=
  (∀ i, 1 < cardsAfter T i) ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ z ∧ z ≤ 1 ∧ ∀ j, 0 ≤ α j ∧ α j ≤ 1 ∧ uneven T (α j) j ≤ cardsBefore T j * x ∧
    uneven T (α j) j + 1 ≤ (cardsBefore T j - 1) * z ∧ uneven T (α j) j * z + 1 ≤ (cardsBefore T j - 1) * y

instance (T : Fin 2 → Fin 2 → ℕ) (α : Fin 2 → ℚ) (x z y : ℚ) : Decidable (OneWay T α x z y) := by unfold OneWay; infer_instance

/-- The share of each pile that makes `uneven` smallest: that of the pile it sends relatively most to, or least. -/
def shares (T : Fin 2 → Fin 2 → ℕ) (j : Fin 2) : ℚ :=
  if uneven T (T 0 j / cardsAfter T 0) j ≤ uneven T (T 1 j / cardsAfter T 1) j then T 0 j / cardsAfter T 0 else T 1 j / cardsAfter T 1

/-- `crowd` for a table. -/
def crowdOf (T : Fin 2 → Fin 2 → ℕ) : ℚ :=
  ((∑ j, cardsBefore T j).factorial * ∏ i, ∏ j, (T i j).factorial : ℕ) / ((∏ i, (cardsAfter T i).factorial) * ∏ j, (cardsBefore T j).factorial : ℕ)

/-- What makes `l` a bound for the exchange. -/
def Leaves (T : Fin 2 → Fin 2 → ℕ) (l x z y x' z' y' : ℚ) : Prop :=
  OneWay T (shares T) x z y ∧ OneWay (fun i j => T j i) (shares fun i j => T j i) x' z' y' ∧ x * x' ≤ l ∧ y * y' ≤ l ∧
    4 * (crowdOf T - 1) ≤ l * (∑ j, cardsBefore T j).choose 3

instance (T : Fin 2 → Fin 2 → ℕ) (l x z y x' z' y' : ℚ) : Decidable (Leaves T l x z y x' z' y') := by unfold Leaves; infer_instance

variable {u w : Fin N → Fin 2} {κ : Perm (Fin N)} {T : Fin 2 → Fin 2 → ℕ}

lemma room_cardsBefore (hT : ∀ i j, room (fun x => (w (κ x), u x)) (i, j) = T i j) (j : Fin 2) : room u j = cardsBefore T j := by
  have : room u j = #(univ.filter fun x => u x = j) := rfl
  rw [this, card_eq_sum_card_fiberwise (f := fun x => w (κ x)) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun i _ => ?_
  rw [← hT]; unfold room; congr 1
  ext x; simp [and_comm]

lemma turn_table (hT : ∀ i j, room (fun x => (w (κ x), u x)) (i, j) = T i j) (j i : Fin 2) : room (fun x => (u (κ⁻¹ x), w x)) (j, i) = T i j := by
  rw [← hT]
  exact (card_equiv κ fun x => by simp [and_comm]).symm

lemma room_cardsAfter (hT : ∀ i j, room (fun x => (w (κ x), u x)) (i, j) = T i j) (i : Fin 2) : room w i = cardsAfter T i :=
  room_cardsBefore (T := fun i j => T j i) (turn_table hT) i

lemma OneWay.uneven_real (hT : ∀ i j, room (fun x => (w (κ x), u x)) (i, j) = T i j) (α : ℚ) (j : Fin 2) :
    ∑ i, |(room (fun x => (w (κ x), u x)) (i, j) : ℝ) - (α : ℝ) * room w i| = (uneven T α j : ℚ) := by
  simp only [hT, room_cardsAfter hT, uneven]; push_cast; rfl

lemma OneWay.one {α : Fin 2 → ℚ} {x z y : ℚ} (h : OneWay T α x z y) (hT : ∀ i j, room (fun x => (w (κ x), u x)) (i, j) = T i j) :
    Spreads u w κ 0 (fun b => if b = 0 then 1 else (x : ℝ)) (fun j => (α j : ℝ)) (fun j => (uneven T (α j) j : ℚ)) fun j => cardsBefore T j := by
  obtain ⟨r, x0, x1, -, -, -, h⟩ := h
  have x0 : (0 : ℝ) ≤ x := by exact_mod_cast x0
  have x1 : (x : ℝ) ≤ 1 := by exact_mod_cast x1
  refine ⟨fun j => by exact_mod_cast (h j).1, fun j => by exact_mod_cast (h j).2.1, fun j => (uneven_real hT _ j).le, fun j => by rw [room_cardsBefore hT]; simp,
    fun i => by rw [room_cardsAfter hT]; have := r i; omega, by simp, fun b => by split_ifs <;> linarith,
    fun b b' hb => by split_ifs <;> first | exact le_rfl | exact x1 | omega, fun j b b0 hb => ?_⟩
  obtain rfl : b = 1 := by omega
  have := (Rat.cast_le (K := ℝ)).mpr (h j).2.2.1
  push_cast at this
  simpa using this

lemma OneWay.two {α : Fin 2 → ℚ} {x z y : ℚ} (h : OneWay T α x z y) (hT : ∀ i j, room (fun x => (w (κ x), u x)) (i, j) = T i j) :
    Spreads u w κ 1 (fun b => if b = 0 then 1 else if b = 1 then (z : ℝ) else y) (fun j => (α j : ℝ)) (fun j => (uneven T (α j) j : ℚ)) fun j => cardsBefore T j - 1 := by
  obtain ⟨r, -, -, y0, yz, z1, h⟩ := h
  have y0 : (0 : ℝ) ≤ y := by exact_mod_cast y0
  have yz : (y : ℝ) ≤ z := by exact_mod_cast yz
  have z1 : (z : ℝ) ≤ 1 := by exact_mod_cast z1
  refine ⟨fun j => by exact_mod_cast (h j).1, fun j => by exact_mod_cast (h j).2.1, fun j => (uneven_real hT _ j).le, fun j => by rw [room_cardsBefore hT]; simp,
    fun i => by rw [room_cardsAfter hT]; exact r i, by simp, fun b => by split_ifs <;> linarith,
    fun b b' hb => by split_ifs <;> first | exact le_rfl | exact z1 | exact yz | exact yz.trans z1 | omega, fun j b b0 hb => ?_⟩
  have a := (Rat.cast_le (K := ℝ)).mpr (h j).2.2.2.1
  have c := (Rat.cast_le (K := ℝ)).mpr (h j).2.2.2.2
  push_cast at a c
  rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl
  · simpa using a
  · simpa using c

lemma crowd_eq (hT : ∀ i j, room (fun x => (w (κ x), u x)) (i, j) = T i j) (hN : ∑ j, cardsBefore T j = N) : crowd u w κ = (crowdOf T : ℚ) := by
  rw [crowd, card_keeps, card_keeps, card_keeps, Fintype.prod_prod_type]
  simp only [hT, room_cardsBefore hT, room_cardsAfter hT, crowdOf, hN]
  push_cast; rfl

/-- **What an exchange between two piles leaves**, also if it is uneven. -/
theorem exchange_small (hT : ∀ i j, room (fun x => (w (κ x), u x)) (i, j) = T i j) {l x z y x' z' y' : ℚ} (h : Leaves T l x z y x' z' y')
    (f : Perm (Fin N) → ℝ) : size (passOver u w κ f) ^ 2 ≤ (l : ℝ) * size f ^ 2 := by
  obtain ⟨go, back, one, two, many⟩ := h
  have back' := turn_table hT
  have hN : ∑ j, cardsBefore T j = N := by
    simp only [← room_cardsBefore hT]
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (f := u) (t := univ) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fin] at this; exact this.symm
  have hN' : room w 0 + room w 1 = N := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (f := w) (t := univ) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fin, Fin.sum_univ_two] at this; exact this.symm
  have many := (Rat.cast_le (K := ℝ)).mpr many
  have one := (Rat.cast_le (K := ℝ)).mpr one
  have two := (Rat.cast_le (K := ℝ)).mpr two
  push_cast at one two
  rw [hN] at many
  push_cast at many
  rw [← crowd_eq hT hN] at many
  have l0 : (0 : ℝ) ≤ l := le_trans (mul_nonneg (by exact_mod_cast go.2.1) (by exact_mod_cast back.2.1)) one
  refine passOver_size l0 (fun b S S0 ne => ?_) f
  rcases Nat.lt_or_ge #S 3 with small | big
  · rcases (by omega : #S = 1 ∨ #S = 2) with c | c
    · have := passOver_few (K := 0) (by omega) S0 (go.one hT) (back.one back') ne
      rw [c] at this
      exact this.trans (by simpa using one)
    · have := passOver_few (K := 1) (by omega) S0 (go.two hT) (back.two back') ne
      rw [c] at this
      exact this.trans (by simpa using two)
  · by_cases b0 : b = 0
    · rw [b0]; exact l0
    have few : 2 * #S ≤ N := by
      by_contra c
      obtain ⟨g, ⟨hg, cl⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
      have col : Coloured w g := fun π hπ σ => by
        have ev : passOver w u κ⁻¹ (passOver u w κ g) = b • g := Module.End.mem_eigenspace_iff.mp hg
        have : g = b⁻¹ • passOver w u κ⁻¹ (passOver u w κ g) := by rw [ev, smul_smul, inv_mul_cancel₀ b0, one_smul]
        rw [this, Pi.smul_apply, Pi.smul_apply, passOver_coloured _ π hπ]
      rcases le_total (room w 0) (room w 1) with h | h
      · exact g0 (many_cards 1 col cl (by omega))
      · exact g0 (many_cards 0 col cl (by omega))
    have low := passOver_low few ne
    have t0 : 0 ≤ crowd u w κ - 1 := by
      by_contra c
      have := mul_nonneg (bothWays_nonneg fun z => ne (by rw [z, bot_inf_eq])) (Nat.cast_nonneg (α := ℝ) (N.choose #S))
      nlinarith [(Nat.cast_nonneg #S : (0 : ℝ) ≤ #S)]
    have grow : ((#S + 1) * N.choose 3 : ℝ) ≤ 4 * N.choose #S := by exact_mod_cast choose_grows_three (N := N) big few
    have cT : (0 : ℝ) < N.choose #S := by exact_mod_cast Nat.choose_pos (by omega)
    have c3 : (0 : ℝ) < N.choose 3 := by exact_mod_cast Nat.choose_pos (by omega)
    refine le_of_mul_le_mul_right (le_trans ?_ many) c3
    refine le_of_mul_le_mul_right ?_ cT
    calc b * N.choose 3 * N.choose #S = b * N.choose #S * N.choose 3 := by ring
      _ ≤ (crowd u w κ - 1) * (#S + 1) * N.choose 3 := mul_le_mul_of_nonneg_right low c3.le
      _ = (crowd u w κ - 1) * ((#S + 1) * N.choose 3) := by ring
      _ ≤ (crowd u w κ - 1) * (4 * N.choose #S) := mul_le_mul_of_nonneg_left grow t0
      _ = _ := by ring

end Shufflemath.HumanTime
