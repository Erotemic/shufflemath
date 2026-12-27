module

public import Shufflemath.HumanTime.Trade

@[expose] public section

/-!
# Two halves, miscounted: every deck of 51 to 100 cards

If every count is off by at most `e` cards, the second exchange leaves most when the first pile keeps `e` too many and gets `e` too few (`corner`).
So a deck needs one number for each size of the middle pile, and the first exchange is compared with it directly.
-/

namespace Shufflemath.HumanTime

open Finset Equiv Function FiniteDeck

/-- `k` is at most `e` away from `n`. -/
def Off (e n k : ℕ) : Prop := k ≤ n + e ∧ n ≤ k + e

/-! ### A table of two piles by its cross-product -/

/-- `Δ`: how far the table is from sending both piles the same way. -/
def cross (T : Fin 2 → Fin 2 → ℕ) : ℕ := ((T 0 0 * T 1 1 : ℤ) - T 0 1 * T 1 0).natAbs

lemma uneven_cross (T : Fin 2 → Fin 2 → ℕ) (h : ∀ i, 0 < cardsAfter T i) (i j : Fin 2) :
    uneven T (T i j / cardsAfter T i) j = cross T / cardsAfter T i := by
  have h0 := h 0
  have h1 := h 1
  have c : (cross T : ℚ) = |(T 0 0 * T 1 1 : ℚ) - T 0 1 * T 1 0| := by rw [cross, Nat.cast_natAbs]; push_cast; rfl
  simp only [cardsAfter, Fin.sum_univ_two] at h0 h1
  have p0 : (0 : ℚ) < T 0 0 + T 0 1 := by exact_mod_cast h0
  have p1 : (0 : ℚ) < T 1 0 + T 1 1 := by exact_mod_cast h1
  have key : ∀ {t r x : ℚ}, 0 < r → t * r = x ∨ t * r = -x → |t| = |x| / r := fun {t r x} r0 e => by
    have : |t| * r = |t * r| := by rw [abs_mul, abs_of_pos r0]
    rw [eq_div_iff r0.ne', this]
    rcases e with e | e <;> rw [e]
    exact abs_neg x
  have zero : ∀ {t r : ℚ}, 0 < r → t - t / r * r = 0 := fun r0 => by rw [div_mul_cancel₀ _ r0.ne', sub_self]
  rw [c, uneven]
  simp only [cardsAfter, Fin.sum_univ_two, Nat.cast_add]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [zero p0, abs_zero, zero_add]; exact key p0 (.inr (by field_simp; ring))
  · rw [zero p0, abs_zero, zero_add]; exact key p0 (.inl (by field_simp; ring))
  · rw [zero p1, abs_zero, add_zero]; exact key p1 (.inl (by field_simp; ring))
  · rw [zero p1, abs_zero, add_zero]; exact key p1 (.inr (by field_simp; ring))

/-- The bigger pile afterwards. -/
def bigger (T : Fin 2 → Fin 2 → ℕ) : ℕ := max (cardsAfter T 0) (cardsAfter T 1)

lemma uneven_shares (T : Fin 2 → Fin 2 → ℕ) (h : ∀ i, 0 < cardsAfter T i) (j : Fin 2) :
    uneven T (shares T j) j = cross T / bigger T ∧ 0 ≤ shares T j ∧ shares T j ≤ 1 := by
  have p : ∀ i, (0 : ℚ) < cardsAfter T i := fun i => by exact_mod_cast h i
  have le : ∀ i, (T i j : ℚ) / cardsAfter T i ≤ 1 := fun i => by
    rw [div_le_one (p i)]; exact_mod_cast Finset.single_le_sum (f := fun j => T i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have c0 : (0 : ℚ) ≤ cross T := Nat.cast_nonneg _
  have lt : ∀ {x y : ℚ}, 0 < x → 0 < y → x ≤ y → cross T / y ≤ cross T / x := fun hx _ hxy => div_le_div_of_nonneg_left c0 hx hxy
  unfold shares bigger
  rw [uneven_cross T h, uneven_cross T h]
  push_cast
  rcases le_total (cardsAfter T 0 : ℚ) (cardsAfter T 1) with q | q
  · rw [max_eq_right q]
    split_ifs with k
    · exact ⟨(uneven_cross T h 0 j).trans (le_antisymm k (lt (p 0) (p 1) q)), by positivity, le 0⟩
    · exact ⟨uneven_cross T h 1 j, by positivity, le 1⟩
  · rw [max_eq_left q, ite_eq_left (lt (p 1) (p 0) q)]
    exact ⟨uneven_cross T h 0 j, by positivity, le 0⟩

lemma cross_turn (T : Fin 2 → Fin 2 → ℕ) : cross (fun i j => T j i) = cross T := by
  unfold cross; congr 1; ring

/-- The smaller pile afterwards. -/
def smaller (T : Fin 2 → Fin 2 → ℕ) : ℕ := min (cardsAfter T 0) (cardsAfter T 1)

/-- For two cards: `y` of `OneWay` is `twoCards T / (bigger T * (smaller - 1)) ^ 2`, with the smaller pile before. -/
def twoCards (Δ R b : ℕ) : ℕ := Δ * (Δ + R) + R ^ 2 * (b - 1)

lemma oneWay_cross {T : Fin 2 → Fin 2 → ℕ} {Δ R b : ℕ} (hΔ : cross T = Δ) (hR : bigger T = R) (hb : ∀ j, b ≤ cardsBefore T j) (b2 : 2 ≤ b)
    (h : ∀ i, 1 < cardsAfter T i) (small : Δ + R ≤ R * (b - 1)) :
    OneWay T (shares T) (Δ / (R * b)) ((Δ + R) / (R * (b - 1))) (twoCards Δ R b / (R * (b - 1)) ^ 2) := by
  have u := uneven_shares T fun i => (h i).le.trans' one_pos.le |>.lt_of_ne (by have := h i; omega)
  have R0 : (0 : ℚ) < R := by
    have : 0 < R := by rw [← hR, bigger]; exact lt_max_of_lt_left (by have := h 0; omega)
    exact_mod_cast this
  have Δ0 : (0 : ℚ) ≤ Δ := Nat.cast_nonneg _
  have b1 : (1 : ℚ) ≤ b - 1 := by have : (2 : ℚ) ≤ b := by exact_mod_cast b2
                                  linarith
  have sm : (Δ + R : ℚ) ≤ R * (b - 1) := by
    have := (Nat.cast_le (α := ℚ)).mpr small
    push_cast [Nat.cast_sub (show 1 ≤ b by omega)] at this; exact this
  have ab : (twoCards Δ R b : ℚ) = Δ * (Δ + R) + R ^ 2 * (b - 1) := by unfold twoCards; push_cast [Nat.cast_sub (show 1 ≤ b by omega)]; rfl
  have P : (0 : ℚ) < R * (b - 1) := by positivity
  have B : ∀ j, (b : ℚ) ≤ cardsBefore T j := fun j => by exact_mod_cast hb j
  refine ⟨h, by positivity, ?_, by rw [ab]; positivity, ?_, (div_le_one P).mpr sm, fun j => ?_⟩
  · rw [div_le_one (by positivity)]; nlinarith
  · rw [ab, div_le_div_iff₀ (by positivity) P]
    nlinarith [mul_le_mul_of_nonneg_left sm Δ0, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sm Δ0) P.le]
  · rw [(u j).1, hΔ, hR]
    refine ⟨(u j).2.1, (u j).2.2, ?_, ?_, ?_⟩
    · calc (Δ : ℚ) / R = b * (Δ / (R * b)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (B j) (by positivity)
    · calc (Δ : ℚ) / R + 1 = (b - 1) * ((Δ + R) / (R * (b - 1))) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [B j]) (by positivity)
    · calc (Δ : ℚ) / R * ((Δ + R) / (R * (b - 1))) + 1 = (b - 1) * (twoCards Δ R b / (R * (b - 1)) ^ 2) := by rw [ab]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [B j]) (by rw [ab]; positivity)

/-- The product of the four pile sizes. -/
def fourPiles (T : Fin 2 → Fin 2 → ℕ) : ℕ := cardsAfter T 0 * cardsAfter T 1 * (cardsBefore T 0 * cardsBefore T 1)

/-- What an exchange leaves of the mean square of statistics of one card. -/
def oneCard (T : Fin 2 → Fin 2 → ℕ) : ℚ := cross T ^ 2 / fourPiles T

/-- Whole-number test that the exchange `T` leaves at most `p / q`. -/
def LeavesAtMost (p q : ℕ) (T : Fin 2 → Fin 2 → ℕ) : Prop :=
  let T' := fun i j => T j i
  let Δ := cross T
  let R := bigger T
  let B := bigger T'
  let r := smaller T
  let b := smaller T'
  0 < q ∧ Δ ^ 2 * q ≤ p * fourPiles T ∧ 2 ≤ b ∧ 2 ≤ r ∧ Δ + R ≤ R * (b - 1) ∧ Δ + B ≤ B * (r - 1) ∧
    twoCards Δ R b * twoCards Δ B r * q ≤ p * ((R * (b - 1)) ^ 2 * (B * (r - 1)) ^ 2) ∧
    4 * ((∑ j, cardsBefore T j).factorial * ∏ i, ∏ j, (T i j).factorial) * q ≤
      (4 * q + p * (∑ j, cardsBefore T j).choose 3) * ((∏ i, (cardsAfter T i).factorial) * ∏ j, (cardsBefore T j).factorial)

instance (p q : ℕ) (T : Fin 2 → Fin 2 → ℕ) : Decidable (LeavesAtMost p q T) := by unfold LeavesAtMost; infer_instance

lemma LeavesAtMost.leaves {p n : ℕ} {T : Fin 2 → Fin 2 → ℕ} (h : LeavesAtMost p n T) :
    ∃ q : Fin 6 → ℚ, Leaves T (p / n) (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) := by
  obtain ⟨n0, best, b2, r2, s1, s2, two, more⟩ := h
  have n0 : (0 : ℚ) < n := by exact_mod_cast n0
  set T' : Fin 2 → Fin 2 → ℕ := fun i j => T j i with hT'
  have each : ∀ (U : Fin 2 → Fin 2 → ℕ) i, smaller U ≤ cardsAfter U i := fun U i => by
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have aft : ∀ i, 1 < cardsAfter T i := fun i => r2.trans (each T i)
  have bef : ∀ j, 1 < cardsAfter T' j := fun j => b2.trans (each T' j)
  have one := oneWay_cross (T := T) (b := smaller T') rfl rfl (each T') b2 aft s1
  have other := oneWay_cross (T := T') (b := smaller T) (cross_turn T) rfl (each T) r2 bef s2
  have both : ∀ U : Fin 2 → Fin 2 → ℕ, bigger U * smaller U = cardsAfter U 0 * cardsAfter U 1 := fun U => max_mul_min _ _
  have P : bigger T * smaller T' * (bigger T' * smaller T) = fourPiles T := by
    rw [show bigger T * smaller T' * (bigger T' * smaller T) = (bigger T * smaller T) * (bigger T' * smaller T') by ring, both, both]; rfl
  have pos : (0 : ℚ) < fourPiles T := by
    have a := aft 0; have b := aft 1; have c := bef 0; have d := bef 1
    have : 0 < fourPiles T := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (lt_trans one_pos c) (lt_trans one_pos d))
    exact_mod_cast this
  refine ⟨![_, _, _, _, _, _], one, other, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq (b := (cross T ^ 2 / fourPiles T : ℚ)) ?_) ?_
    · rw [← P]; push_cast; rw [div_mul_div_comm, sq]
    · rw [div_le_div_iff₀ pos n0]; exact_mod_cast best
  · have pp : ∀ {R b : ℕ}, 2 ≤ b → 2 ≤ R → (0 : ℚ) < R * (b - 1) := fun {R b} hb hR => by
      have : (2 : ℚ) ≤ b := by exact_mod_cast hb
      have : (2 : ℚ) ≤ R := by exact_mod_cast hR
      exact mul_pos (by linarith) (by linarith)
    have p1 := pp b2 (show 2 ≤ bigger T from r2.trans ((each T 0).trans (le_max_left _ _)))
    have p2 := pp r2 (show 2 ≤ bigger T' from b2.trans ((each T' 0).trans (le_max_left _ _)))
    change (twoCards (cross T) (bigger T) (smaller T') : ℚ) / (bigger T * (smaller T' - 1)) ^ 2 *
      (twoCards (cross T) (bigger T') (smaller T) / (bigger T' * (smaller T - 1)) ^ 2) ≤ _
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (pow_pos p1 2) (pow_pos p2 2)) n0]
    have := (Nat.cast_le (α := ℚ)).mpr two
    push_cast [Nat.cast_sub (show 1 ≤ smaller T' by omega), Nat.cast_sub (show 1 ≤ smaller T by omega)] at this
    exact this
  · have := (Nat.cast_le (α := ℚ)).mpr more
    rw [crowdOf]
    have d0 : (0 : ℚ) < ((∏ i, (cardsAfter T i).factorial) * ∏ j, (cardsBefore T j).factorial : ℕ) := by exact_mod_cast (by positivity)
    generalize ((∏ i, (cardsAfter T i).factorial) * ∏ j, (cardsBefore T j).factorial : ℕ) = den at *
    generalize ((∑ j, cardsBefore T j).factorial * ∏ i, ∏ j, (T i j).factorial : ℕ) = num at *
    push_cast at this
    rw [div_sub_one d0.ne', mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ d0 n0]
    linarith

/-- The second exchange that leaves most, if the first pile has `m` cards. -/
def corner (e N m : ℕ) : Fin 2 → Fin 2 → ℕ := tradeTable N m ((m + 1) / 2 + e) ((N - m) / 2 - e)

/-- Second-order part of 7 riffles of 23 to 52 cards, in units of `10 ^ -5`. -/
def secondOf (s : ℕ) : ℚ := (([4348, 4948, 5603, 6315, 7087, 7920, 8819, 9785, 10823, 11935, 13125, 14396, 15751, 17194, 18729, 20360, 22092, 23928, 25873, 27933, 30111, 32414, 34847, 37417, 40129, 42991, 46009, 49191, 52545, 56080] : List ℕ).getD (s - 23) 0 : ℚ) / 10 ^ 5

lemma secondOf_ok : ∀ s ≤ 52, 23 ≤ s → meanSq s (2 ^ 7) (secondOrder s (2 ^ 7)) ≤ secondOf s ^ 2 := by
  simp only [meanSq, secondOrder, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-! ### The moves are legal -/

section Legal

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A B C E : ι} {D : ι → List (Option ℕ)} {p q cap : ℕ}

/-- Piles of `p` and `q` cards in slots `A` and `B`, nothing else. -/
def TwoAt (D : ι → List (Option ℕ)) (A B : ι) (p q : ℕ) : Prop := (D A).length = p ∧ (D B).length = q ∧ ∀ i, i ≠ A → i ≠ B → D i = []

omit [Fintype ι] in
lemma TwoAt.riffles (hAB : A ≠ B) (h : TwoAt D A B p q) (hp : 2 ≤ p ∧ p ≤ cap) (hq : 2 ≤ q ∧ q ≤ cap) (x : ι) (hx : x = A ∨ x = B) (r : ℕ) :
    Script.Legal cap (List.replicate r (.riffle x)) D ∧ TwoAt (Script.view (List.replicate r (.riffle x)) D) A B p q := by
  induction r generalizing D with
  | zero => exact ⟨trivial, h⟩
  | succ r ih =>
    have next : TwoAt (Action.view (.riffle x) D) A B p q := by
      obtain ⟨a, b, o⟩ := h
      rcases hx with rfl | rfl
      · exact ⟨by simp [Action.view, a], by simp [Action.view, hAB.symm, b], fun i i1 i2 => by simp [Action.view, i1, o i i1 i2]⟩
      · exact ⟨by simp [Action.view, hAB, a], by simp [Action.view, b], fun i i1 i2 => by simp [Action.view, i2, o i i1 i2]⟩
    have := ih next
    refine ⟨⟨?_, this.1⟩, this.2⟩
    rcases hx with rfl | rfl
    · change 2 ≤ (D _).length ∧ (D _).length ≤ cap; rw [h.1]; exact hp
    · change 2 ≤ (D _).length ∧ (D _).length ≤ cap; rw [h.2.1]; exact hq

lemma TwoAt.phase (hAB : A ≠ B) (h : TwoAt D A B p q) (hp : 2 ≤ p ∧ p ≤ cap) (hq : 2 ≤ q ∧ q ≤ cap) (r : ℕ × ℕ) :
    Script.Legal cap (phase A B r) D ∧ TwoAt (Script.view (phase A B r) D) A B p q := by
  have x := h.riffles hAB hp hq A (.inl rfl) r.1
  have y := x.2.riffles hAB hp hq B (.inr rfl) r.2
  rw [HumanTime.phase, Script.legal_append, Script.view_append]
  exact ⟨⟨x.1, y.1⟩, y.2⟩

omit [Fintype ι] in
set_option linter.unusedSimpArgs false in
lemma TwoAt.trade (hAB : A ≠ B) (hAC : A ≠ C) (hAE : A ≠ E) (hBC : B ≠ C) (hBE : B ≠ E) (hCE : C ≠ E) (h : TwoAt D A B p q) {a c : ℕ}
    (ha : 0 < a ∧ a < p) (hc : 0 < c ∧ c < q) :
    Script.Legal cap (tradeScript A B C E a c) D ∧ TwoAt (Script.view (tradeScript A B C E a c) D) A C (a + c) (p - a + (q - c)) := by
  obtain ⟨x, y, o⟩ := h
  have oC := o C hAC.symm hBC.symm
  have oE := o E hAE.symm hBE.symm
  have nA : D A ≠ [] := fun e => by simp [e] at x; omega
  have nB : D B ≠ [] := fun e => by simp [e] at y; omega
  refine ⟨?_, ?_, ?_, fun i i1 i2 => ?_⟩
  · simp only [tradeScript, Script.Legal, Action.Legal, Action.view, doCut, doStack]
    simp [hAB, hAC, hAE, hBC, hBE, hCE, hAB.symm, hAC.symm, hAE.symm, hBC.symm, hBE.symm, hCE.symm, x, y, oC, oE, nA, nB, ha, hc, ← List.length_pos_iff]
    omega
  · simp [tradeScript, Script.view, Action.view, doCut, doStack, hAB, hAC, hAE, hBC, hBE, hCE, hAB.symm, hAC.symm, hAE.symm, hBC.symm, hBE.symm, hCE.symm, x, y]
    omega
  · simp [tradeScript, Script.view, Action.view, doCut, doStack, hAB, hAC, hAE, hBC, hBE, hCE, hAB.symm, hAC.symm, hAE.symm, hBC.symm, hBE.symm, hCE.symm, x, y]
  · by_cases i3 : i = B
    · subst i3; simp [tradeScript, Script.view, Action.view, doCut, doStack, hAB, hAC, hAE, hBC, hBE, hCE, hAB.symm]
    by_cases i4 : i = E
    · subst i4; simp [tradeScript, Script.view, Action.view, doCut, doStack]
    · simp [tradeScript, Script.view, Action.view, doCut, doStack, i1, i2, i3, i4, o i i1 i3]

end Legal

/-- The routine is legal for a hand of `cap` cards if no pile is bigger. -/
theorem miscounted_plays {cap N m a c a' c' r e : ℕ} {b : ℕ × ℕ} (hm : 2 ≤ m ∧ m ≤ cap) (hn : 2 ≤ N - m ∧ N - m ≤ cap) (ha : 0 < a ∧ a < m)
    (hc : 0 < c ∧ c < N - m) (h1 : 2 ≤ a + c ∧ a + c ≤ cap) (h2 : 2 ≤ N - (a + c) ∧ N - (a + c) ≤ cap) (ha' : 0 < a' ∧ a' < a + c)
    (hc' : 0 < c' ∧ c' < N - (a + c)) (h3 : 2 ≤ a' + c' ∧ a' + c' ≤ cap) (h4 : 2 ≤ N - (a' + c') ∧ N - (a' + c') ≤ cap) :
    (miscounted m a c a' c' r b e).Plays cap N 0 0 := by
  let D₀ : Fin 4 → List (Option ℕ) := doCut 0 2 m (newView N 0)
  have s₀ : TwoAt D₀ 0 2 m (N - m) := by
    refine ⟨?_, ?_, fun i i1 i2 => ?_⟩
    · simp [D₀, doCut, newView, onePile]; omega
    · simp [D₀, doCut, newView, onePile]
    · simp [D₀, doCut, newView, onePile, i1, i2]
  have p₀ := s₀.phase (cap := cap) (by decide) hm hn (r, r)
  have t₀ := p₀.2.trade (cap := cap) (C := 1) (E := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ha hc
  rw [show m - a + (N - m - c) = N - (a + c) by omega] at t₀
  have p₁ := t₀.2.phase (cap := cap) (by decide) h1 h2 b
  have t₁ := p₁.2.trade (cap := cap) (C := 2) (E := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ha' hc'
  rw [show a + c - a' + (N - (a + c) - c') = N - (a' + c') by omega] at t₁
  have p₂ := t₁.2.phase (cap := cap) (by decide) h3 h4 (e, e)
  have cut : Action.Legal cap (.cut 0 2 m) (newView N (0 : Fin 4)) := by
    refine ⟨by decide, by simp [newView, onePile], by omega, ?_⟩
    simp [newView, onePile]; omega
  have ne : ∀ {l : List (Option ℕ)} {n}, l.length = n → 2 ≤ n → l ≠ [] := fun h k e => by simp [e] at h; omega
  constructor
  · refine ⟨cut, ?_⟩
    change Script.Legal cap _ D₀
    simp only [Script.legal_append]
    exact ⟨p₀.1, t₀.1, p₁.1, t₁.1, p₂.1, ⟨by decide, ne p₂.2.1 h3.1, ne p₂.2.2.1 h4.1⟩, trivial⟩
  · intro i hi
    change Script.view _ D₀ i = []
    simp only [Script.view_append]
    change doStack 0 2 _ i = []
    by_cases i2 : i = 2
    · subst i2; simp [doStack]
    · simp only [doStack, update_of_ne i2, update_of_ne hi]; exact p₂.2.2.2 i hi i2

/-! ### The numbers -/

/-- The first exchange, against the worst second one: all splits and cuts that are off by at most `e`. -/
def FirstOk (e N : ℕ) (ν y : ℚ) : Prop := ∀ i ≤ 2 * e, ∀ j ≤ 2 * e, ∀ k ≤ 2 * e,
  let m := (N + 1) / 2 - e + i
  let a := (m + 1) / 2 - e + j
  let c := (N - m) / 2 - e + k
  let X := tradeFront N m a c 7 (7230 / 10000) (secondOf m) (secondOf (N - m))
  1 < X ∧ (X - 1) * (oneCard (corner e N (a + c)) + ν) ≤ (2 * y) ^ 2

/-- No second exchange is worse than `corner`. -/
def SecondOk (e N : ℕ) : Prop := ∀ i ≤ 4 * e + 1, ∀ j ≤ 2 * e, ∀ k ≤ 2 * e,
  let m := N / 2 - 2 * e + i
  let T := tradeTable N m ((m + 1) / 2 - e + j) ((N - m) / 2 - e + k)
  let C := corner e N m
  LeavesAtMost (cross C ^ 2) (fourPiles C) T

instance (e N : ℕ) (ν y : ℚ) : Decidable (FirstOk e N ν y) := by unfold FirstOk; infer_instance
instance (e N : ℕ) : Decidable (SecondOk e N) := by unfold SecondOk; infer_instance

lemma cut_share {s : ℕ} (hs : 23 ≤ s) (t : ℕ) : (2 * t * (s - t) / (s * (s - 1)) : ℚ) ≤ (7230 / 10000) ^ 2 := by
  have hs : (23 : ℚ) ≤ s := by exact_mod_cast hs
  have : (0 : ℚ) < s * (s - 1) := mul_pos (by linarith) (by linarith)
  rw [div_le_iff₀ this]
  nlinarith [sq_nonneg (s - 2 * t : ℚ)]

/-- Every count of the player is off by at most `e`: `m` cards in the first half; `a` of them and `c` of the others in the first pile after the first
swap; `a'` and `c'` after the second. -/
structure Miscount (e N m a c a' c' : ℕ) : Prop where
  split : Off e ((N + 1) / 2) m
  keep : Off e ((m + 1) / 2) a
  get : Off e ((N - m) / 2) c
  keep' : Off e ((a + c + 1) / 2) a'
  get' : Off e ((N - (a + c)) / 2) c'

section OneDeck

variable {e N m a c a' c' M : ℕ} {ν y T ε : ℚ}

/-- The sizes of all piles. -/
lemma Miscount.sizes (h : Miscount e N m a c a' c') (e2 : e ≤ 2) (hN : 51 ≤ N ∧ N ≤ 100) :
    (23 ≤ m ∧ m ≤ 52 ∧ 23 ≤ N - m ∧ N - m ≤ 52) ∧ (0 < a ∧ a < m ∧ 0 < c ∧ c < N - m) ∧
      (2 ≤ a + c ∧ a + c ≤ (N + 1) / 2 + 2 * e ∧ 2 ≤ N - (a + c) ∧ N - (a + c) ≤ (N + 1) / 2 + 2 * e) ∧
      (0 < a' ∧ a' < a + c ∧ 0 < c' ∧ c' < N - (a + c)) ∧
      2 ≤ a' + c' ∧ a' + c' ≤ (N + 1) / 2 + 2 * e ∧ 2 ≤ N - (a' + c') ∧ N - (a' + c') ≤ (N + 1) / 2 + 2 * e := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h10⟩⟩ := h
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma Miscount.plays (h : Miscount e N m a c a' c') (e2 : e ≤ 2) (hN : 51 ≤ N ∧ N ≤ 100) : (miscounted m a c a' c' 7 (11, 11) 7).Plays 54 N 0 0 := by
  obtain ⟨⟨s1, s2, s3, s4⟩, ⟨a1, a2, a3, a4⟩, ⟨p1, p2, p3, p4⟩, ⟨b1, b2, b3, b4⟩, q1, q2, q3, q4⟩ := h.sizes e2 hN
  have top : (N + 1) / 2 + 2 * e ≤ 54 := by omega
  exact miscounted_plays ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨a1, a2⟩ ⟨a3, a4⟩ ⟨p1, p2.trans top⟩ ⟨p3, p4.trans top⟩ ⟨b1, b2⟩ ⟨b3, b4⟩
    ⟨q1, q2.trans top⟩ ⟨q3, q4.trans top⟩

lemma Miscount.first (h : Miscount e N m a c a' c') (e2 : e ≤ 2) (hN : 51 ≤ N) (first : FirstOk e N ν y) :
    let X := tradeFront N m a c 7 (7230 / 10000) (secondOf m) (secondOf (N - m))
    1 < X ∧ (X - 1) * (oneCard (corner e N (a + c)) + ν) ≤ (2 * y) ^ 2 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, -, -⟩ := h
  have x := first (m - ((N + 1) / 2 - e)) (by omega) (a - ((m + 1) / 2 - e)) (by omega) (c - ((N - m) / 2 - e)) (by omega)
  simpa only [show (N + 1) / 2 - e + (m - ((N + 1) / 2 - e)) = m by omega, show (m + 1) / 2 - e + (a - ((m + 1) / 2 - e)) = a by omega,
    show (N - m) / 2 - e + (c - ((N - m) / 2 - e)) = c by omega] using x

lemma Miscount.second (h : Miscount e N m a c a' c') (e2 : e ≤ 2) (hN : 51 ≤ N) (second : SecondOk e N) :
    LeavesAtMost (cross (corner e N (a + c)) ^ 2) (fourPiles (corner e N (a + c))) (tradeTable N (a + c) a' c') := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h10⟩⟩ := h
  have w := second (a + c - (N / 2 - 2 * e)) (by omega) (a' - ((a + c + 1) / 2 - e)) (by omega) (c' - ((N - (a + c)) / 2 - e)) (by omega)
  simpa only [show N / 2 - 2 * e + (a + c - (N / 2 - 2 * e)) = a + c by omega, show (a + c + 1) / 2 - e + (a' - ((a + c + 1) / 2 - e)) = a' by omega,
    show (N - (a + c)) / 2 - e + (c' - ((N - (a + c)) / 2 - e)) = c' by omega] using w

lemma front_ok {s t : ℕ} (h1 : 23 ≤ s) (h2 : s ≤ 52) (h3 : t ≤ s) : PileFront s t 7 (7230 / 10000) (secondOf s) :=
  ⟨by omega, h3, cut_share h1 t, secondOf_ok s h2 h1⟩

lemma secondOf_nonneg (s : ℕ) : 0 ≤ secondOf s := by unfold secondOf; positivity

/-- The routine for one deck, from its numbers: 7, 11 and 7 riffles, every count off by at most `e`; no pile gets more than `M` cards. -/
theorem Miscount.near (h : Miscount e N m a c a' c') (e2 : e ≤ 2) (hN : 51 ≤ N ∧ N ≤ 100) (hM : (N + 1) / 2 + 2 * e ≤ M)
    (norm : RifflesLeave 54 7 ν) (ν01 : 0 ≤ ν ∧ ν ≤ 1) (y0 : 0 ≤ y) (first : FirstOk e N ν y) (second : SecondOk e N)
    (mid : rifflePassTV M 11 ≤ T) (sum : 2 * T + y ≤ ε) : (miscounted m a c a' c' 7 (11, 11) 7).tv N 0 0 ≤ ε := by
  obtain ⟨⟨s1, s2, s3, s4⟩, ⟨a1, a2, a3, a4⟩, ⟨p1, p2, p3, p4⟩, ⟨b1, b2, b3, b4⟩, q1, q2, q3, q4⟩ := h.sizes e2 hN
  have top : (N + 1) / 2 + 2 * e ≤ 54 := by omega
  obtain ⟨x1, x2⟩ := h.first e2 hN.1 first
  obtain ⟨q, w⟩ := (h.second e2 hN.1 second).leaves
  have both : rifflePassTV (a + c) ((11, 11) : ℕ × ℕ).1 + rifflePassTV (N - (a + c)) ((11, 11) : ℕ × ℕ).2 ≤ 2 * T := by
    have := (rifflePassTV_mono (two_pos.trans_le p1) (p2.trans hM) 11).trans mid
    have := (rifflePassTV_mono (two_pos.trans_le p3) (p4.trans hM) 11).trans mid
    linarith
  rw [oneCard] at x2
  have n : TradeNumbers 54 ν N m a c a' c' 7 (7230 / 10000) (secondOf m) (secondOf (N - m)) _ y q :=
    ⟨by norm_num, ⟨secondOf_nonneg _, secondOf_nonneg _⟩, y0, ν01, by omega, by omega, q2.trans top, q4.trans top, by omega, by omega, w, x1, by push_cast at x2 ⊢; exact x2⟩
  refine (miscounted_near n norm (front_ok s1 s2 a2.le) (front_ok s3 s4 a4.le) (by omega) a2.le (by omega) b2.le (by omega) both (h.plays e2 hN)).trans ?_
  exact_mod_cast sum

end OneDeck

/-- What the decks of `lo` to `hi` cards need. -/
def AllOk (e lo hi : ℕ) (y : ℚ) : Prop := ∀ N ≤ hi, lo ≤ N → FirstOk e N (8620700 / 10 ^ 10) y ∧ SecondOk e N

instance (e lo hi : ℕ) (y : ℚ) : Decidable (AllOk e lo hi y) := inferInstanceAs (Decidable (∀ _ ≤ _, _))

end Shufflemath.HumanTime
