module

public import Shufflemath.HumanTime.HalfDeck
public import Shufflemath.HumanTime.UnevenNumbers

@[expose] public section

/-!
# Two halves without exact counts

`trade N m a c` is the exchange of a player who does not count: the first pile of `m` cards is cut after `a` cards, the second after `c`; the two top parts
become the first pile, of `a + c` cards, the two bottom parts the second.  `miscounted` is the routine with two such exchanges, and `miscounted_near` its
distance from uniform.
-/

namespace Shufflemath.HumanTime

open Finset Equiv Function FiniteDeck

variable {N m a c : ℕ}

/-- Where the card at place `x` comes from. -/
def tradeFrom (m a c x : ℕ) : ℕ := if x < a then x else if x < a + c then x - a + m else if x < m + c then x - c else x

/-- Where the card at place `y` goes. -/
def tradeTo (m a c y : ℕ) : ℕ := if y < a then y else if y < m then y + c else if y < m + c then y - m + a else y

/-- The exchange: place `x` gets the card from `tradeFrom m a c x`. -/
def trade (N m a c : ℕ) (ha : a ≤ m) (hc : m + c ≤ N) : Perm (Fin N) where
  toFun x := ⟨tradeFrom m a c x, by have := x.isLt; unfold tradeFrom; split_ifs <;> omega⟩
  invFun y := ⟨tradeTo m a c y, by have := y.isLt; unfold tradeTo; split_ifs <;> omega⟩
  left_inv x := Fin.ext (by simp only [tradeFrom, tradeTo]; split_ifs <;> omega)
  right_inv y := Fin.ext (by simp only [tradeFrom, tradeTo]; split_ifs <;> omega)

variable (ha : a ≤ m) (hc : m + c ≤ N)

lemma trade_val (x : Fin N) : (trade N m a c ha hc x : ℕ) = tradeFrom m a c x := rfl

lemma trade_inv_val (y : Fin N) : ((trade N m a c ha hc)⁻¹ y : ℕ) = tradeTo m a c y := rfl

/-- The table of counts: `a` stay, `c` come. -/
def tradeTable (N m a c : ℕ) (i j : Fin 2) : ℕ := if i = 0 then if j = 0 then a else c else if j = 0 then m - a else N - m - c

lemma trade_table (i j : Fin 2) : room (fun x => (half N (a + c) ((trade N m a c ha hc)⁻¹ x), half N m x)) (i, j) = tradeTable N m a c i j := by
  have v := trade_inv_val (N := N) ha hc
  fin_cases i <;> fin_cases j
  · refine (room_places 0 (b := a) (by omega) fun x => ?_).trans (by simp [tradeTable])
    simp only [half, v, tradeTo, Prod.mk.injEq]; split_ifs <;> simp <;> omega
  · refine (room_places m (b := m + c) (by omega) fun x => ?_).trans (by simp [tradeTable])
    simp only [half, v, tradeTo, Prod.mk.injEq]; split_ifs <;> simp <;> omega
  · refine (room_places a (b := m) (by omega) fun x => ?_).trans (by simp [tradeTable])
    simp only [half, v, tradeTo, Prod.mk.injEq]; split_ifs <;> simp <;> omega
  · refine (room_places (m + c) (b := N) le_rfl fun x => ?_).trans (by simp [tradeTable]; omega)
    have := x.isLt
    simp only [half, v, tradeTo, Prod.mk.injEq]; split_ifs <;> simp <;> omega

/-- Reordering the parts of the first pile stays inside the piles behind the exchange. -/
lemma trade_left (hs : ∑ i, caps N m i = N) {q : Perm (Fin (caps N m 0))} (hq : q ∈ slices (caps N m 0) a) (x : Fin N) (hx : a + c ≤ (x : ℕ)) :
    a + c ≤ ((trade N m a c ha hc)⁻¹ (embedOneDeck N 2 (caps N m) hs 0 q (trade N m a c ha hc x)) : ℕ) := by
  have hm : m ≤ N := by omega
  have t := trade_val ha hc x
  by_cases h : (x : ℕ) < m + c
  · have t : (trade N m a c ha hc x : ℕ) = x - c := by rw [t, tradeFrom]; split_ifs <;> omega
    have lt : (trade N m a c ha hc x : ℕ) < m := by omega
    have e : embedOneDeck N 2 (caps N m) hs 0 q (trade N m a c ha hc x) = Fin.castLE hm (q ⟨_, lt⟩) := embed_left hs q ⟨_, lt⟩ hm
    have d := hq ⟨_, lt⟩
    have l : (q ⟨_, lt⟩ : ℕ) < m := (q ⟨_, lt⟩).isLt
    rw [e, trade_inv_val]
    simp only [Fin.val_castLE, tradeTo] at d ⊢
    split_ifs <;> omega
  · have t : trade N m a c ha hc x = x := Fin.ext (by rw [t, tradeFrom]; split_ifs <;> omega)
    have e : embedOneDeck N 2 (caps N m) hs 0 q x = x := by
      rw [show x = ⟨m + (⟨x - m, by omega⟩ : Fin (N - m)), by simp; omega⟩ by ext; simp; omega]
      exact embed_left_right hs q _ hm
    rw [t, e, trade_inv_val, tradeTo]; split_ifs <;> omega

/-- The same for the second pile. -/
lemma trade_right (hs : ∑ i, caps N m i = N) {q : Perm (Fin (caps N m 1))} (hq : q ∈ slices (caps N m 1) c) (x : Fin N) (hx : a + c ≤ (x : ℕ)) :
    a + c ≤ ((trade N m a c ha hc)⁻¹ (embedOneDeck N 2 (caps N m) hs 1 q (trade N m a c ha hc x)) : ℕ) := by
  have hm : m ≤ N := by omega
  have t := trade_val ha hc x
  by_cases h : (x : ℕ) < m + c
  · have lt : (trade N m a c ha hc x : ℕ) < m := by rw [t, tradeFrom]; split_ifs <;> omega
    have e : embedOneDeck N 2 (caps N m) hs 1 q (trade N m a c ha hc x) = trade N m a c ha hc x := embed_right_left hs q ⟨_, lt⟩ hm
    rw [e, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]; exact hx
  · have t : trade N m a c ha hc x = x := Fin.ext (by rw [t, tradeFrom]; split_ifs <;> omega)
    let j : Fin (N - m) := ⟨x - m, by omega⟩
    have e : embedOneDeck N 2 (caps N m) hs 1 q x = ⟨m + q j, by have := (q j).isLt; change _ < N - m at this; omega⟩ := by
      have : x = ⟨m + j, by have := j.isLt; omega⟩ := Fin.ext (by simp [j]; omega)
      conv_lhs => rw [this]
      exact embed_right hs q j hm
    have d : ¬ (q j : ℕ) < c := mt (hq j).mp (by simp [j]; omega)
    rw [t, e, trade_inv_val]
    simp only [tradeTo]
    split_ifs <;> omega

/-! ### By hand -/

section Hand

variable {ι : Type*} [DecidableEq ι] {A B C D : ι}

/-- Cut the piles `A` and `B` after `a` and `c` cards; top parts on `A`, bottom parts on `C`. -/
def tradeScript (A B C D : ι) (a c : ℕ) : Script ι := [.cut B D c, .cut A C a, .stack A B, .stack C D]

lemma do_trade (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) (hm : m ≤ N) (h : a + c ≤ N) (σ : Deck N)
    (f : (ι → List ℕ) → ℝ) : (tradeScript A B C D a c).expect f (halves hm A B σ) = f (halves h A C (σ * trade N m a c ha hc)) := by
  have top : (List.ofFn fun i : Fin (a + c) => ((σ * trade N m a c ha hc) (Fin.castLE h i) : ℕ)) =
      (List.ofFn fun i : Fin m => (σ (Fin.castLE hm i) : ℕ)).take a ++ (List.ofFn fun j : Fin (N - m) => (σ ⟨m + j, by omega⟩ : ℕ)).take c := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, List.getElem_append, List.getElem_take, List.length_take, List.length_ofFn, Perm.mul_apply]
    split
    · refine congrArg (fun x => (σ x : ℕ)) (Fin.ext ?_)
      rw [trade_val]; simp only [Fin.val_castLE, tradeFrom]; split_ifs <;> omega
    · refine congrArg (fun x => (σ x : ℕ)) (Fin.ext ?_)
      rw [trade_val]; simp only [Fin.val_castLE, tradeFrom]; split_ifs <;> omega
  have low : (List.ofFn fun j : Fin (N - (a + c)) => ((σ * trade N m a c ha hc) ⟨a + c + j, by omega⟩ : ℕ)) =
      (List.ofFn fun i : Fin m => (σ (Fin.castLE hm i) : ℕ)).drop a ++ (List.ofFn fun j : Fin (N - m) => (σ ⟨m + j, by omega⟩ : ℕ)).drop c := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, List.getElem_append, List.getElem_drop, List.length_drop, List.length_ofFn, Perm.mul_apply]
    split
    · refine congrArg (fun x => (σ x : ℕ)) (Fin.ext ?_)
      rw [trade_val]; simp only [Fin.val_castLE, tradeFrom]; split_ifs <;> omega
    · refine congrArg (fun x => (σ x : ℕ)) (Fin.ext ?_)
      rw [trade_val]; simp only [tradeFrom]; split_ifs <;> omega
  simp only [tradeScript, Script.expect]
  refine congrArg f (funext fun x => ?_)
  rw [halves, halves, top, low]
  simp only [doStack, doCut, onePile, update_apply]
  by_cases xA : x = A
  · subst xA; simp [hAB, hAC, hAD, hAB.symm, hAC.symm, hAD.symm, hBD, hBC]
  by_cases xB : x = B
  · subst xB; simp [hAB.symm, hBC, hBD, hAB, hBC.symm]
  by_cases xC : x = C
  · subst xC; simp [hAC.symm, hBC.symm, hCD, hCD.symm, hBD, hBD.symm, hAC, hBC, hAB, hAB.symm, hAD.symm, hAD]
  by_cases xD : x = D
  · subst xD; simp [hAD.symm, hBD.symm, hCD.symm, hCD]
  · simp [xA, xB, xC, xD]

end Hand

/-! ### The routine -/

/-- Cut after `m` cards.  Riffle both piles `r` times, exchange with cuts after `a` and `c` cards, riffle `b` times, exchange with cuts after `a'` and `c'` cards,
riffle `e` times, and put the piles together. -/
def miscounted (m a c a' c' r : ℕ) (b : ℕ × ℕ) (e : ℕ) : Script (Fin 4) :=
  .cut 0 2 m :: (phase 0 2 (r, r) ++ (tradeScript 0 2 1 3 a c ++ (phase 0 1 b ++ (tradeScript 0 1 2 3 a' c' ++ (phase 0 2 (e, e) ++ [.stack 0 2])))))

/-- What bounds the likelihood in front of the second phase, squared. -/
def tradeFront (N m a c r : ℕ) (v z z' : ℚ) : ℚ :=
  (1 + (m * v / (2 * 2 ^ r) + z) ^ 2) * (1 + ((N - m : ℕ) * v / (2 * 2 ^ r) + z') ^ 2) * crowdOf (tradeTable N m a c)

/-- What the certificate needs: `ν` for the last riffles, of at most `S` cards, `l` for the second exchange, `y` for both ends.  `q` is for `Leaves`. -/
def TradeNumbers (S : ℕ) (ν : ℚ) (N m a c a' c' r : ℕ) (v z z' l y : ℚ) (q : Fin 6 → ℚ) : Prop :=
  0 ≤ v ∧ (0 ≤ z ∧ 0 ≤ z') ∧ 0 ≤ y ∧ (0 ≤ ν ∧ ν ≤ 1) ∧ 0 < a' + c' ∧ a' + c' < N ∧ a' + c' ≤ S ∧ N - (a' + c') ≤ S ∧ 0 < a + c ∧ a + c < N ∧
    Leaves (tradeTable N (a + c) a' c') l (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) ∧
    1 < tradeFront N m a c r v z z' ∧ (tradeFront N m a c r v z z' - 1) * (l + ν) ≤ (2 * y) ^ 2

instance (S : ℕ) (ν : ℚ) (N m a c a' c' r : ℕ) (v z z' l y : ℚ) (q : Fin 6 → ℚ) : Decidable (TradeNumbers S ν N m a c a' c' r v z z' l y q) := by
  unfold TradeNumbers; infer_instance

variable {a' c' r e S : ℕ} {b : ℕ × ℕ} {v z z' l y t ν : ℚ} {q : Fin 6 → ℚ}

/-- `c` riffles of `S` cards leave at most the share `ν` of the mean square of a statistic of mean 0. -/
def RifflesLeave (S c : ℕ) (ν : ℚ) : Prop :=
  ∀ f : Perm (Fin S) → ℝ, ∑ σ, push (fun q => dens S c q - 1) f σ ^ 2 ≤ (ν : ℝ) * ∑ σ, f σ ^ 2

lemma trade_before (hc : m + c ≤ N) (ha : a ≤ m) : ∑ j, cardsBefore (tradeTable N m a c) j = N := by
  simp only [cardsBefore, tradeTable, Fin.sum_univ_two]; simp; omega

lemma TradeNumbers.ends (h : TradeNumbers S ν N m a c a' c' r v z z' l y q) (norm : RifflesLeave S e ν) (p₀ : PileFront m a r v z) (p₁ : PileFront (N - m) c r v z') (hm : m ≤ N)
    (ha : a ≤ m) (hc : m + c ≤ N) (ha' : a' ≤ a + c) (hc' : a + c + c' ≤ N) (h₂ : a' + c' ≤ N) :
    Ends N m (a + c) (a' + c') a c r e hm h₂ (trade N m a c ha hc) (trade N (a + c) a' c' ha' hc') (tradeFront N m a c r v z z' : ℚ) (l : ℚ) (ν : ℚ) where
  first := by
    have x := ahead_sq p₀.1 p₀.2.1 r h.1 h.2.1.1 p₀.2.2.1 p₀.2.2.2
    have y := ahead_sq p₁.1 p₁.2.1 r h.1 h.2.1.2 p₁.2.2.1 p₁.2.2.2
    rw [crowd_eq (trade_table ha hc) (trade_before hc ha), tradeFront, Rat.cast_mul, Rat.cast_mul]
    have f0 : (0 : ℝ) ≤ (crowdOf (tradeTable N m a c) : ℚ) := by exact_mod_cast (by unfold crowdOf; positivity : (0 : ℚ) ≤ crowdOf (tradeTable N m a c))
    exact mul_le_mul_of_nonneg_right (mul_le_mul x y (avg_sq_nonneg _) ((avg_sq_nonneg _).trans x)) f0
  X1 := by exact_mod_cast h.2.2.2.2.2.2.2.2.2.2.2.1
  part₀ q hq x hx := trade_left ha hc _ hq x hx
  part₁ q hq x hx := trade_right ha hc _ hq x hx
  route := exchange_small (trade_table ha' hc') h.2.2.2.2.2.2.2.2.2.2.1
  l0 := by
    obtain ⟨go, back, one, -⟩ := h.2.2.2.2.2.2.2.2.2.2.1
    exact_mod_cast (mul_nonneg go.2.1 back.2.1).trans one
  ν0 := by exact_mod_cast h.2.2.2.1.1
  ν1 := by exact_mod_cast h.2.2.2.1.2
  last i := by
    obtain ⟨-, -, -, pos, p, lt, f, f', -⟩ := h
    have ν0 : (0 : ℝ) ≤ ν := by exact_mod_cast pos.1
    fin_cases i
    · exact keeps_of_norm (s := a' + c') p f ν0 norm _
    · exact keeps_of_norm (s := N - (a' + c')) (by omega) f' ν0 norm _

/-- **The routine with counts that are off**: its distance from uniform. -/
theorem miscounted_near {cap : ℕ} (h : TradeNumbers S ν N m a c a' c' r v z z' l y q) (norm : RifflesLeave S e ν) (p₀ : PileFront m a r v z) (p₁ : PileFront (N - m) c r v z')
    (hm : m ≤ N) (ha : a ≤ m) (hc : m + c ≤ N) (ha' : a' ≤ a + c) (hc' : a + c + c' ≤ N)
    (mid : rifflePassTV (a + c) b.1 + rifflePassTV (N - (a + c)) b.2 ≤ t) (hp : (miscounted m a c a' c' r b e).Plays cap N 0 0) :
    (miscounted m a c a' c' r b e).tv N 0 0 ≤ (t + y : ℚ) := by
  have h₂ : a' + c' ≤ N := h.2.2.2.2.2.1.le
  have h₁ : a + c < N := h.2.2.2.2.2.2.2.2.2.1
  refine hp.tv_le fun E _ => ?_
  have near := three_phases (h.ends norm p₀ p₁ hm ha hc ha' hc' h₂) h₁ h.2.2.2.2.2.2.2.2.1 (b := b) (y := (y : ℝ)) (by exact_mod_cast h.2.2.1)
    (by exact_mod_cast h.2.2.2.2.2.2.2.2.2.2.2.2) (g := fun τ : Deck N => if E (deck τ) then (1 : ℝ) else 0) (within_event E) 1
  rw [avg_event] at near
  change _ ≤ Script.expect _ _ (doCut 0 2 m (newDeck N 0))
  rw [do_split (by decide) hm, Script.expect_append, phase_eq (by decide) hm (twoPilePartition_sum N m hm)]
  have run : ∀ σ : Deck N, Script.expect (tradeScript (0 : Fin 4) 2 1 3 a c ++ (phase 0 1 b ++ (tradeScript 0 1 2 3 a' c' ++ (phase 0 2 (e, e) ++ [.stack 0 2]))))
      (fun S => if E (S 0) then (1 : ℝ) else 0) (halves hm 0 2 σ) =
      ex (phaseKernel (twoPilePartition_sum N (a + c) h₁.le) b (σ * trade N m a c ha hc)) fun σ =>
        ex (phaseKernel (twoPilePartition_sum N (a' + c') h₂) (e, e) (σ * trade N (a + c) a' c' ha' hc')) fun τ => if E (deck τ) then (1 : ℝ) else 0 := fun σ => by
    rw [Script.expect_append, do_trade ha hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hm h₁.le,
      Script.expect_append, phase_eq (by decide) h₁.le (twoPilePartition_sum N (a + c) h₁.le)]
    refine congrArg _ (funext fun σ => ?_)
    rw [Script.expect_append, do_trade ha' hc' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₁.le h₂,
      Script.expect_append, phase_eq (by decide) h₂ (twoPilePartition_sum N (a' + c') h₂)]
    refine congrArg _ (funext fun σ => ?_)
    change (if E (doStack 0 2 (halves h₂ 0 2 σ) 0) then (1 : ℝ) else 0) = _
    rw [do_join (by decide) h₂, onePile_same]
  refine le_of_le_of_eq ?_ (congrArg (ex _) (funext fun σ => (run σ).symm))
  have mid : ((phaseTV N (a + c) b : ℚ) : ℝ) ≤ (t : ℚ) := Rat.cast_le.mpr mid
  rw [Rat.cast_add]
  linarith [(abs_le.mp near).1]

/-- **54 cards, every count off by up to two, in the worst way found**: 7, 11 and 7 riffles still come within 1/3. -/
theorem miscounted_54 : (miscounted 29 17 10 16 11 7 (11, 11) 7).tv 54 0 0 ≤ (1 / 3 : ℚ) := by
  have n : TradeNumbers 54 (8620700 / 10 ^ 10) 54 29 17 10 16 11 7 (709/1000) (96/1000) (96/1000) (3430/100000) (3135/10000) ![1852/10000,1/4,1/9,1852/10000,1/4,1/9] := by decide +kernel
  have p : PileFront 29 17 7 (709/1000) (96/1000) ∧ PileFront 25 10 7 (709/1000) (96/1000) := by
    unfold PileFront; simp only [meanSq, secondOrder, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have m : rifflePassTV 27 11 ≤ 8 / 1000 := by riffle_numbers
  have := miscounted_near (cap := 50) (b := (11, 11)) (t := 16 / 1000) n riffle_54 p.1 p.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num at m ⊢; linarith) ⟨by decide +kernel, by decide +kernel⟩
  exact this.trans (Rat.cast_le.mpr (by norm_num))

end Shufflemath.HumanTime
