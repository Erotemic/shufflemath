module

public import Shufflemath.HumanTime.TwoPiles

@[expose] public section

/-!
# Riffle one end of the deck, then the other

The deck lies still.  Riffle its first `s` cards, then its last `s`, then its first `s` again: between two phases one cut and one stack move the
border by two cards, and no packet passes another.  Read from the other end, a riffle is a riffle (`riffle_turn`), so every phase is one of the first
`s` cards if the deck is turned round between phases: `turning_eq`.
-/

namespace Shufflemath.HumanTime

open Function Equiv FiniteDeck

/-! ### A riffle from the other end -/

lemma coin_snoc (s : ℕ) (F : List Bool → ℝ) :
    coin (s + 1) F = (coin s (fun w => F (w ++ [false])) + coin s fun w => F (w ++ [true])) / 2 := by
  induction s generalizing F with
  | zero => rfl
  | succ s ih =>
    rw [coin, ih fun w => F (false :: w), ih fun w => F (true :: w)]
    simp only [coin, List.cons_append]; ring

/-- The word read from the other end. -/
def turnWord (w : List Bool) : List Bool := (w.map not).reverse

lemma coin_turn (s : ℕ) (F : List Bool → ℝ) : coin s (fun w => F (turnWord w)) = coin s F := by
  induction s generalizing F with
  | zero => rfl
  | succ s ih =>
    have e : ∀ b w, turnWord (b :: w) = turnWord w ++ [!b] := fun b w => by simp [turnWord]
    rw [coin_snoc s F, coin]
    simp only [e]
    rw [ih fun w => F (w ++ [!false]), ih fun w => F (w ++ [!true]), add_comm]; rfl

lemma count_turn (b : Bool) (w : List Bool) : (turnWord w).count b = w.count (!b) := by
  rw [turnWord, List.count_reverse, ← List.count_map_of_injective w not Bool.not_injective (!b), Bool.not_not]

lemma riffle_turn {α : Type*} {w : List Bool} {l : List α} (h : w.length = l.length) : riffle w l.reverse = (riffle (turnWord w) l).reverse := by
  have h' : (turnWord w).length = l.length := by simpa [turnWord] using h
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · obtain ⟨u, b, v, rfl, rfl⟩ : ∃ u b v, w = u ++ b :: v ∧ u.length = i :=
      ⟨w.take i, _, w.drop (i + 1), split_word hi, by rw [List.length_take]; omega⟩
    have e : turnWord (u ++ b :: v) = turnWord v ++ (!b) :: turnWord u := by simp [turnWord]
    have lv : (turnWord v).length = v.length := by simp [turnWord]
    have cu := count_false_add_true u
    have cv := count_false_add_true v
    simp only [List.length_append, List.length_cons] at h
    rw [riffle_getElem? _ _ _ _ (by simp; omega), List.getElem?_reverse (by
        have := count_false_add_true (u ++ b :: v)
        rw [source]; cases b <;> simp at * <;> omega),
      List.getElem?_reverse (by rw [length_riffle h', ← h]; omega), length_riffle h',
      show l.length - 1 - u.length = (turnWord v).length by omega, e, riffle_getElem? _ _ _ _ (by rw [← e, h'])]
    congr 1
    simp only [source]
    cases b <;> simp [count_turn] <;> omega
  · rw [List.getElem?_eq_none, List.getElem?_eq_none]
    · rw [List.length_reverse, length_riffle h']; omega
    · rw [length_riffle (by simpa using h), List.length_reverse]; omega

/-- Three piles read from the other end, the first in the middle. -/
def turned (S : Fin 3 → List ℕ) : Fin 3 → List ℕ := ![(S 2).reverse, (S 0).reverse, (S 1).reverse]

lemma turned_update (S : Fin 3 → List ℕ) (l : List ℕ) : turned (update S 0 l) = update (turned S) 1 l.reverse := by
  funext x; fin_cases x <;> simp [turned]

lemma expect_turned (r : ℕ) (f : (Fin 3 → List ℕ) → ℝ) (S : Fin 3 → List ℕ) :
    Script.expect (List.replicate r (.riffle 1)) f (turned S) = Script.expect (List.replicate r (.riffle 0)) (fun S => f (turned S)) S := by
  induction r generalizing S with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, List.replicate_succ, Script.expect, Script.expect, ← funext ih]
    generalize Script.expect (List.replicate r (.riffle 1)) f = g
    have e : turned S 1 = (S 0).reverse := rfl
    simp only [Action.expect, e, List.length_reverse]
    rw [← coin_turn (S 0).length fun w => g (turned (update S 0 (riffle w (S 0))))]
    exact coin_congr fun w hw => by rw [turned_update, riffle_turn hw]

/-! ### The script -/

/-- Riffle the pile at the front (`false`) or at the back (`true`), move the border, and so on. -/
def turningRounds (s : ℕ) : Bool → ℕ → List ℕ → Script (Fin 3)
  | false, r, [] => List.replicate r (.riffle 0) ++ [.stack 0 2]
  | true, r, [] => List.replicate r (.riffle 1) ++ [.stack 0 1]
  | false, r, r' :: rs => List.replicate r (.riffle 0) ++ (.cut 0 1 2 :: .stack 1 2 :: turningRounds s true r' rs)
  | true, r, r' :: rs => List.replicate r (.riffle 1) ++ (.cut 1 2 (s - 2) :: .stack 0 1 :: turningRounds s false r' rs)

/-- `s + 2` cards: the first `s`, the last `s`, and so on. -/
def turning (s r : ℕ) (rs : List ℕ) : Script (Fin 3) := .cut 0 2 s :: turningRounds s false r rs

variable {s : ℕ}

/-- The deck with its riffled pile at the front or at the back. -/
def ends (s : ℕ) : Bool → Deck (s + 2) → Fin 3 → List ℕ
  | false, σ => halves (Nat.le_add_right s 2) 0 2 σ
  | true, σ => turned (halves (Nat.le_add_right s 2) 0 2 σ)

lemma deck_parts {N m : ℕ} (hm : m ≤ N) (σ : Deck N) : (deck σ).take m = (List.ofFn fun i : Fin m => (σ (Fin.castLE hm i) : ℕ)) ∧
    (deck σ).drop m = List.ofFn fun j : Fin (N - m) => (σ ⟨m + j, by omega⟩ : ℕ) :=
  ⟨List.ext_getElem (by simp [deck, hm]) fun i h1 h2 => by simp [deck], List.ext_getElem (by simp [deck]) fun i h1 h2 => by simp [deck]⟩

lemma halves_deck (σ : Deck (s + 2)) : halves (Nat.le_add_right s 2) (0 : Fin 3) 2 σ = ![(deck σ).take s, [], (deck σ).drop s] := by
  obtain ⟨a, b⟩ := deck_parts (Nat.le_add_right s 2) σ
  rw [a, b, halves]
  generalize List.ofFn _ = x, List.ofFn _ = y
  funext i; fin_cases i <;> simp [onePile]

lemma deck_rev (σ : Deck (s + 2)) : deck (σ * Fin.revPerm) = (deck σ).reverse :=
  List.ext_getElem (by simp [deck]) fun i h1 h2 => by
    simp only [deck, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, Perm.mul_apply, Fin.revPerm_apply]
    congr 2; ext; simp only [Fin.val_rev]; omega

lemma length_deck (σ : Deck (s + 2)) : (deck σ).length = s + 2 := List.length_ofFn

lemma to_back (h2 : 2 ≤ s) (σ : Deck (s + 2)) : doStack 1 2 (doCut 0 1 2 (ends s false σ)) = ends s true (σ * Fin.revPerm) := by
  have l := length_deck σ
  rw [ends, ends, halves_deck, halves_deck, deck_rev]
  generalize deck σ = D at *
  have a : (D.take s).take 2 = (D.reverse.drop s).reverse := by
    rw [List.drop_reverse, List.reverse_reverse, List.take_take]; congr 1; omega
  have b : (D.take s).drop 2 ++ D.drop s = (D.reverse.take s).reverse := by
    rw [List.take_reverse, List.reverse_reverse, show D.length - s = 2 by omega]
    conv_rhs => rw [← List.take_append_drop s D, List.drop_append_of_le_length (by simp; omega)]
  funext x; fin_cases x <;> simp [turned, doStack, doCut, ← a, ← b]

lemma to_front (h2 : 2 ≤ s) (σ : Deck (s + 2)) : doStack 0 1 (doCut 1 2 (s - 2) (ends s true σ)) = ends s false (σ * Fin.revPerm) := by
  have l := length_deck σ
  rw [ends, ends, halves_deck, halves_deck, deck_rev]
  generalize deck σ = D at *
  have e : D.reverse = (D.drop s).reverse ++ (D.take s).reverse := by rw [← List.reverse_append, List.take_append_drop]
  have l1 : (D.drop s).reverse.length = 2 := by simp; omega
  have a : (D.drop s).reverse ++ (D.take s).reverse.take (s - 2) = D.reverse.take s := by
    rw [e, List.take_append, l1, List.take_of_length_le (l := (D.drop s).reverse) (by omega)]
  have b : (D.take s).reverse.drop (s - 2) = D.reverse.drop s := by
    rw [e, List.drop_append, l1, List.drop_of_length_le (l := (D.drop s).reverse) (by omega), List.nil_append]
  funext x; fin_cases x <;> simp only [turned, doStack, doCut] <;> simp [← a, ← b]

/-- **The script is a plan with one move**: turn the deck round. -/
theorem turning_eq (h2 : 2 ≤ s) (hs : ∑ i, caps (s + 2) s i = s + 2) (f : (Fin 3 → List ℕ) → ℝ) (rs : List ℕ) : ∀ b, ∃ π : Deck (s + 2), ∀ r σ,
    (turningRounds s b r rs).expect f (ends s b σ) =
      plan (fun σ => σ * Fin.revPerm) (passes hs 0) (fun τ => f (onePile 0 (deck (τ * π)))) (r :: rs) σ := by
  have hm := Nat.le_add_right s 2
  have rr : ∀ τ : Deck (s + 2), τ * Fin.revPerm * Fin.revPerm = τ := fun τ => by ext x; simp
  have front : ∀ r g σ, Script.expect (List.replicate r (.riffle 0)) g (ends s false σ) = ex (passes hs 0 r σ) fun τ => g (ends s false τ) :=
    fun r g σ => left_eq (by decide) hm hs r σ
  have back : ∀ r g σ, Script.expect (List.replicate r (.riffle 1)) g (ends s true σ) = ex (passes hs 0 r σ) fun τ => g (ends s true τ) :=
    fun r g σ => (expect_turned r g _).trans (front r _ σ)
  have last : ∀ τ : Deck (s + 2), doStack 0 2 (ends s false τ) = onePile 0 (deck τ) := do_join (by decide) hm
  have last' : ∀ τ : Deck (s + 2), doStack 0 1 (ends s true τ) = onePile 0 (deck (τ * Fin.revPerm)) := fun τ => by
    rw [ends, halves_deck, deck_rev]
    have : (deck τ).reverse = ((deck τ).drop s).reverse ++ ((deck τ).take s).reverse := by rw [← List.reverse_append, List.take_append_drop]
    rw [this]
    funext x; fin_cases x <;> simp [turned, doStack, onePile]
  induction rs with
  | nil =>
    rintro (_ | _)
    · refine ⟨Fin.revPerm, fun r σ => ?_⟩
      rw [turningRounds, Script.expect_append, front, plan]
      congr 1; funext τ
      rw [plan, rr]; exact congrArg f (last τ)
    · refine ⟨1, fun r σ => ?_⟩
      rw [turningRounds, Script.expect_append, back, plan]
      congr 1; funext τ
      rw [plan, mul_one]; exact congrArg f (last' τ)
  | cons r' rs ih =>
    rintro (_ | _)
    · obtain ⟨π, h⟩ := ih true
      refine ⟨π, fun r σ => ?_⟩
      rw [turningRounds, Script.expect_append, front, plan]
      congr 1; funext τ
      rw [← h r', ← to_back h2]; rfl
    · obtain ⟨π, h⟩ := ih false
      refine ⟨π, fun r σ => ?_⟩
      rw [turningRounds, Script.expect_append, back, plan]
      congr 1; funext τ
      rw [← h r', ← to_front h2]; rfl

end Shufflemath.HumanTime
