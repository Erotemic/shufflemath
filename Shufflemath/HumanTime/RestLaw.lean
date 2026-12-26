module

public import Shufflemath.HumanTime.PlaceLaw

@[expose] public section

/-!
# The law of places for a pile of `s` cards and two resting ones

Between phases the two resting cards change places with the last two of the pile (`trade`).  `cardRun` follows one place, `pairRun` two.
Both are programs on large numbers that the kernel runs in seconds, and `card_good` and `pair_good` say that they find the law.
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

variable {s K : ℕ}

/-- `ι` reorders the first `s` places. -/
def First (ι : Perm (Fin s) →* Perm (Fin (s + 2))) : Prop :=
  ∀ q (x : Fin (s + 2)), (ι q x : ℕ) = if h : (x : ℕ) < s then (q ⟨x, h⟩ : ℕ) else x

/-- The last two places of the pile and the two behind it. -/
def trade (s x : ℕ) : ℕ := if x < s - 2 then x else if x < s then x + 2 else x - 2

/-- Which passes come right behind an exchange (seen from the end): the first one of each phase. -/
def beats : List ℕ → List Bool
  | [] => []
  | 0 :: l => beats l
  | (r + 1) :: l => true :: (List.replicate r false ++ beats l)

/-! ### One place -/

/-- One pass on packed weights. -/
def cardStep (s W : ℕ) (b : Bool) (G : ℕ) : ℕ :=
  ∑ x ∈ range (s + 2), floorDigit s W G (if b then trade s x else x) * if x < s then numRow s W x else 2 ^ s * W ^ x

/-! ### Two places -/

/-- Two different places in the pile, the first one ahead; `d` are the weights. -/
def aheadSum (s A B : ℕ) (d : ℕ → ℕ → ℕ) : ℕ := ∑ x ∈ range s,
  ((1 + A * B) ^ x * ∑ j ∈ range (s - 1 - x), (1 + B) ^ j * B * 2 ^ (s - 2 - x - j) * d x (x + 1 + j) +
   (1 + A) ^ x * ∑ j ∈ range (s - 1 - x), 2 ^ j * B ^ (x + 1 + j) * (1 + B) ^ (s - 2 - x - j) * d x (x + 1 + j) +
   (1 + B) ^ x * A ^ (x + 1) * ∑ j ∈ range (s - 1 - x), (1 + A * B) ^ j * (1 + A) ^ (s - 2 - x - j) * d x (x + 1 + j) +
   A ^ x * 2 ^ x * ∑ j ∈ range (s - 1 - x), B ^ (x + 1 + j) * (1 + A) ^ j * (1 + A * B) ^ (s - 2 - x - j) * d x (x + 1 + j))

/-- All pairs of places. -/
def pairSum (s A B : ℕ) (d : ℕ → ℕ → ℕ) : ℕ :=
  aheadSum s A B d + aheadSum s B A (fun x y => d y x) + (∑ x ∈ range s, d x x * numRow s (A * B) x) +
  (∑ x ∈ range s, numRow s A x * (d x s * B ^ s + d x (s + 1) * B ^ (s + 1))) +
  (∑ x ∈ range s, numRow s B x * (d s x * A ^ s + d (s + 1) x * A ^ (s + 1))) +
  2 ^ s * (d s s * (A ^ s * B ^ s) + d s (s + 1) * (A ^ s * B ^ (s + 1)) + d (s + 1) s * (A ^ (s + 1) * B ^ s) +
    d (s + 1) (s + 1) * (A ^ (s + 1) * B ^ (s + 1)))

/-- The weight of `x, y`: row `x` first. -/
def pairDigit (s W G x y : ℕ) : ℕ := G / (W ^ (s + 2)) ^ x % W ^ (s + 2) / W ^ y % W / 2 ^ s

/-- One pass on packed weights. -/
def pairStep (s W : ℕ) (b : Bool) (G : ℕ) : ℕ :=
  pairSum s (W ^ (s + 2)) W fun x y => if b then pairDigit s W G (trade s x) (trade s y) else pairDigit s W G x y

/-- All passes. -/
def runBeats (step : Bool → ℕ → ℕ) (G : ℕ) : List Bool → ℕ
  | [] => G
  | b :: l => runBeats step (step b G) l

/-! ### They are right -/

/-- Where two places go, as a generating function. -/
def pairRow (s A B x y : ℕ) : ℕ :=
  if x < s then if y < s then if x < y then twoRow s A B x y else if y < x then twoRow s B A y x else numRow s (A * B) x
    else numRow s A x * B ^ y
  else if y < s then A ^ x * numRow s B y else 2 ^ s * (A ^ x * B ^ y)

lemma sum_ahead (n : ℕ) (F : ℕ → ℕ → ℕ) : ∑ x ∈ range n, ∑ y ∈ range n, F x y =
    ∑ x ∈ range n, ∑ j ∈ range (n - 1 - x), F x (x + 1 + j) + ∑ x ∈ range n, ∑ j ∈ range (n - 1 - x), F (x + 1 + j) x + ∑ x ∈ range n, F x x := by
  have cut : ∀ x ∈ range n, ∀ f : ℕ → ℕ, ∑ y ∈ range n, f y = ∑ y ∈ range x, f y + f x + ∑ j ∈ range (n - 1 - x), f (x + 1 + j) := fun x hx f => by
    rw [mem_range] at hx
    conv_lhs => rw [show n = x + 1 + (n - 1 - x) by omega]
    rw [sum_range_add, sum_range_succ]
  have flip : ∑ x ∈ range n, ∑ y ∈ range x, F x y = ∑ x ∈ range n, ∑ j ∈ range (n - 1 - x), F (x + 1 + j) x := by
    have : ∑ x ∈ range n, ∑ y ∈ range x, F x y = ∑ y ∈ range n, ∑ x ∈ Ico (y + 1) n, F x y :=
      sum_comm' fun x y => by simp only [mem_range, mem_Ico]; omega
    rw [this]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_Ico_eq_sum_range, show n - (y + 1) = n - 1 - y by omega]
  rw [sum_congr rfl fun x hx => cut x hx (F x), sum_add_distrib, sum_add_distrib, flip]; ring

lemma aheadSum_eq (A B : ℕ) (d : ℕ → ℕ → ℕ) :
    aheadSum s A B d = ∑ x ∈ range s, ∑ j ∈ range (s - 1 - x), d x (x + 1 + j) * twoRow s A B x (x + 1 + j) := by
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [twoRow, show x + 1 + j - x - 1 = j by omega, show s - 1 - (x + 1 + j) = s - 2 - x - j by omega]; ring

lemma pairSum_eq (A B : ℕ) (d : ℕ → ℕ → ℕ) :
    pairSum s A B d = ∑ x ∈ range (s + 2), ∑ y ∈ range (s + 2), d x y * pairRow s A B x y := by
  have inner : ∑ x ∈ range s, ∑ y ∈ range s, d x y * pairRow s A B x y =
      aheadSum s A B d + aheadSum s B A (fun x y => d y x) + ∑ x ∈ range s, d x x * numRow s (A * B) x := by
    rw [sum_ahead, aheadSum_eq, aheadSum_eq]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
    · refine sum_congr rfl fun x hx => sum_congr rfl fun j hj => ?_
      rw [mem_range] at hx hj
      rw [pairRow, ite_eq_left hx, ite_eq_left (by omega), ite_eq_left (by omega)]
    · refine sum_congr rfl fun x hx => sum_congr rfl fun j hj => ?_
      rw [mem_range] at hx hj
      rw [pairRow, ite_eq_left (by omega), ite_eq_left hx, ite_eq_right (by omega), ite_eq_left (by omega)]
    · refine sum_congr rfl fun x hx => ?_
      rw [mem_range] at hx
      rw [pairRow, ite_eq_left hx, ite_eq_left hx, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
  have right : ∀ x ∈ range s, ∑ y ∈ range (s + 2), d x y * pairRow s A B x y =
      ∑ y ∈ range s, d x y * pairRow s A B x y + numRow s A x * (d x s * B ^ s + d x (s + 1) * B ^ (s + 1)) := fun x hx => by
    rw [mem_range] at hx
    rw [sum_range_succ, sum_range_succ, pairRow, pairRow]
    simp only [hx, lt_irrefl, show ¬(s + 1 < s) by omega, ite_true, ite_false]; ring
  have low : ∀ k, s ≤ k → ∑ y ∈ range (s + 2), d k y * pairRow s A B k y =
      ∑ x ∈ range s, numRow s B x * (d k x * A ^ k) + d k s * (2 ^ s * (A ^ k * B ^ s)) + d k (s + 1) * (2 ^ s * (A ^ k * B ^ (s + 1))) := fun k hk => by
    rw [sum_range_succ, sum_range_succ]
    congr 2
    · refine sum_congr rfl fun x hx => ?_
      rw [mem_range] at hx
      rw [pairRow, ite_eq_right (by omega), ite_eq_left hx]; ring
    · rw [pairRow, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [pairRow, ite_eq_right (by omega), ite_eq_right (by omega)]
  conv_rhs => rw [sum_range_succ, sum_range_succ]
  rw [sum_congr rfl right, sum_add_distrib, inner, low s le_rfl, low (s + 1) (by omega), pairSum]
  simp only [mul_add, sum_add_distrib]; ring

variable {ι : Perm (Fin s) →* Perm (Fin (s + 2))}

lemma First.low (hι : First ι) (q : Perm (Fin s)) {x : Fin (s + 2)} (h : (x : ℕ) < s) : (ι q x : ℕ) = q ⟨x, h⟩ := by rw [hι, dite_eq_left h]

lemma First.high (hι : First ι) (q : Perm (Fin s)) {x : Fin (s + 2)} (h : ¬(x : ℕ) < s) : (ι q x : ℕ) = x := by rw [hι, dite_eq_right h]

/-- `cardStep` uses the right products. -/
lemma card_row (h2 : 2 ≤ s) (hs : 0 < s) (hι : First ι) (W : ℕ) (x : Fin (s + 2)) :
    (if (x : ℕ) < s then numRow s W x else 2 ^ s * W ^ (x : ℕ)) = ∑ ℓ : Fin s → Fin 2, W ^ (ι (rankEquiv s 2 hs ℓ) x : ℕ) := by
  split_ifs with h
  · rw [← one_row h2 hs W ⟨x, h⟩]; exact sum_congr rfl fun ℓ _ => by rw [hι.low _ h]
  · simp [hι.high _ h]

/-- `pairStep` uses the right products. -/
lemma pair_row (h2 : 2 ≤ s) (hs : 0 < s) (hι : First ι) (A B : ℕ) (x y : Fin (s + 2)) :
    pairRow s A B x y = ∑ ℓ : Fin s → Fin 2, A ^ (ι (rankEquiv s 2 hs ℓ) x : ℕ) * B ^ (ι (rankEquiv s 2 hs ℓ) y : ℕ) := by
  unfold pairRow
  split_ifs with h h' l l'
  · rw [← two_row hs A B (x := ⟨x, h⟩) (y := ⟨y, h'⟩) l]
    exact sum_congr rfl fun ℓ _ => by rw [hι.low _ h, hι.low _ h']
  · rw [← two_row hs B A (x := ⟨y, h'⟩) (y := ⟨x, h⟩) l']
    exact sum_congr rfl fun ℓ _ => by rw [hι.low _ h, hι.low _ h', mul_comm]
  · have e : x = y := Fin.ext (by omega)
    subst e
    rw [← one_row h2 hs (A * B) ⟨x, h⟩]
    exact sum_congr rfl fun ℓ _ => by rw [hι.low _ h, mul_pow]
  · rw [← one_row h2 hs A ⟨x, h⟩, sum_mul]
    exact sum_congr rfl fun ℓ _ => by rw [hι.low _ h, hι.high _ h']
  · rename_i h'
    rw [← one_row h2 hs B ⟨y, h'⟩, mul_sum]
    exact sum_congr rfl fun ℓ _ => by rw [hι.high _ h, hι.low _ h']
  · rename_i h'
    simp [hι.high _ h, hι.high _ h']

/-! ### Runs -/

variable {X : Type*} [Fintype X] [MulAction (Perm (Fin (s + 2))) X] {t : Perm (Fin (s + 2))}

/-- Steps that keep the weights good keep them good all the way. -/
lemma good_run {dig : ℕ → X → ℕ} {step : Bool → ℕ → ℕ} {δ : ℝ}
    (ok : ∀ b G u ε, Good K (dig G) u ε → Good K (dig (step b G)) (onePass ι fun z => if b then u (t⁻¹ • z) else u z) (ε + δ)) :
    ∀ (l : List ℕ), 0 ∉ l → ∀ G u ε, Good K (dig G) u ε → Good K (dig (runBeats step G (beats l))) (law ι t (dens s) l u) (ε + l.sum * δ) := by
  have some : ∀ r G u ε bs, Good K (dig G) u ε → ∃ G', runBeats step G (List.replicate r false ++ bs) = runBeats step G' bs ∧
      Good K (dig G') ((onePass ι)^[r] u) (ε + r * δ) := fun r => by
    induction r with
    | zero => exact fun G u ε bs h => ⟨G, rfl, by simpa using h⟩
    | succ r ih =>
      intro G u ε bs h
      have a := ok false G u ε h
      simp only [Bool.false_eq_true, ite_false] at a
      obtain ⟨G', e, g⟩ := ih _ _ _ bs a
      refine ⟨G', e, ?_⟩
      rw [Function.iterate_succ_apply]
      convert g using 1; push_cast; ring
  intro l
  induction l with
  | nil => intro _ G u ε h; simpa [beats, runBeats, law] using h
  | cons r l ih =>
    intro h0 G u ε h
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by have : r ≠ 0 := fun e => h0 (e ▸ List.mem_cons_self ..)
                                                   omega⟩
    have a := ok true G u ε h
    simp only [ite_true] at a
    obtain ⟨G', e, g⟩ := some r _ _ _ (beats l) a
    rw [law_cons, beats, runBeats, e]
    have := ih (fun m => h0 (.tail _ m)) _ _ _ g
    rw [← Function.iterate_succ_apply] at this
    convert this using 1; simp only [List.sum_cons]; push_cast; ring

/-- The exchange between phases. -/
def Exchanges (t : Perm (Fin (s + 2))) : Prop := ∀ x, (t⁻¹ x : ℕ) = trade s x

variable {W : ℕ}

/-- Weights of one place. -/
def cardDigits (s W G : ℕ) (x : Fin (s + 2)) : ℕ := floorDigit s W G x

theorem card_good (h2 : 2 ≤ s) (hι : First ι) (ht : Exchanges t) (hW : 2 ^ (s + K) < W) {l : List ℕ} (h0 : 0 ∉ l) (x : Fin (s + 2)) :
    Good K (cardDigits s W (runBeats (cardStep s W) (2 ^ (s + K) * W ^ (x : ℕ)) (beats l))) (law ι t (dens s) l (Pi.single x 1))
      (l.sum * ((s + 2 : ℕ) / 2 ^ K)) := by
  have hs : 0 < s := by omega
  have start := good_start (Equiv.refl (Fin (s + 2))) hW x
  have := good_run (ι := ι) (t := t) (dig := cardDigits s W) (step := cardStep s W) (δ := (s + 2 : ℕ) / 2 ^ K) (fun b G u ε h => ?_) l h0 _ _ _ start
  · simpa using this
  have h' : Good K (fun z : Fin (s + 2) => cardDigits s W G (if b then t⁻¹ • z else z)) (fun z => if b then u (t⁻¹ • z) else u z) ε := by
    cases b
    · simpa using h
    · simpa using h.move t⁻¹
  have p := h'.pass (ι := ι) hs
  rw [Fintype.card_fin] at p
  convert p using 1
  funext z
  rw [← digit_pass (Equiv.refl (Fin (s + 2))) hs hW h'.2 (fun z => card_row h2 hs hι W z) z]
  refine congrArg (floorDigit s W · z) ?_
  rw [cardStep, ← Fin.sum_univ_eq_sum_range (fun x => floorDigit s W G (if b then trade s x else x) * if x < s then numRow s W x else 2 ^ s * W ^ x)]
  refine sum_congr rfl fun z _ => ?_
  cases b
  · rfl
  · simp only [ite_true, cardDigits, Perm.smul_def, ht z]

/-- Weights of two places. -/
def pairDigits (s W G : ℕ) (z : Fin (s + 2) × Fin (s + 2)) : ℕ := pairDigit s W G z.1 z.2

lemma pairDigit_eq (G : ℕ) (z : Fin (s + 2) × Fin (s + 2)) : pairDigit s W G z.1 z.2 = floorDigit s W G (finProdFinEquiv z) := by
  have : (finProdFinEquiv z : ℕ) = z.2 + (s + 2) * z.1 := rfl
  rw [pairDigit, floorDigit, this, pow_add W z.2, pow_mul, mul_comm (W ^ (z.2 : ℕ)), ← Nat.div_div_eq_div_mul]
  congr 1
  have hy := z.2.isLt
  generalize G / (W ^ (s + 2)) ^ (z.1 : ℕ) = H
  rw [show W ^ (s + 2) = W ^ (z.2 : ℕ) * W ^ (s + 2 - z.2) by rw [← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self W (by omega))]

theorem pair_good (h2 : 2 ≤ s) (hι : First ι) (ht : Exchanges t) (hW : 2 ^ (s + K) < W) {l : List ℕ} (h0 : 0 ∉ l) (x y : Fin (s + 2)) :
    Good K (pairDigits s W (runBeats (pairStep s W) (2 ^ (s + K) * W ^ ((y : ℕ) + (s + 2) * x)) (beats l)))
      (law ι t (dens s) l (Pi.single (x, y) 1)) (l.sum * (((s + 2) * (s + 2) : ℕ) / 2 ^ K)) := by
  have hs : 0 < s := by omega
  have start := good_start (finProdFinEquiv (m := s + 2) (n := s + 2)) hW (x, y)
  have start' : Good K (pairDigits s W (2 ^ (s + K) * W ^ ((y : ℕ) + (s + 2) * x))) (Pi.single (x, y) 1) 0 := by
    convert start using 1; funext z; exact pairDigit_eq _ z
  have := good_run (ι := ι) (t := t) (dig := pairDigits s W) (step := pairStep s W) (δ := ((s + 2) * (s + 2) : ℕ) / 2 ^ K)
    (fun b G u ε h => ?_) l h0 _ _ _ start'
  · simpa using this
  have h' : Good K (fun z : Fin (s + 2) × Fin (s + 2) => pairDigits s W G (if b then t⁻¹ • z else z)) (fun z => if b then u (t⁻¹ • z) else u z) ε := by
    cases b
    · simpa using h
    · simpa using h.move t⁻¹
  have p := h'.pass (ι := ι) hs
  rw [Fintype.card_prod, Fintype.card_fin] at p
  convert p using 1
  funext z
  have hrow : ∀ z : Fin (s + 2) × Fin (s + 2), pairRow s (W ^ (s + 2)) W z.1 z.2 =
      ∑ ℓ : Fin s → Fin 2, W ^ (finProdFinEquiv (ι (rankEquiv s 2 hs ℓ) • z) : ℕ) := fun z => by
    rw [pair_row h2 hs hι]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [← pow_mul, ← pow_add, add_comm]; rfl
  rw [← digit_pass finProdFinEquiv hs hW h'.2 hrow z, pairDigits, pairDigit_eq]
  refine congrArg (floorDigit s W · _) ?_
  rw [pairStep, pairSum_eq, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun x => ∑ y ∈ range (s + 2), (if b then pairDigit s W G (trade s x) (trade s y)
    else pairDigit s W G x y) * pairRow s (W ^ (s + 2)) W x y)]
  refine sum_congr rfl fun x _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun y => (if b then pairDigit s W G (trade s x) (trade s y) else pairDigit s W G x y) * pairRow s (W ^ (s + 2)) W x y)]
  refine sum_congr rfl fun y _ => ?_
  cases b
  · rfl
  · simp only [ite_true]
    rw [← ht x, ← ht y]; rfl

end Shufflemath.HumanTime
