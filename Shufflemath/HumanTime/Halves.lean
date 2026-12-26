module

public import Shufflemath.HumanTime.Tables
public import Shufflemath.HumanTime.Blocks

@[expose] public section

/-!
# Two piles that exchange about half their cards, for every deck of at least 64 cards

Two piles of `2 q + a` and `2 q + b` cards (`a ≤ b ≤ a + 1 ≤ 2`), uniformly ordered, exchange `q` cards.  The squares of
all eigenvalues of one round add up to at most `N! ∏ T! / (∏ n!)²` (`full_trace`, for any piles and route), here at most
`2 √N` (`total₂_le`).  On statistics of one card the sum is `λ²` with `λ ≤ 1 / q` (`one_trace`), statistics of more cards than
the smaller pile holds do not exist (`many_cards`), and each other eigenvalue has at least about `C(N, 2) / 3` copies.
So the sum of the powers `2 (R + 2)` is at most `(16 √N / N²) ^ (R + 1) · 3 √N` (`halves_powers`).
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N m : ℕ} {u : Fin N → Fin 2} {κ : Perm (Fin N)}

/-- A coloured clean statistic leaves at least as many cards free as any pile holds. -/
lemma many_cards {C : Type*} [Fintype C] [DecidableEq C] {u : Fin N → C} (p : C) {g : Perm (Fin N) → ℝ}
    {S : Finset (Fin N)} (col : Coloured u g) (cl : g ∈ cleans S) (hS : N - room u p < #S) : g = 0 := by
  classical
  let A : Perm (Fin N) → Finset (Fin N) := fun σ => univ.filter fun c => u (σ c) ≠ p
  have cA : ∀ σ, #(A σ) = N - room u p := fun σ => by
    have all := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun c => u (σ c) = p
    have same : #(univ.filter fun c => u (σ c) = p) = room u p := card_equiv σ fun c => by simp
    rw [card_univ, Fintype.card_fin, same] at all
    exact Nat.eq_sub_of_add_eq' all
  let h : Finset (Fin N) → Perm (Fin N) → ℝ := fun B σ => if A σ = B then g σ else 0
  have loc : ∀ B, h B ∈ locals B := by
    intro B a ha b hb σ
    have same : ∀ σ : Perm (Fin N), A σ = B → A (σ * swap a b) = B ∧ g (σ * swap a b) = g σ := by
      intro σ e
      have pile : ∀ c, u ((σ * swap a b) c) = u (σ c) := by
        have out : ∀ c, c ∉ B → u (σ c) = p := fun c hc => by
          by_contra z
          exact hc (e ▸ mem_filter.mpr ⟨mem_univ _, z⟩)
        intro c
        rw [Perm.mul_apply]
        by_cases ca : c = a
        · subst ca; rw [swap_apply_left, out _ hb, out _ ha]
        by_cases cb : c = b
        · subst cb; rw [swap_apply_right, out _ hb, out _ ha]
        rw [swap_apply_of_ne_of_ne ca cb]
      refine ⟨?_, ?_⟩
      · rw [← e]; ext c; simp only [A, mem_filter, mem_univ, true_and, pile]
      · exact coloured_eq (S := univ) (fun a ha => absurd (mem_univ a) ha) col fun c _ => pile c
    change (if A (σ * swap a b) = B then g (σ * swap a b) else 0) = if A σ = B then g σ else 0
    by_cases e : A σ = B
    · rw [ite_eq_left (same σ e).1, ite_eq_left e, (same σ e).2]
    · have : A (σ * swap a b) ≠ B := fun e' => e (by
        have := (same _ e').1
        rwa [mul_assoc, Equiv.swap_mul_self, mul_one] at this)
      rw [ite_eq_right this, ite_eq_right e]
  have zero : ∀ B, ∑ σ, g σ * h B σ = 0 := by
    intro B
    by_cases hB : #B = N - room u p
    · exact clean_orth cl (loc B) (hB ▸ hS)
    · refine sum_eq_zero fun σ _ => ?_
      have : A σ ≠ B := fun e => hB (e ▸ cA σ)
      simp [h, this]
  have sq : ∑ σ, g σ * g σ = 0 := by
    have : ∀ σ, g σ * g σ = ∑ B : Finset (Fin N), g σ * h B σ := fun σ => by simp [h]
    rw [sum_congr rfl fun σ _ => this σ, sum_comm]
    exact sum_eq_zero fun B _ => zero B
  funext σ
  have := (sum_eq_zero_iff_of_nonneg fun σ _ => mul_self_nonneg (g σ)).mp sq σ (mem_univ σ)
  exact mul_self_eq_zero.mp this

section Traces

variable {C : Type*} [Fintype C] [DecidableEq C] {v : Fin N → C} {n : C → ℕ} {T : C → C → ℕ}

/-- If no way to colour the cards of `S` before and after the route is more than `1 + δ` times as likely as it would be with
independent colours, the trace on their statistics is at most `δ`. -/
lemma ratio_trace (hκ : κ * κ = 1) (a₀ : C) (S : Finset (Fin N)) {E : ℝ} (h : ∀ x y : S → C,
    (wears (fun x => (v (κ x), v x)) S (fun c => (paint S a₀ x c, paint S a₀ y c)) : ℝ) * N.factorial ≤
      E * (wears v S (paint S a₀ x) * wears v S (paint S a₀ y))) : TraceLe (round v κ) S (E - 1) := by
  classical
  refine trace_colours (round_fair hκ) (round_coloured κ) (round_form κ) S a₀ ?_
  let c : (S → C) → (S → C) → ℕ := fun x y =>
    #(univ.filter fun σ => Wears v S (paint S a₀ x) (κ * σ) ∧ Wears v S (paint S a₀ y) σ)
  have f0 : (0 : ℝ) < N.factorial := by positivity
  have each : ∀ x y, (c x y : ℝ) ^ 2 / (wears v S (paint S a₀ x) * wears v S (paint S a₀ y)) ≤
      c x y * (E / N.factorial) := by
    intro x y
    have e : c x y = wears (fun x => (v (κ x), v x)) S (fun d => (paint S a₀ x d, paint S a₀ y d)) := by
      refine congrArg Finset.card (filter_congr fun σ _ => ?_)
      simp only [Wears, ← forall₂_and, Prod.ext_iff, Perm.mul_apply]
    have h := h x y
    rw [← e] at h
    rcases (by positivity : (0 : ℝ) ≤ wears v S (paint S a₀ x) * wears v S (paint S a₀ y)).eq_or_lt with z | pos
    · rw [← z, mul_zero] at h
      have : (c x y : ℝ) = 0 := le_antisymm (nonpos_of_mul_nonpos_left h f0) (Nat.cast_nonneg _)
      simp [this]
    rw [div_le_iff₀ pos, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ f0]
    exact h
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => each x y).trans (le_of_eq ?_)
  have all : ∑ x, ∑ y, (c x y : ℝ) = N.factorial := by
    have one : ∀ x y, (c x y : ℝ) = ∑ σ : Perm (Fin N),
        (if (fun d : S => v ((κ * σ) d)) = x then (1 : ℝ) else 0) *
          if (fun d : S => v (σ d)) = y then 1 else 0 := by
      intro x y
      simp only [c, wears_paint, ← ite_and, mul_ite, mul_one, mul_zero, sum_boole]
      simp only [and_comm]
    simp only [one]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    simp only [← mul_sum, sum_ite_eq, mem_univ, ite_true, mul_one, sum_const, card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  simp only [← sum_mul, all]
  exact mul_div_cancel₀ _ f0.ne'

/-- The trace of a round on all statistics, for a route that sends `T i j` cards from pile `i` to pile `j`. -/
lemma full_trace (hκ : κ * κ = 1) (a₀ : C) (hroom : ∀ i, room v i = n i)
    (hT : ∀ i j, room (fun x => (v (κ x), v x)) (i, j) = T i j) : TraceLe (round v κ) univ
      (N.factorial * ((∏ i, ∏ j, (T i j).factorial : ℕ) / (∏ i, (n i).factorial : ℕ) ^ 2) - 1) := by
  classical
  refine ratio_trace hκ a₀ univ fun x y => ?_
  -- a colouring of all cards that occurs has full piles
  have full : ∀ {C : Type _} [Fintype C] [DecidableEq C] (v : Fin N → C) (z : Fin N → C) (σ : Perm (Fin N)),
      Wears v univ z σ → wears v univ z = ∏ a, (room v a).factorial := by
    intro C _ _ v z σ h
    rw [count_colours, card_univ, Fintype.card_fin, Nat.sub_self, Nat.factorial_zero, one_mul]
    refine prod_congr rfl fun a _ => ?_
    have : want univ z a = room v a := card_equiv σ fun c => by simp [h c (mem_univ c)]
    rw [this, Nat.descFactorial_self]
  by_cases e : wears (fun x => (v (κ x), v x)) univ (fun c => (paint univ a₀ x c, paint univ a₀ y c)) = 0
  · rw [e]; simp only [Nat.cast_zero, zero_mul]; positivity
  obtain ⟨σ, hσ⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
  have h := (mem_filter.mp hσ).2
  rw [full _ _ σ h, full v _ (κ * σ) fun c hc => congrArg Prod.fst (h c hc),
    full v _ σ fun c hc => congrArg Prod.snd (h c hc), Fintype.prod_prod_type]
  simp only [hroom, hT]
  have : ((∏ i, (n i).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (prod_pos fun i _ => (n i).factorial_pos).ne'
  field_simp
  exact le_rfl

/-- The trace of a round on the statistics of one card is that of the squared chain on the piles. -/
lemma one_trace (hκ : κ * κ = 1) (hroom : ∀ i, room v i = n i)
    (hT : ∀ i j, room (fun x => (v (κ x), v x)) (i, j) = T i j) (d : Fin N) :
    TraceLe (round v κ) {d} (∑ i, ∑ j, (T i j : ℝ) ^ 2 / (n i * n j) - 1) := by
  classical
  refine trace_colours (round_fair hκ) (round_coloured κ) (round_form κ) {d} (v d) (le_of_eq ?_)
  have one : ∀ {C : Type _} [Fintype C] [DecidableEq C] (v : Fin N → C) (z : Fin N → C),
      wears v {d} z = (N - 1).factorial * room v (z d) := by
    intro C _ _ v z
    rw [count_colours, card_singleton]
    congr 1
    rw [prod_eq_single (z d)]
    · have : want {d} z (z d) = 1 := by simp [want, filter_singleton]
      rw [this, Nat.descFactorial_one]
    · intro a _ ha
      have : want {d} z a = 0 := by simp [want, filter_singleton, ha.symm]
      rw [this, Nat.descFactorial_zero]
    · simp
  let e : (↥({d} : Finset (Fin N)) → C) ≃ C := Equiv.funUnique _ _
  have at' : ∀ x : ↥({d} : Finset (Fin N)) → C, paint {d} (v d) x d = e x := fun x => by simp [paint, e]; rfl
  refine Eq.trans ?_ ((Equiv.sum_comp e fun i => ∑ j, (T i j : ℝ) ^ 2 / (n i * n j)))
  refine sum_congr rfl fun x _ => ?_
  refine Eq.trans ?_ (Equiv.sum_comp e fun j => (T (e x) j : ℝ) ^ 2 / (n (e x) * n j))
  refine sum_congr rfl fun y _ => ?_
  have both : #(univ.filter fun σ => Wears v {d} (paint {d} (v d) x) (κ * σ) ∧ Wears v {d} (paint {d} (v d) y) σ) =
      wears (fun x => (v (κ x), v x)) {d} (fun c => (paint {d} (v d) x c, paint {d} (v d) y c)) := by
    refine congrArg Finset.card (filter_congr fun σ _ => ?_)
    simp only [Wears, ← forall₂_and, Prod.ext_iff, Perm.mul_apply]
  rw [both, one, one, one]
  simp only [hT, hroom, at']
  have : ((N - 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  rw [mul_pow, show ((N - 1).factorial : ℝ) * n (e x) * ((N - 1).factorial * n (e y)) =
    ((N - 1).factorial : ℝ) ^ 2 * (n (e x) * n (e y)) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 this)]

end Traces

/-- `overlap` of all cards is at most the number of its terms. -/
lemma overlap_self {k : ℕ} (hk : 2 * k ≤ N) : overlap N N k ≤ k + 1 := by
  rw [overlap, min_eq_left (by omega)]
  refine (sum_le_card_nsmul _ _ 1 fun j hj => ?_).trans (by simp)
  have hj : j ≤ k := by have := mem_range.mp hj; omega
  have p : (0 : ℝ) < (N - k).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have le : (k.choose j : ℝ) ≤ (N - k).choose j := by exact_mod_cast Nat.choose_le_choose j (by omega)
  rw [div_le_one (by positivity), sq]
  exact mul_le_mul_of_nonneg_right le p.le

/-- `C(N, k) / (k + 1)` grows up to the middle. -/
lemma choose_grows {k : ℕ} (h2 : 2 ≤ k) (hk : 2 * k ≤ N) : (k + 1) * N.choose 2 ≤ 3 * N.choose k := by
  induction k, h2 using Nat.le_induction with
  | base => norm_num
  | succ k h2 ih =>
    have ih := ih (by omega)
    have step := Nat.choose_succ_right_eq N k
    have a : k + 2 ≤ N - k := by omega
    refine Nat.le_of_mul_le_mul_left (c := (k + 1) * (k + 1)) ?_ (by positivity)
    calc _ = (k + 1) * (k + 2) * ((k + 1) * N.choose 2) := by ring
      _ ≤ (k + 1) * (k + 2) * (3 * N.choose k) := Nat.mul_le_mul_left _ ih
      _ = 3 * (k + 1) * (N.choose k * (k + 2)) := by ring
      _ ≤ 3 * (k + 1) * (N.choose k * (N - k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
      _ = _ := by rw [← step]; ring

/-- `q!⁴ N! / (2q)!⁴` is at most `√(4q)`, by induction on the middle binomial coefficients. -/
lemma central_le (n : ℕ) : n.centralBinom ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have s := Nat.succ_mul_centralBinom_succ n
    refine Nat.le_of_mul_le_mul_left (c := (n + 1) ^ 2) ?_ (by positivity)
    calc _ = ((n + 1) * (n + 1).centralBinom) ^ 2 * (2 * n + 3) := by ring
      _ = 4 * ((2 * n + 1) * (2 * n + 3)) * (n.centralBinom ^ 2 * (2 * n + 1)) := by rw [s]; ring
      _ ≤ 4 * (4 * (n + 1) ^ 2) * 16 ^ n := Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by ring

lemma central_ge {n : ℕ} (hn : 0 < n) : 16 ^ n ≤ n.centralBinom ^ 2 * (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have s := Nat.succ_mul_centralBinom_succ n
    refine Nat.le_of_mul_le_mul_left (c := (n + 1) ^ 2) ?_ (by positivity)
    calc (n + 1) ^ 2 * 16 ^ (n + 1) = 16 * (n + 1) ^ 2 * 16 ^ n := by ring
      _ ≤ 16 * (n + 1) ^ 2 * (n.centralBinom ^ 2 * (4 * n)) := Nat.mul_le_mul_left _ ih
      _ = 16 * (n + 1) * n.centralBinom ^ 2 * (4 * (n * (n + 1))) := by ring
      _ ≤ 16 * (n + 1) * n.centralBinom ^ 2 * (2 * n + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = ((n + 1) * (n + 1).centralBinom) ^ 2 * (4 * (n + 1)) := by rw [s]; ring
      _ = _ := by ring

/-- The full trace of a round: `2 q + a` and `2 q + b` cards exchange `q`. -/
noncomputable def total₂ (q a b : ℕ) : ℝ :=
  (4 * q + a + b).factorial * (((q + a).factorial * q.factorial * (q.factorial * (q + b).factorial) : ℕ) /
    ((2 * q + a).factorial * (2 * q + b).factorial : ℕ) ^ 2)

lemma total₂_even {q : ℕ} (hq : 0 < q) : total₂ q 0 0 ≤ Real.sqrt (4 * q) := by
  have f : ∀ n : ℕ, ((2 * n).factorial : ℝ) = n.centralBinom * n.factorial ^ 2 := fun n => by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
    rw [← this]; push_cast; ring
  have b0 : (0 : ℝ) < q.centralBinom := by exact_mod_cast q.centralBinom_pos
  have e : total₂ q 0 0 = (2 * q).centralBinom / q.centralBinom ^ 2 := by
    simp only [total₂, add_zero]
    push_cast
    rw [show 4 * q = 2 * (2 * q) by ring, f (2 * q), f q]
    have : (q.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [e]
  refine Real.le_sqrt_of_sq_le ?_
  have up : ((2 * q).centralBinom : ℝ) ^ 2 * (4 * q + 1) ≤ 16 ^ (2 * q) := by
    have := central_le (2 * q); rw [show 2 * (2 * q) = 4 * q by ring] at this; exact_mod_cast this
  have lo : (16 : ℝ) ^ q ≤ q.centralBinom ^ 2 * (4 * q) := by exact_mod_cast central_ge hq
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_pow, div_le_iff₀ (by positivity)]
  have sq : (16 : ℝ) ^ (2 * q) ≤ (q.centralBinom ^ 2 * (4 * q)) ^ 2 := by
    rw [mul_comm 2 q, pow_mul]; exact pow_le_pow_left₀ (by positivity) lo 2
  refine le_of_mul_le_mul_right (up.trans (sq.trans ?_)) (show (0 : ℝ) < 4 * q + 1 by positivity)
  have : (0 : ℝ) ≤ (q.centralBinom : ℝ) ^ 4 * q := by positivity
  nlinarith

/-- One or two or three cards more. -/
lemma total₂_le {q a b : ℕ} (hq : 16 ≤ q) (ha : a ≤ 1) (hab : a ≤ b) (hba : b ≤ a + 1) :
    total₂ q a b ≤ 2 * Real.sqrt (4 * q) := by
  have q0 : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have t0 := total₂_even (q := q) (by omega)
  have s0 := Real.sqrt_nonneg (4 * q : ℝ)
  have p0 : 0 ≤ total₂ q 0 0 := by unfold total₂; positivity
  have f0 : (q.factorial : ℝ) ≠ 0 := by positivity
  have f1 : ((2 * q).factorial : ℝ) ≠ 0 := by positivity
  have a1 : ((2 * q + 1).factorial : ℝ) = (2 * q + 1) * (2 * q).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have a2 : ((2 * q + 2).factorial : ℝ) = (2 * q + 2) * ((2 * q + 1) * (2 * q).factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have b1 : ((q + 1).factorial : ℝ) = (q + 1) * q.factorial := by rw [Nat.factorial_succ]; push_cast; ring
  have b2 : ((q + 2).factorial : ℝ) = (q + 2) * ((q + 1) * q.factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have c1 : ((4 * q + 1).factorial : ℝ) = (4 * q + 1) * (4 * q).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have c2 : ((4 * q + 2).factorial : ℝ) = (4 * q + 2) * ((4 * q + 1) * (4 * q).factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have c3 : ((4 * q + 3).factorial : ℝ) = (4 * q + 3) * ((4 * q + 2) * ((4 * q + 1) * (4 * q).factorial)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have step : ∀ t : ℝ, total₂ q a b = total₂ q 0 0 * t → t ≤ 2 → total₂ q a b ≤ 2 * Real.sqrt (4 * q) := by
    intro t e ht
    rw [e]; nlinarith
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      a = 0 ∧ b = 0 ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 1 ∨ a = 1 ∧ b = 2 := by omega
  · linarith
  · refine step ((4 * q + 1) * (q + 1) / (2 * q + 1) ^ 2) ?_ ?_
    · simp only [total₂, add_zero]; push_cast; rw [a1, b1, c1]; field_simp
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  · refine step ((4 * q + 2) * (4 * q + 1) * (q + 1) ^ 2 / (2 * q + 1) ^ 4) ?_ ?_
    · simp only [total₂, add_zero, add_assoc, Nat.reduceAdd]; push_cast; rw [a1, b1, c2]; field_simp
    · rw [div_le_iff₀ (by positivity)]
      have : (4 * q + 2) * (4 * q + 1) * (q + 1 : ℝ) ^ 2 ≤ 16 * (q + 1) ^ 4 := by
        have : (4 * q + 2) * (4 * q + 1 : ℝ) ≤ 16 * (q + 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (q + 1 : ℝ)]
      have h : (16 * (q + 1) ^ 2 : ℝ) ≤ 5 * (2 * q + 1) ^ 2 := by nlinarith
      nlinarith [pow_le_pow_left₀ (by positivity) h 2]
  · refine step ((4 * q + 3) * (4 * q + 2) * (4 * q + 1) * (q + 1) ^ 2 * (q + 2) / ((2 * q + 1) ^ 4 * (2 * q + 2) ^ 2)) ?_ ?_
    · simp only [total₂, add_zero, add_assoc, Nat.reduceAdd]; push_cast; rw [a1, a2, b1, b2, c3]; field_simp
    · rw [div_le_iff₀ (by positivity)]
      have h1 : (4 * q + 3) * (q + 2 : ℝ) ≤ 5 / 4 * (2 * q + 2) ^ 2 := by nlinarith
      have h2 : (4 * q + 2) * (q + 1 : ℝ) ≤ 5 / 4 * (2 * q + 1) ^ 2 := by nlinarith
      have h3 : (4 * q + 1) * (q + 1 : ℝ) ≤ 5 / 4 * (2 * q + 1) ^ 2 := by nlinarith
      calc _ = ((4 * q + 3) * (q + 2)) * (((4 * q + 2) * (q + 1)) * ((4 * q + 1) * (q + 1)) : ℝ) := by ring
        _ ≤ (5 / 4 * (2 * q + 2) ^ 2) * ((5 / 4 * (2 * q + 1) ^ 2) * (5 / 4 * (2 * q + 1) ^ 2)) := by gcongr
        _ ≤ _ := by
          have : (0 : ℝ) ≤ (2 * q + 2) ^ 2 * (2 * q + 1) ^ 4 := by positivity
          nlinarith

/-! ### The powers of a round -/

/-- `2 q + a` and `2 q + b` cards, of which `q` change piles. -/
def table₂ (q a b : ℕ) : Fin 2 → Fin 2 → ℕ := fun i j =>
  if i = 0 then if j = 0 then q + a else q else if j = 0 then q else q + b

/-- **The powers of a round**, for every deck of at least 64 cards. -/
theorem halves_powers {q a b : ℕ} (hq : 16 ≤ q) (ha : a ≤ 1) (hab : a ≤ b) (hba : b ≤ a + 1) (hN : N = 4 * q + a + b)
    (hκ : κ * κ = 1) (h0 : room u 0 = 2 * q + a) (h1 : room u 1 = 2 * q + b)
    (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = table₂ q a b i j) (R : ℕ) :
    powers (round_fair (u := u) hκ).symmetric (2 * (R + 2)) ≤
      (16 * Real.sqrt N / N ^ 2) ^ (R + 1) * (3 * Real.sqrt N) := by
  have fair := round_fair (u := u) hκ
  have q0 : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have n64 : (64 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 64 ≤ 4 * q + a + b)
  have nq : (N : ℝ) ≤ 4 * q + 3 := by rw [hN]; exact_mod_cast (by omega : 4 * q + a + b ≤ 4 * q + 3)
  have qn : (4 * q : ℝ) ≤ N := by rw [hN]; push_cast; linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  set s := Real.sqrt N with hs
  have ss : s ^ 2 = N := Real.sq_sqrt (by linarith)
  have s8 : 8 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hroom : ∀ i, room u i = if i = 0 then 2 * q + a else 2 * q + b := fun i => by fin_cases i <;> simp [h0, h1]
  have S0 : 0 ≤ 2 * s := by linarith
  have tr : TraceLe (round u κ) univ (2 * s) := fun t => by
    refine (full_trace hκ 0 hroom hT t).trans ?_
    have := total₂_le hq ha hab hba
    have mono : Real.sqrt (4 * q) ≤ s := Real.sqrt_le_sqrt qn
    simp only [Fin.prod_univ_two, table₂, ite_true, one_ne_zero, ite_false]
    rw [total₂, ← hN] at this
    linarith
  set lam : ℝ := (q * (a + b) + a * b) / ((2 * q + a) * (2 * q + b)) with hlam
  have a1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  have b2 : (b : ℝ) ≤ 2 := by exact_mod_cast (by omega : b ≤ 2)
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have lam0 : 0 ≤ lam := by positivity
  have lamle : lam ≤ 1 / q := by
    rw [hlam, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (q * (a + b) + a * b : ℝ) ≤ 3 * q + 2 := by nlinarith
    nlinarith [mul_nonneg a0 b0, mul_nonneg a0 (by linarith : (0 : ℝ) ≤ q), mul_nonneg b0 (by linarith : (0 : ℝ) ≤ q)]
  have lamsq : lam ^ 2 ≤ 18 / N ^ 2 := by
    have : (1 / q : ℝ) ^ 2 ≤ 18 / N ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact (pow_le_pow_left₀ lam0 lamle 2).trans this
  have one : ∀ T : Finset (Fin N), #T ∈ Icc 1 1 → TraceLe (round u κ) T (lam ^ 2) := by
    intro T hT1
    obtain ⟨d, rfl⟩ := card_eq_one.mp (by simpa using hT1)
    refine fun t => (one_trace hκ hroom hT d t).trans (le_of_eq ?_)
    simp only [Fin.sum_univ_two, table₂, ite_true, one_ne_zero, ite_false, hlam]
    push_cast
    have : (2 * q + a : ℝ) ≠ 0 := by positivity
    have : (2 * q + b : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have low : ∀ c, ∀ T : Finset (Fin N), #T ∈ Icc 1 1 → Module.End.eigenspace (round u κ) c ⊓ cleans T ≠ ⊥ →
      c ^ 2 ≤ (fun _ : ℕ => lam ^ 2) #T := by
    intro c T hT1 ne
    have := fair.eigen_low le_rfl (one T hT1) ne
    have o : overlap N #T #T = 1 := by simp [overlap]
    simpa [o] using this
  have c2 : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
  have rate : 3 * (2 * s) / N.choose 2 ≤ 16 * s / N ^ 2 := by
    have : ((N.choose 2 : ℕ) : ℝ) = N * (N - 1) / 2 := Nat.cast_choose_two ℝ N
    rw [this, div_le_div_iff₀ (by nlinarith) (by positivity)]
    have : 0 ≤ s * (N * (N - 4)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have high : ∀ c, ∀ T : Finset (Fin N), 1 < #T → Module.End.eigenspace (round u κ) c ⊓ cleans T ≠ ⊥ →
      c ^ 2 ≤ 16 * s / N ^ 2 := by
    intro c T hT1 ne
    by_cases a0 : c = 0
    · rw [a0, sq, zero_mul]; positivity
    rcases Nat.lt_or_ge (2 * q + a) #T with big | small
    · obtain ⟨g, ⟨hg, cl⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
      refine absurd (many_cards (u := u) 1 ?_ cl (by rw [h1]; omega)) g0
      have ev := Module.End.mem_eigenspace_iff.mp hg
      have : g = c⁻¹ • round u κ g := by rw [ev, smul_smul, inv_mul_cancel₀ a0, one_smul]
      intro π hπ σ
      rw [this, Pi.smul_apply, Pi.smul_apply, round_coloured κ g π hπ]
    have low := fair.eigen_low (card_le_univ T |>.trans (by simp)) tr ne
    rw [card_univ, Fintype.card_fin] at low
    have low := low.trans (mul_le_mul_of_nonneg_left (overlap_self (N := N) (k := #T) (by omega)) S0)
    have grow : ((#T + 1) * N.choose 2 : ℝ) ≤ 3 * N.choose #T := by exact_mod_cast choose_grows (N := N) hT1 (by omega)
    have cT : (0 : ℝ) < N.choose #T := by exact_mod_cast Nat.choose_pos (by omega)
    refine le_trans ?_ rate
    rw [le_div_iff₀ c2]
    refine le_of_mul_le_mul_right ?_ cT
    calc c ^ 2 * N.choose 2 * N.choose #T = c ^ 2 * N.choose #T * N.choose 2 := by ring
      _ ≤ 2 * s * (#T + 1) * N.choose 2 := mul_le_mul_of_nonneg_right low c2.le
      _ = 2 * s * ((#T + 1) * N.choose 2) := by ring
      _ ≤ 2 * s * (3 * N.choose #T) := mul_le_mul_of_nonneg_left grow S0
      _ = _ := by ring
  have := fair.modes_le (t := fun _ => lam ^ 2) 1 (R + 1) (fun _ => sq_nonneg lam) (by positivity) (fun S hS => (one S hS).clean) tr low high
  refine this.trans ?_
  -- one card: `N lam² ≤ s`, and `lam²` is below the rate
  have small : lam ^ 2 ≤ 16 * s / N ^ 2 := lamsq.trans (by gcongr; linarith)
  have few : (N : ℝ) * lam ^ 2 ≤ s := by
    calc _ ≤ (N : ℝ) * (18 / N ^ 2) := by gcongr
      _ = 18 / N := by field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      _ ≤ s := by linarith
  have pw := pow_le_pow_left₀ (sq_nonneg lam) small (R + 1)
  have r0 : 0 ≤ (16 * s / (N : ℝ) ^ 2) ^ (R + 1) := by positivity
  simp only [Icc_self, sum_singleton, Nat.choose_one_right]
  calc _ = (lam ^ 2) ^ (R + 1) * (N * lam ^ 2) + (16 * s / (N : ℝ) ^ 2) ^ (R + 1) * (2 * s) := by ring
    _ ≤ (16 * s / (N : ℝ) ^ 2) ^ (R + 1) * s + (16 * s / (N : ℝ) ^ 2) ^ (R + 1) * (2 * s) := by gcongr
    _ = _ := by ring

end Shufflemath.HumanTime
