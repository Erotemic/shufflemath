module

public import Shufflemath.HumanTime.Tables
public import Shufflemath.HumanTime.Blocks

@[expose] public section

/-!
# Two piles that exchange halves, for every pile size

Two piles of `2 q` cards, uniformly ordered, exchange `q` cards.  The squares of all eigenvalues of one
round add up to at most `S = N! q!⁴ / (2q)!⁴` (`halves_trace`), which is at most `√N` (`halves_total`).
Statistics of one card are forgotten at once (`eigen_one`), those of more than `2 q` cards do not exist
(`many_cards`), and each other eigenvalue has at least about `C(N, 2) / 3` copies.  So the sum of the powers
`2 (R + 2)` is at most `(3 S / C(N, 2)) ^ (R + 1) S` (`halves_powers`).
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N m : ℕ} {u : Fin N → Fin 2} {κ : Perm (Fin N)}

/-- A coloured clean statistic of more cards than a pile holds is zero. -/
lemma many_cards {g : Perm (Fin N) → ℝ} {S : Finset (Fin N)} (col : Coloured u g) (cl : g ∈ cleans S)
    (hS : room u 0 < #S) : g = 0 := by
  classical
  let A : Perm (Fin N) → Finset (Fin N) := fun σ => univ.filter fun c => u (σ c) = 0
  have cA : ∀ σ, #(A σ) = room u 0 := fun σ => card_equiv σ fun c => by simp [A]
  let h : Finset (Fin N) → Perm (Fin N) → ℝ := fun B σ => if A σ = B then g σ else 0
  have loc : ∀ B, h B ∈ locals B := by
    intro B a ha b hb σ
    have same : ∀ σ : Perm (Fin N), A σ = B → A (σ * swap a b) = B ∧ g (σ * swap a b) = g σ := by
      intro σ e
      have pile : ∀ c, u ((σ * swap a b) c) = u (σ c) := by
        have out : ∀ c, c ∉ B → u (σ c) = 1 := fun c hc => by
          have : u (σ c) ≠ 0 := fun z => hc (e ▸ mem_filter.mpr ⟨mem_univ _, z⟩)
          omega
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
    by_cases hB : #B = room u 0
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

variable {q : ℕ}

/-- The trace of a round in which every pile sends `q` cards to every pile. -/
lemma halves_trace (hκ : κ * κ = 1) (hroom : ∀ i, room u i = 2 * q)
    (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = q) :
    TraceLe (round u κ) univ ((N.factorial * q.factorial ^ 4 : ℕ) / ((2 * q).factorial ^ 4 : ℕ) - 1) := by
  classical
  have hN : N = 4 * q := by
    have := card_eq_sum_card_fiberwise (f := u) (s := (univ : Finset (Fin N))) (t := univ) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fin, Fin.sum_univ_two] at this
    have h0 := hroom 0; have h1 := hroom 1
    unfold room at h0 h1; omega
  refine trace_colours (round_fair hκ) (round_coloured κ) (round_form κ) univ 0 ?_
  let c : (↥(univ : Finset (Fin N)) → Fin 2) → (↥(univ : Finset (Fin N)) → Fin 2) → ℕ := fun x y =>
    #(univ.filter fun σ => Wears u univ (paint univ 0 x) (κ * σ) ∧ Wears u univ (paint univ 0 y) σ)
  -- a colouring of all cards that occurs has full piles
  have full : ∀ {C : Type} [Fintype C] [DecidableEq C] (v : Fin N → C) (z : Fin N → C) (σ : Perm (Fin N)),
      Wears v univ z σ → wears v univ z = ∏ a, (room v a).factorial := by
    intro C _ _ v z σ h
    rw [count_colours, card_univ, Fintype.card_fin, Nat.sub_self, Nat.factorial_zero, one_mul]
    refine prod_congr rfl fun a _ => ?_
    have : want univ z a = room v a := card_equiv σ fun c => by simp [h c (mem_univ c)]
    rw [this, Nat.descFactorial_self]
  have each : ∀ x y, (c x y : ℝ) ^ 2 / (wears u univ (paint univ 0 x) * wears u univ (paint univ 0 y)) ≤
      c x y * ((q.factorial ^ 4 : ℕ) / ((2 * q).factorial ^ 4 : ℕ)) := by
    intro x y
    by_cases e : c x y = 0
    · simp [e]
    obtain ⟨σ, hσ⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
    obtain ⟨h1, h2⟩ := (mem_filter.mp hσ).2
    have both : c x y = q.factorial ^ 4 := by
      have : c x y = wears (fun x => (u (κ x), u x)) univ (fun d => (paint univ 0 x d, paint univ 0 y d)) := by
        refine congrArg Finset.card (filter_congr fun σ _ => ?_)
        simp only [Wears, ← forall₂_and, Prod.ext_iff, Perm.mul_apply]
      rw [this, full _ _ σ fun d hd => Prod.ext (h1 d hd) (h2 d hd)]
      rw [Fintype.prod_prod_type]
      simp only [hT, prod_const, card_univ, Fintype.card_fin]
      ring
    rw [full u _ _ h1, full u _ _ h2]
    simp only [hroom, prod_const, card_univ, Fintype.card_fin, both]
    have : ((2 * q).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    apply le_of_eq
    field_simp
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => each x y).trans (le_of_eq ?_)
  have all : ∑ x, ∑ y, (c x y : ℝ) = N.factorial := by
    have one : ∀ x y, (c x y : ℝ) = ∑ σ : Perm (Fin N),
        (if (fun d : ↥(univ : Finset (Fin N)) => u ((κ * σ) d)) = x then (1 : ℝ) else 0) *
          if (fun d : ↥(univ : Finset (Fin N)) => u (σ d)) = y then 1 else 0 := by
      intro x y
      simp only [c, wears_paint, ← ite_and, mul_ite, mul_one, mul_zero, sum_boole]
      simp only [and_comm]
    simp only [one]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    simp only [← mul_sum, sum_ite_eq, mem_univ, ite_true, mul_one, sum_const, card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  simp only [← sum_mul, all]
  push_cast; ring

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

/-- **The powers of a round**, for every pile size. -/
theorem halves_powers (hq : 0 < q) (hκ : κ * κ = 1) (hroom : ∀ i, room u i = 2 * q)
    (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = q) (hN : N = 4 * q) {S : ℝ}
    (hS : ((N.factorial * q.factorial ^ 4 : ℕ) / ((2 * q).factorial ^ 4 : ℕ) : ℝ) ≤ S) (R : ℕ) :
    powers (round_fair (u := u) hκ).symmetric (2 * (R + 2)) ≤ (3 * S / N.choose 2) ^ (R + 1) * S := by
  have fair := round_fair (u := u) hκ
  have S0 : 0 ≤ S := le_trans (by positivity) hS
  have tr : TraceLe (round u κ) univ S := fun s => (halves_trace hκ hroom hT s).trans (by linarith)
  have c2 : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
  have one : ∀ a, ∀ T : Finset (Fin N), #T ∈ Icc 1 1 → Module.End.eigenspace (round u κ) a ⊓ cleans T ≠ ⊥ →
      a ^ 2 ≤ (fun _ : ℕ => (0 : ℝ)) #T := by
    intro a T hT1 ne
    by_cases a0 : a = 0
    · simp [a0]
    have := eigen_one (s := 2 * q) (T := fun _ _ => q) (by omega) hroom hT (fun _ _ => rfl) (t := 2 * q * q) (b := 0)
      (fun i => by simp [mul_assoc]) a0 (by simpa using hT1) ne
    have p : (0 : ℝ) < ((2 * q : ℕ) : ℝ) ^ 2 := by positivity
    push_cast at this p ⊢
    exact nonpos_of_mul_nonpos_left this p
  have high : ∀ a, ∀ T : Finset (Fin N), 1 < #T → Module.End.eigenspace (round u κ) a ⊓ cleans T ≠ ⊥ →
      a ^ 2 ≤ 3 * S / N.choose 2 := by
    intro a T hT1 ne
    by_cases a0 : a = 0
    · rw [a0, sq, zero_mul]; positivity
    rcases Nat.lt_or_ge (2 * q) #T with big | small
    · obtain ⟨g, ⟨hg, cl⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
      refine absurd (many_cards (u := u) ?_ cl (by rwa [hroom])) g0
      have ev := Module.End.mem_eigenspace_iff.mp hg
      have : g = a⁻¹ • round u κ g := by rw [ev, smul_smul, inv_mul_cancel₀ a0, one_smul]
      intro π hπ σ
      rw [this, Pi.smul_apply, Pi.smul_apply, round_coloured κ g π hπ]
    have low := fair.eigen_low (card_le_univ T |>.trans (by simp)) tr ne
    rw [card_univ, Fintype.card_fin] at low
    have low := low.trans (mul_le_mul_of_nonneg_left (overlap_self (N := N) (k := #T) (by omega)) S0)
    have grow : ((#T + 1) * N.choose 2 : ℝ) ≤ 3 * N.choose #T := by exact_mod_cast choose_grows (N := N) hT1 (by omega)
    have cT : (0 : ℝ) < N.choose #T := by exact_mod_cast Nat.choose_pos (by omega)
    rw [le_div_iff₀ c2]
    refine le_of_mul_le_mul_right ?_ cT
    calc a ^ 2 * N.choose 2 * N.choose #T = a ^ 2 * N.choose #T * N.choose 2 := by ring
      _ ≤ S * (#T + 1) * N.choose 2 := mul_le_mul_of_nonneg_right low c2.le
      _ = S * ((#T + 1) * N.choose 2) := by ring
      _ ≤ S * (3 * N.choose #T) := mul_le_mul_of_nonneg_left grow S0
      _ = _ := by ring
  have := fair.modes_le (t := fun _ => S) 1 (R + 1) (fun _ => le_rfl) (by positivity)
    (fun T _ s => (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Submodule.finrank_mono
      (inf_le_inf le_rfl fun f hf a ha => absurd (mem_univ a) ha))) (sq_nonneg a)).trans (tr s)) tr one high
  refine this.trans (le_of_eq ?_)
  simp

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

lemma halves_total (hq : 0 < q) :
    (((4 * q).factorial * q.factorial ^ 4 : ℕ) / ((2 * q).factorial ^ 4 : ℕ) : ℝ) ≤ Real.sqrt (4 * q) := by
  have f : ∀ n : ℕ, ((2 * n).factorial : ℝ) = n.centralBinom * n.factorial ^ 2 := fun n => by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
    rw [← this]; push_cast; ring
  have b0 : (0 : ℝ) < q.centralBinom := by exact_mod_cast q.centralBinom_pos
  have e : (((4 * q).factorial * q.factorial ^ 4 : ℕ) / ((2 * q).factorial ^ 4 : ℕ) : ℝ) =
      (2 * q).centralBinom / q.centralBinom ^ 2 := by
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

end Shufflemath.HumanTime
