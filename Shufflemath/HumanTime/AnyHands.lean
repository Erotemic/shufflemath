module

public import Shufflemath.HumanTime.Halves

@[expose] public section

/-!
# Any fixed number of piles: the chain mixes at a rate that improves with the deck

`p` piles trade cards by an even table: `q` cards from each pile to each other one, and a few more stay.  Every eigenvalue `a ≠ 0` of a round has
`a² ≤ C / q`, with `C` a function of `p` alone (`even_eigen`), for three reasons.

* Few cards: they hardly notice that places are taken, so the pile a card came from says little about the pile it goes to
  (`few_ratio`).
* More cards: all squared eigenvalues add up to a power of `q` with a fixed exponent (`total_le`), and each has a higher
  power of `q` copies.
* So many cards that fewer are left than a pile holds: there is no such statistic (`many_cards`).
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ}

/-! ### All eigenvalues at once -/

lemma TraceLe.mono {B : Module.End ℝ (Perm (Fin N) → ℝ)} {t : ℝ} (h : TraceLe B univ t) (S : Finset (Fin N)) :
    TraceLe B S t := fun s => by
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)).trans (h.all s)
  exact_mod_cast Submodule.finrank_mono inf_le_left

/-- If few cards have a small trace, all cards some trace, and there is nothing on nearly all cards, every eigenvalue is small. -/
theorem Fair.eigen_le {B : Module.End ℝ (Perm (Fin N) → ℝ)} (h : Fair B) {K q : ℕ} {δ t c : ℝ}
    (few : ∀ S : Finset (Fin N), #S ≤ K → TraceLe B S δ) (all : TraceLe B univ t) (t0 : 0 ≤ t)
    (none : ∀ a ≠ 0, ∀ S : Finset (Fin N), N < #S + q ∨ (N - #S) ^ 2 < #S * q →
      Module.End.eigenspace B a ⊓ cleans S = ⊥)
    (h1 : δ ≤ c) (h2 : t * (q + 1) ≤ c * (K + q).choose K) {a : ℝ} (a0 : a ≠ 0)
    (ne : Module.End.eigenspace B a ≠ ⊥) : a ^ 2 ≤ c := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin N), Module.End.eigenspace B a ⊓ cleans S ≠ ⊥ := by
    by_contra none
    push Not at none
    have d := h.dim_le a
    rw [sum_eq_zero fun S _ => by rw [none S, finrank_bot]] at d
    exact ne (Submodule.finrank_eq_zero.mp (Nat.le_zero.mp d))
  rcases Nat.lt_or_ge K #S with big | small
  · have big' : ¬(N < #S + q ∨ (N - #S) ^ 2 < #S * q) := fun x => hS (none a a0 S x)
    push Not at big'
    obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := #S + q) (by simpa using big'.1)
    have low := h.eigen_low (by omega) (all.mono J) hS
    have o := overlap_le' (N := N) (J := #J) (k := #S) (by omega) (by omega)
      (by rw [hJ, Nat.add_sub_cancel_left]; exact big'.2)
    rw [hJ] at low o
    have c0 : (0 : ℝ) < (K + q).choose K := by exact_mod_cast Nat.choose_pos (by omega)
    have grow : ((K + q).choose K : ℝ) ≤ (#S + q).choose #S := by
      rw [Nat.choose_symm_add, Nat.choose_symm_add]
      exact_mod_cast Nat.choose_le_choose q (by omega)
    refine le_of_mul_le_mul_right ?_ c0
    calc _ ≤ a ^ 2 * (#S + q).choose #S := mul_le_mul_of_nonneg_left grow (sq_nonneg a)
      _ ≤ _ := low
      _ ≤ t * (q + 1) := mul_le_mul_of_nonneg_left (o.trans (by push_cast; linarith)) t0
      _ ≤ _ := h2
  · have low := h.eigen_low le_rfl (few S small) hS
    have o : overlap N #S #S = 1 := by simp [overlap]
    rw [o, Nat.choose_self, Nat.cast_one, mul_one, mul_one] at low
    exact low.trans h1

/-- Then so are the powers. -/
theorem Fair.powers_le {B : Module.End ℝ (Perm (Fin N) → ℝ)} (h : Fair B) {c t : ℝ} (all : TraceLe B univ t)
    (small : ∀ a ≠ 0, Module.End.eigenspace B a ≠ ⊥ → a ^ 2 ≤ c) (c0 : 0 ≤ c) (R : ℕ) :
    powers h.symmetric (2 * (R + 1)) ≤ c ^ R * t := by
  rw [powers_eq]
  refine le_trans (sum_le_sum fun a _ => ?_) ((mul_sum _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_left (all.all (univ.image (h.symmetric.eigenvalues rfl))) (pow_nonneg c0 R)))
  have e : Module.finrank ℝ (Module.End.eigenspace (onVec B) a) = Module.finrank ℝ (Module.End.eigenspace B a) := by
    rw [eigen_map]; exact (vec.submoduleMap _).finrank_eq.symm
  rw [e, ← mul_assoc]
  by_cases z : Module.End.eigenspace B a = ⊥
  · rw [z, finrank_bot]; simp
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [pow_mul, pow_succ]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg a)
  by_cases a0 : a = 0
  · subst a0
    rcases R with _ | R
    · simp
    · simpa using pow_nonneg c0 (R + 1)
  · exact pow_le_pow_left₀ (sq_nonneg a) (small a a0 z) R

/-! ### Traces of an even table -/

section Table

variable {C : Type*} [Fintype C] [DecidableEq C] {v : Fin N → C} {n : C → ℕ} {T : C → C → ℕ} {κ : Perm (Fin N)}

omit [DecidableEq C] in
lemma wears_none {C : Type*} [Fintype C] [DecidableEq C] (v : Fin N → C) (z : Fin N → C) : wears v ∅ z = N.factorial := by
  simp [count_colours, want]

/-- Few cards: where they are says little about where they go. -/
lemma few_ratio {K : ℕ} {E : ℝ} (E0 : 0 ≤ E) (hroom : ∀ i, room v i = n i)
    (hT : ∀ i j, room (fun x => (v (κ x), v x)) (i, j) = T i j) (hK : ∀ i, K ≤ n i) (KN : K ≤ N)
    (even : ∀ i j, (T i j * N : ℝ) ≤ E * ((n i - K) * (n j - K))) (z : Fin N → C × C) {S : Finset (Fin N)} (hS : #S ≤ K) :
    (wears (fun x => (v (κ x), v x)) S z : ℝ) * N.factorial ≤
      E ^ #S * (wears v S (fun c => (z c).1) * wears v S fun c => (z c).2) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [wears_none]
  | insert c S hc ih =>
    rw [card_insert_of_notMem hc] at hS ⊢
    have ih := ih (by omega)
    have d0 : (0 : ℝ) < (N - #S : ℕ) := by exact_mod_cast (by omega : 0 < N - #S)
    have dN : ((N - #S : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
    have up : (wears (fun x => (v (κ x), v x)) (insert c S) z : ℝ) * (N - #S : ℕ) ≤
        wears (fun x => (v (κ x), v x)) S z * T (z c).1 (z c).2 := by
      have := wears_insert (fun x => (v (κ x), v x)) z hc
      rw [show z c = ((z c).1, (z c).2) from rfl, hT] at this
      exact_mod_cast this.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have down : ∀ y : Fin N → C, (wears v S y : ℝ) * (n (y c) - K) ≤ wears v (insert c S) y * (N - #S : ℕ) := by
      intro y
      have w : want S y (y c) ≤ K := (card_filter_le _ _).trans (by omega)
      have := wears_insert v y hc
      rw [hroom] at this
      have := (Nat.mul_le_mul_left (wears v S y) (Nat.sub_le_sub_left w (n (y c)))).trans this.ge
      rw [← Nat.cast_sub (hK _)]
      exact_mod_cast this
    have n0 : ∀ i, (0 : ℝ) ≤ n i - K := fun i => sub_nonneg.mpr (by exact_mod_cast hK i)
    have dd := mul_le_mul (down fun c => (z c).1) (down fun c => (z c).2)
      (mul_nonneg (Nat.cast_nonneg _) (n0 _)) (by positivity)
    refine le_of_mul_le_mul_right ?_ (mul_pos d0 d0)
    calc _ = (wears (fun x => (v (κ x), v x)) (insert c S) z * (N - #S : ℕ) : ℝ) * ((N - #S : ℕ) * N.factorial) := by ring
      _ ≤ (wears (fun x => (v (κ x), v x)) S z * T (z c).1 (z c).2) * (N * N.factorial) := by gcongr
      _ = (wears (fun x => (v (κ x), v x)) S z * N.factorial) * (T (z c).1 (z c).2 * N) := by ring
      _ ≤ (E ^ #S * (wears v S (fun c => (z c).1) * wears v S fun c => (z c).2)) *
          (E * ((n (z c).1 - K) * (n (z c).2 - K))) := mul_le_mul ih (even _ _) (by positivity) (by positivity)
      _ = E ^ (#S + 1) * ((wears v S (fun c => (z c).1) * (n (z c).1 - K)) *
          (wears v S (fun c => (z c).2) * (n (z c).2 - K))) := by ring
      _ ≤ E ^ (#S + 1) * (_ * _) := mul_le_mul_of_nonneg_left dd (by positivity)
      _ = _ := by ring

lemma few_trace {K : ℕ} {E : ℝ} (E1 : 1 ≤ E) (hκ : κ * κ = 1) (a₀ : C) (hroom : ∀ i, room v i = n i)
    (hT : ∀ i j, room (fun x => (v (κ x), v x)) (i, j) = T i j) (hK : ∀ i, K ≤ n i) (KN : K ≤ N)
    (even : ∀ i j, (T i j * N : ℝ) ≤ E * ((n i - K) * (n j - K))) (S : Finset (Fin N)) (hS : #S ≤ K) :
    TraceLe (round v κ) S (E ^ K - 1) := by
  refine ratio_trace hκ a₀ S fun x y => ?_
  refine (few_ratio (by linarith) hroom hT hK KN even (fun c => (paint S a₀ x c, paint S a₀ y c)) hS).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ E1 hS) (by positivity)

/-- There are at most `p ^ N` ways to colour the cards. -/
lemma factorial_le_colours (hroom : ∀ i, room v i = n i) (a₀ : C) :
    N.factorial ≤ Fintype.card C ^ N * ∏ i, (n i).factorial := by
  classical
  have fib := card_eq_sum_card_fiberwise (s := (univ : Finset (Perm (Fin N)))) (t := univ)
    (f := fun σ (d : ↥(univ : Finset (Fin N))) => v (σ d)) fun _ _ => mem_univ _
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at fib
  rw [fib]
  refine (sum_le_card_nsmul _ _ (∏ i, (n i).factorial) fun x _ => ?_).trans (le_of_eq (by simp))
  have : #(univ.filter fun σ : Perm (Fin N) => (fun d : ↥(univ : Finset (Fin N)) => v (σ d)) = x) =
      wears v univ (paint univ a₀ x) := by
    unfold wears; congr 1; ext σ; simp only [mem_filter, mem_univ, true_and, wears_paint]
  rw [this, count_colours, card_univ, Fintype.card_fin, Nat.sub_self, Nat.factorial_zero, one_mul]
  refine prod_le_prod fun i _ => ?_
  rw [hroom]
  rcases Nat.lt_or_ge (n i) (want univ (paint univ a₀ x) i) with h | h
  · rw [Nat.descFactorial_of_lt h]; exact Nat.zero_le _
  · rw [← Nat.factorial_mul_descFactorial h]; exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

end Table

/-- `p` equal piles: `(p q)!` is `p ^ (p q) q! ^ p` up to a factor `(p q) ^ p`. -/
lemma equal_piles {p q : ℕ} (hq : 0 < q) : p ^ (p * q) * q.factorial ^ p ≤ (p * q) ^ p * (p * q).factorial := by
  have step : ∀ m, p ^ (p * m) * m.factorial ^ p ≤ (p * (m + 1)).factorial := by
    intro m
    induction m with
    | zero => simp only [mul_zero, pow_zero, Nat.factorial_zero, one_pow, mul_one]; exact Nat.factorial_pos _
    | succ m ih =>
      calc _ = p ^ (p * m) * m.factorial ^ p * (p * (m + 1)) ^ p := by
            rw [Nat.factorial_succ, mul_pow, mul_pow, mul_add, pow_add, mul_one]; ring
        _ ≤ (p * (m + 1)).factorial * (p * (m + 1) + 1) ^ p := Nat.mul_le_mul ih (Nat.pow_le_pow_left (by omega) _)
        _ ≤ _ := Nat.factorial_mul_pow_le_factorial
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  calc _ = (p * (m + 1)) ^ p * (p ^ (p * m) * m.factorial ^ p) := by
        rw [Nat.succ_eq_add_one, Nat.factorial_succ, mul_pow, mul_pow, mul_add, pow_add, mul_one]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (step m)

/-! ### The even table -/

variable {p q : ℕ} {u : Fin N → Fin p} {κ : Perm (Fin N)}

/-- `q` cards from each pile to each other one; pile `i` keeps `q + r i`. -/
def evenTable (q : ℕ) (r : Fin p → ℕ) (i j : Fin p) : ℕ := if i = j then q + r i else q

lemma row_even (r : Fin p → ℕ) (i : Fin p) : ∑ j, evenTable q r i j = p * q + r i := by
  have : ∀ j, evenTable q r i j = q + if i = j then r i else 0 := fun j => by unfold evenTable; split_ifs <;> simp
  simp [this, sum_add_distrib]

/-- The squares of all eigenvalues add up to at most `(4 p q) ^ p²`, however large the deck. -/
theorem total_le {r : Fin p → ℕ} (hq : 2 * p ≤ q) (hr : ∀ i, r i ≤ 2 * p) (hκ : κ * κ = 1) (p0 : 0 < p)
    (hroom : ∀ i, room u i = p * q + r i)
    (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = evenTable q r i j) :
    TraceLe (round u κ) univ ((4 * (p * q)) ^ (p * p)) := by
  have q0 : 0 < q := by omega
  have total : ∑ i, (p * q + r i) = N := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := univ) (f := u) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fin] at this
    rw [this]; exact sum_congr rfl fun i _ => (hroom i).symm
  -- one row of the table against its pile
  have row : ∀ i, p ^ (p * q + r i) * ∏ j, (evenTable q r i j).factorial ≤
      (4 * (p * q)) ^ p * (p * q + r i).factorial := by
    intro i
    have diag : ∏ j, (evenTable q r i j).factorial ≤ q.factorial ^ p * (2 * q) ^ r i := by
      have e : ∀ j, (evenTable q r i j).factorial ≤ q.factorial * if i = j then (2 * q) ^ r i else 1 := by
        intro j
        unfold evenTable
        split_ifs
        · rw [← Nat.factorial_mul_ascFactorial]
          have := hr i
          exact Nat.mul_le_mul_left _ ((Nat.ascFactorial_le_pow_add q (r i)).trans (Nat.pow_le_pow_left (by omega) _))
        · rw [mul_one]
      refine (prod_le_prod fun j _ => e j).trans (le_of_eq ?_)
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_eq, ite_eq_left (mem_univ i)]
    calc _ ≤ p ^ (p * q + r i) * (q.factorial ^ p * (2 * q) ^ r i) := Nat.mul_le_mul_left _ diag
      _ = p ^ (p * q) * q.factorial ^ p * (2 ^ r i * (p * q) ^ r i) := by rw [pow_add, mul_pow, mul_pow]; ring
      _ ≤ (p * q) ^ p * (p * q).factorial * (2 ^ (2 * p) * (p * q + 1) ^ r i) :=
          Nat.mul_le_mul (equal_piles q0) (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (hr i))
            (Nat.pow_le_pow_left (by omega) _))
      _ = (4 * (p * q)) ^ p * ((p * q).factorial * (p * q + 1) ^ r i) := by rw [mul_pow, pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ Nat.factorial_mul_pow_le_factorial
  have rows := prod_le_prod fun i (_ : i ∈ (univ : Finset (Fin p))) => row i
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, total, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul] at rows
  have col := factorial_le_colours hroom ⟨0, p0⟩
  rw [Fintype.card_fin] at col
  set A := ∏ i, ∏ j, (evenTable q r i j).factorial
  set B := ∏ i, (p * q + r i).factorial
  have B0 : (0 : ℝ) < (B : ℕ) := by exact_mod_cast prod_pos fun i _ => (p * q + r i).factorial_pos
  have main : N.factorial * A ≤ (4 * (p * q)) ^ (p * p) * (B * B) :=
    calc _ ≤ p ^ N * B * A := Nat.mul_le_mul_right _ col
      _ = p ^ N * A * B := by ring
      _ ≤ (4 * (p * q)) ^ (p * p) * B * B := Nat.mul_le_mul_right _ rows
      _ = _ := by ring
  refine fun s => (full_trace hκ ⟨0, p0⟩ hroom hT s).trans ?_
  have main : (N.factorial * A : ℝ) ≤ (4 * (p * q)) ^ (p * p) * (B * B) := by exact_mod_cast main
  have : (N.factorial * ((A : ℕ) / (B : ℕ) ^ 2) : ℝ) ≤ (4 * (p * q)) ^ (p * p) := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity), sq]; exact main
  linarith

/-- What bounds the eigenvalues, up to the factor `1 / q`. -/
def spread (p : ℕ) : ℕ := (4 * p) ^ (p * p) * (p * p + 2).factorial

/-- **Every eigenvalue is small**: `a² ≤ spread p / q`. -/
theorem even_eigen {r : Fin p → ℕ} (p2 : 2 ≤ p) (hq : 8 * (p * p + 2) ^ 2 ≤ q) (hr : ∀ i, r i ≤ 2 * p) (hκ : κ * κ = 1)
    (hroom : ∀ i, room u i = p * q + r i)
    (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = evenTable q r i j) {a : ℝ} (a0 : a ≠ 0)
    (ne : Module.End.eigenspace (round u κ) a ≠ ⊥) : a ^ 2 ≤ spread p / q := by
  set K := p * p + 2 with hK
  have K6 : 6 ≤ K := by nlinarith
  have pK : 2 * p ≤ K := by nlinarith
  have Kq : K ≤ q := by nlinarith
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have total : N = p * (p * q) + ∑ i, r i := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := univ) (f := u) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fin] at this
    rw [this]
    refine (sum_congr rfl fun i _ => hroom i).trans ?_
    simp [sum_add_distrib]
  have rp : ∑ i, r i ≤ 2 * (p * p) := (sum_le_card_nsmul _ _ (2 * p) fun i _ => hr i).trans (le_of_eq (by simp; ring))
  have qpq : q ≤ p * q := Nat.le_mul_of_pos_left _ (by omega)
  have pN : p * q ≤ N := by have := Nat.le_mul_of_pos_left (p * q) (by omega : 0 < p); omega
  have KN : K ≤ N := by omega
  have fact : (720 : ℝ) ≤ K.factorial := by exact_mod_cast (Nat.factorial_le K6 : Nat.factorial 6 ≤ _)
  refine (round_fair hκ).eigen_le (K := K) (q := q) (δ := (1 + 8 * K / q) ^ K - 1) (t := (4 * (p * q)) ^ (p * p))
    (fun S hS => few_trace (by have : (0 : ℝ) ≤ 8 * K / q := by positivity
                               linarith) hκ ⟨0, by omega⟩ hroom hT (fun i => by omega) KN (fun i j => ?_) S hS)
    (total_le (by omega) hr hκ (by omega) hroom hT) (by positivity) ?_ ?_ ?_ a0 ne
  · -- few cards
    have Kq : (8 * K ^ 2 : ℝ) ≤ q := by exact_mod_cast hq
    have K6 : (6 : ℝ) ≤ K := by exact_mod_cast K6
    have pK : (2 * p : ℝ) ≤ K := by exact_mod_cast pK
    have p2 : (2 : ℝ) ≤ p := by exact_mod_cast p2
    have T : (evenTable q r i j : ℝ) ≤ q + 2 * p := by
      have := hr i
      exact_mod_cast (by unfold evenTable; split_ifs <;> omega : evenTable q r i j ≤ q + 2 * p)
    have Nle : (N : ℝ) ≤ p * p * (q + 2) := by exact_mod_cast (by rw [total]; nlinarith : N ≤ p * p * (q + 2))
    have big : ∀ i, (p * (q - K) : ℝ) ≤ ((p * q + r i : ℕ) : ℝ) - K := fun i => by
      push_cast; nlinarith [(Nat.cast_nonneg (r i) : (0 : ℝ) ≤ r i)]
    have qK : (0 : ℝ) ≤ q - K := by nlinarith
    have key : ((q + 2 * p) * (q + 2) : ℝ) ≤ (1 + 8 * K / q) * ((q - K) * (q - K)) := by
      rw [one_add_div q0.ne', div_mul_eq_mul_div, le_div_iff₀ q0]
      have a1 : ((q + 2 * p) * (q + 2) : ℝ) ≤ (q + K) ^ 2 := by nlinarith
      have a2 : ((q + K) ^ 2 * q : ℝ) ≤ (q + 8 * K) * ((q - K) * (q - K)) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ K * q) (by nlinarith : (0 : ℝ) ≤ q - 4 * K), sq_nonneg (K : ℝ),
          mul_nonneg (by positivity : (0 : ℝ) ≤ K) (sq_nonneg (K : ℝ))]
      nlinarith
    calc _ ≤ (q + 2 * p : ℝ) * (p * p * (q + 2)) := by gcongr
      _ = p * p * ((q + 2 * p) * (q + 2)) := by ring
      _ ≤ p * p * ((1 + 8 * K / q) * ((q - K) * (q - K))) := by gcongr
      _ = (1 + 8 * K / q) * ((p * (q - K)) * (p * (q - K))) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (big i) (big j) (by positivity) ?_) (by positivity)
        exact (by positivity : (0 : ℝ) ≤ p * (q - K)).trans (big i)
  · -- nearly all cards
    intro b b0 S hS
    have few : N - (p * q + r ⟨0, by omega⟩) < #S := by
      rcases hS with h | h
      · omega
      · by_contra c
        have S0 : #S ≠ 0 := fun z => by simp [z] at h
        have big : p * q ≤ N - #S := by omega
        have : #S * q ≤ (p * q) ^ 2 := by
          have : #S ≤ p * (p * q) := by
            have : p * (2 * p) ≤ p * q := Nat.mul_le_mul_left _ (by omega)
            have : p * (2 * p) = 2 * (p * p) := by ring
            omega
          calc _ ≤ p * (p * q) * q := Nat.mul_le_mul_right _ this
            _ = _ := by ring
        exact absurd (this.trans (Nat.pow_le_pow_left big 2)) (by omega)
    rw [eq_bot_iff]
    rintro g ⟨hg, cl⟩
    refine many_cards (u := u) ⟨0, by omega⟩ (fun π hπ σ => ?_) cl (by rwa [hroom])
    have ev := Module.End.mem_eigenspace_iff.mp hg
    have : g = b⁻¹ • round u κ g := by rw [ev, smul_smul, inv_mul_cancel₀ b0, one_smul]
    rw [this, Pi.smul_apply, Pi.smul_apply, round_coloured κ g π hπ]
  · -- `(1 + x / K) ^ K ≤ 1 + 2 x` for `x ≤ 1`
    have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have x1 : (8 * K * K / q : ℝ) ≤ 1 := by rw [div_le_one q0]; exact_mod_cast (by nlinarith : 8 * K * K ≤ q)
    have x0 : (0 : ℝ) ≤ 8 * K * K / q := by positivity
    have e : (1 + 8 * K / q : ℝ) ^ K ≤ Real.exp (8 * K * K / q) := by
      refine (pow_le_pow_left₀ (b := Real.exp (8 * K / q)) (by positivity)
        (by linarith [Real.add_one_le_exp (8 * K / q : ℝ)]) K).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; ring_nf
    have f := (abs_le.mp (Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg x0]))).2
    rw [abs_of_nonneg x0] at f
    refine (show _ ≤ 2 * (8 * K * K / q : ℝ) by linarith).trans ?_
    rw [mul_div_assoc', div_le_div_iff_of_pos_right q0]
    have : 2 * (8 * K * K) ≤ spread p := by
      have a : 256 ≤ (4 * p) ^ (p * p) :=
        calc 256 = 4 ^ 4 := by norm_num
          _ ≤ (4 * p) ^ 4 := Nat.pow_le_pow_left (by omega) _
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
      have b : K * (K - 1) ≤ K.factorial := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ K)
        rw [hk, show 2 + k = k + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, Nat.add_sub_cancel]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ k.factorial_pos)
      have c : K * K ≤ 2 * (K * (K - 1)) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ K)
        rw [hk, show 2 + k - 1 = k + 1 by omega]; nlinarith
      calc _ = 16 * (K * K) := by ring
        _ ≤ 256 * K.factorial := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ a
    exact_mod_cast this
  · -- more cards
    have copies : ((q + 1) ^ K : ℝ) ≤ K.factorial * (K + q).choose K := by
      have := Nat.pow_succ_le_ascFactorial (q + 1) K
      rw [Nat.ascFactorial_eq_factorial_mul_choose, add_comm q K] at this
      exact_mod_cast this
    rw [div_mul_eq_mul_div, le_div_iff₀ q0]
    have sp : (spread p : ℝ) = (4 * p) ^ (p * p) * K.factorial := by simp [spread, hK]
    rw [sp]
    calc _ = (4 * p : ℝ) ^ (p * p) * (q ^ (p * p) * (q + 1) * q) := by rw [← mul_assoc, mul_pow]; ring
      _ ≤ (4 * p : ℝ) ^ (p * p) * ((q + 1) ^ (p * p) * (q + 1) * (q + 1)) := by gcongr <;> linarith
      _ = (4 * p : ℝ) ^ (p * p) * (q + 1) ^ K := by rw [hK]; ring
      _ ≤ (4 * p : ℝ) ^ (p * p) * (K.factorial * (K + q).choose K) := by gcongr
      _ = _ := by ring

/-- **The powers of a round of an even table** gain a factor `q / spread p` with every round. -/
theorem even_powers {r : Fin p → ℕ} (p2 : 2 ≤ p) (hq : 8 * (p * p + 2) ^ 2 ≤ q) (hr : ∀ i, r i ≤ 2 * p) (hκ : κ * κ = 1)
    (hroom : ∀ i, room u i = p * q + r i)
    (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = evenTable q r i j) (R : ℕ) :
    powers (round_fair (u := u) hκ).symmetric (2 * (R + 1)) ≤ (spread p / q) ^ R * (4 * (p * q)) ^ (p * p) :=
  (round_fair hκ).powers_le (total_le (by nlinarith) hr hκ (by omega) hroom hT)
    (fun _ a0 ne => even_eigen p2 hq hr hκ hroom hT a0 ne) (by positivity) R

end Shufflemath.HumanTime
