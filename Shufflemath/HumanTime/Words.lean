module

public import Mathlib

@[expose] public section

/-!
# Sums over words, as coefficients of polynomials

A weight `W` of the letter counts, summed over all words of `n` letters (`total`), is `n!` times
a coefficient of a polynomial, and disjoint alphabets multiply (`Gen.mul`).  A coefficient of a
polynomial with natural coefficients can be read off its value at one large number
(`coeff_eq`), which the kernel computes fast.
-/

namespace Shufflemath.HumanTime

open Finset Polynomial

variable {C : Type*} [DecidableEq C]

/-- One more letter `a`. -/
def more (a : C) (k : C → ℕ) : C → ℕ := fun b => k b + if b = a then 1 else 0

/-- `W` of the letter counts, summed over all words of `n` letters from `A`. -/
def total (A : Finset C) : ((C → ℕ) → ℕ) → ℕ → ℕ
  | W, 0 => W 0
  | W, n + 1 => ∑ a ∈ A, total A (fun k => W (more a k)) n

lemma total_add (A : Finset C) (W V : (C → ℕ) → ℕ) (n : ℕ) :
    total A (fun k => W k + V k) n = total A W n + total A V n := by
  induction n generalizing W V with
  | zero => rfl
  | succ n ih => simp only [total, ih, sum_add_distrib]

/-- Letter counts of a word. -/
def counts {X : Type*} [Fintype X] (x : X → C) (a : C) : ℕ := #(univ.filter fun i => x i = a)

lemma counts_cons {n : ℕ} (a : C) (x : Fin n → C) :
    counts (Fin.cons a x : Fin (n + 1) → C) = more a (counts x) := by
  funext b
  simp only [counts, more, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, eq_comm]
  exact add_comm _ _

lemma total_fin [Fintype C] (W : (C → ℕ) → ℕ) (n : ℕ) :
    total univ W n = ∑ x : Fin n → C, W (counts x) := by
  induction n generalizing W with
  | zero =>
    rw [Fintype.sum_unique, total]
    congr 1
  | succ n ih =>
    rw [total, ← (Fin.consEquiv fun _ => C).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [ih]
    exact sum_congr rfl fun x _ => (congrArg W (counts_cons a x)).symm

/-- `total` as a sum over the words on any index set. -/
lemma total_eq [Fintype C] {X : Type*} [Fintype X] [DecidableEq X] (W : (C → ℕ) → ℕ) :
    total univ W (Fintype.card X) = ∑ x : X → C, W (counts x) := by
  rw [total_fin]
  refine Fintype.sum_equiv ((Fintype.equivFin X).symm.arrowCongr (Equiv.refl C)) _ _ fun x => ?_
  congr 1; funext a
  exact card_equiv (Fintype.equivFin X).symm fun i => by simp

/-- Renaming the letters. -/
lemma total_comp [Fintype C] (e : C ≃ C) (W : (C → ℕ) → ℕ) (n : ℕ) :
    total univ (fun k => W (k ∘ e)) n = total univ W n := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ← e.sum_comp]
    refine sum_congr rfl fun a _ => ?_
    rw [← ih fun k => W (more a k)]
    congr 1; funext k; congr 1; funext b
    simp [more]

/-- Words over two alphabets: choose the places of the first one. -/
lemma total_union {A B : Finset C} (d : Disjoint A B) {W V : (C → ℕ) → ℕ}
    (hW : ∀ b ∈ B, ∀ k, W (more b k) = W k) (hV : ∀ a ∈ A, ∀ k, V (more a k) = V k) (n : ℕ) :
    total (A ∪ B) (fun k => W k * V k) n =
      ∑ m ∈ antidiagonal n, n.choose m.1 * (total A W m.1 * total B V m.2) := by
  have swap : ∀ (a b : C) (k : C → ℕ), more a (more b k) = more b (more a k) := fun a b k => by
    funext c; simp only [more]; ring
  induction n generalizing W V with
  | zero => simp [total]
  | succ n ih =>
    rw [total, sum_union d]
    have left : ∀ a ∈ A, total (A ∪ B) (fun k => W (more a k) * V (more a k)) n =
        ∑ m ∈ antidiagonal n, n.choose m.1 *
          (total A (fun k => W (more a k)) m.1 * total B V m.2) := fun a ha => by
      simp only [hV a ha]
      exact ih (fun b hb k => by rw [swap, hW b hb]) hV
    have right : ∀ b ∈ B, total (A ∪ B) (fun k => W (more b k) * V (more b k)) n =
        ∑ m ∈ antidiagonal n, n.choose m.1 *
          (total A W m.1 * total B (fun k => V (more b k)) m.2) := fun b hb => by
      simp only [hW b hb]
      exact ih hW fun a ha k => by rw [swap, hV a ha]
    rw [sum_congr rfl left, sum_congr rfl right, sum_comm, sum_comm (s := B)]
    simp only [← mul_sum, ← sum_mul]
    have := sum_antidiagonal_choose_succ_mul (R := ℕ) (fun i j => total A W i * total B V j) n
    simp only [Nat.cast_id] at this
    rw [this, add_comm]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun m hm => ?_)
    rw [← mem_antidiagonal.mp hm, Nat.choose_symm_add]
    rfl

/-! ### Generating functions -/

/-- `P` generates the sums of `W` over words. -/
def Gen (A : Finset C) (W : (C → ℕ) → ℕ) (P : ℕ[X]) : Prop :=
  ∀ n, total A W n = n.factorial * P.coeff n

lemma Gen.mul {A B : Finset C} (d : Disjoint A B) {W V : (C → ℕ) → ℕ} {P Q : ℕ[X]}
    (hP : Gen A W P) (hQ : Gen B V Q)
    (hW : ∀ b ∈ B, ∀ k, W (more b k) = W k) (hV : ∀ a ∈ A, ∀ k, V (more a k) = V k) :
    Gen (A ∪ B) (fun k => W k * V k) (P * Q) := by
  intro n
  rw [total_union d hW hV, coeff_mul, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_antidiagonal.mp hm
  rw [hP, hQ, ← hm, ← Nat.add_choose_mul_factorial_mul_factorial m.1 m.2]
  rw [Nat.choose_symm_add]
  ring

lemma gen_empty : Gen (∅ : Finset C) (fun _ => 1) 1 := by
  intro n
  cases n with
  | zero => simp [total]
  | succ n => simp [total, coeff_one]

lemma more_self (a : C) (k : C → ℕ) : more a k a = k a + 1 := by simp [more]
lemma more_ne {a b : C} (h : b ≠ a) (k : C → ℕ) : more a k b = k b := by simp [more, h]

/-- One letter. -/
lemma gen_one (a : C) {c : ℕ → ℕ} {P : ℕ[X]} (h : ∀ n, c n = n.factorial * P.coeff n) :
    Gen {a} (fun k => c (k a)) P := by
  intro n
  rw [← h]
  clear h
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [total, sum_singleton]
    simp only [more_self]
    exact ih (c := fun m => c (m + 1))

/-- A product over blocks of letters. -/
lemma gen_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {A : ι → Finset C}
    {W : ι → (C → ℕ) → ℕ} {P : ι → ℕ[X]} (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j))
    (h : ∀ i ∈ s, Gen (A i) (W i) (P i))
    (hW : ∀ i ∈ s, ∀ b ∉ A i, ∀ k, W i (more b k) = W i k) :
    Gen (s.biUnion A) (fun k => ∏ i ∈ s, W i k) (∏ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => simpa using gen_empty
  | insert i s hi ih =>
    have ne : ∀ j ∈ s, i ≠ j := fun j hj e => hi (e ▸ hj)
    have dis : ∀ j ∈ s, Disjoint (A i) (A j) := fun j hj =>
      d i (mem_insert_self _ _) j (mem_insert_of_mem hj) (ne j hj)
    simp only [prod_insert hi, biUnion_insert]
    refine Gen.mul ((disjoint_biUnion_right _ _ _).mpr dis) (h i (mem_insert_self _ _))
      (ih (fun a ha b hb => d a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
        (fun j hj => h j (mem_insert_of_mem hj)) fun j hj => hW j (mem_insert_of_mem hj)) ?_ ?_
    · intro b hb k
      obtain ⟨j, hj, hb⟩ := mem_biUnion.mp hb
      exact hW i (mem_insert_self _ _) b (fun m => (disjoint_left.mp (dis j hj)) m hb) k
    · intro a ha k
      exact prod_congr rfl fun j hj =>
        hW j (mem_insert_of_mem hj) a (disjoint_left.mp (dis j hj) ha) k

/-- A factor that depends on the number of letters. -/
lemma total_length (A : Finset C) (h : ℕ → ℕ) (W : (C → ℕ) → ℕ) (n : ℕ) :
    total A (fun k => h (∑ a ∈ A, k a) * W k) n = h n * total A W n := by
  induction n generalizing h W with
  | zero => simp [total]
  | succ n ih =>
    rw [total, total, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [← ih fun m => h (m + 1)]
    congr 1; funext k; congr 2
    simp only [more, sum_add_distrib, sum_ite_eq', ha, ite_true]

/-! ### Coefficients from one value -/

/-- Coefficient `J` of a polynomial with coefficients below `w`, from its value at `w`. -/
def digit (w v J : ℕ) : ℕ := v / w ^ J % w

lemma coeff_eq {P : ℕ[X]} {w : ℕ} (h : P.eval 1 < w) (J : ℕ) : P.coeff J = digit w (P.eval w) J := by
  have w0 : 0 < w := by omega
  induction J generalizing P with
  | zero =>
    have e : P.eval w = w * P.divX.eval w + P.coeff 0 := by
      conv_lhs => rw [← divX_mul_X_add P]
      simp [mul_comm]
    have lt : P.coeff 0 < w := by
      have : P.eval 1 = P.divX.eval 1 + P.coeff 0 := by
        conv_lhs => rw [← divX_mul_X_add P]
        simp
      omega
    rw [digit, pow_zero, Nat.div_one, e, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
  | succ J ih =>
    have e : P.eval w = w * P.divX.eval w + P.coeff 0 := by
      conv_lhs => rw [← divX_mul_X_add P]
      simp [mul_comm]
    have e1 : P.eval 1 = P.divX.eval 1 + P.coeff 0 := by
      conv_lhs => rw [← divX_mul_X_add P]
      simp
    have lt : P.coeff 0 < w := by omega
    rw [← coeff_divX, ih (by omega), digit, digit, pow_succ', ← Nat.div_div_eq_div_mul, e,
      Nat.mul_add_div w0, Nat.div_eq_of_lt lt, add_zero]

end Shufflemath.HumanTime
