module

public import Shufflemath.HumanTime.Passes

@[expose] public section

/-!
# Statistics of few cards are nearly orthogonal

`σ c` is the place of card `c`.  A statistic is `Clean S` if it depends only on the places of
the cards `S` and has mean 0 over the place of each of them, the others being fixed.  Two
clean statistics of `k` cards whose card sets differ in `j` cards have correlation at most
`1 / (N - k).choose j` (`clean_corr`).  So the copies of one clean statistic on many card
sets span many dimensions (`rank_bound`).
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ} {S S' : Finset (Fin N)} {f h : Perm (Fin N) → ℝ}

structure Clean (S : Finset (Fin N)) (f : Perm (Fin N) → ℝ) : Prop where
  /-- Exchanging two other cards changes nothing. -/
  other : ∀ a ∉ S, ∀ b ∉ S, ∀ σ, f (σ * swap a b) = f σ
  /-- Mean 0 over the places a card of `S` can have. -/
  mean : ∀ i ∈ S, ∀ σ, ∑ c ∈ Sᶜ, f (σ * swap i c) = -f σ

/-- Renaming the cards of a clean statistic. -/
lemma Clean.rename (hf : Clean S f) (π : Perm (Fin N)) :
    Clean (S.map π.toEmbedding) fun σ => f (σ * π) := by
  have conj : ∀ (σ : Perm (Fin N)) (a b), σ * swap (π a) (π b) * π = σ * π * swap a b := by
    intro σ a b
    rw [mul_assoc, mul_assoc, Equiv.mul_swap_eq_swap_mul]
  have out : ∀ a, a ∉ S.map π.toEmbedding → ∃ a' ∉ S, π a' = a := fun a ha =>
    ⟨π.symm a, fun m => ha (mem_map.mpr ⟨_, m, by simp⟩), by simp⟩
  refine ⟨fun a ha b hb σ => ?_, fun i hi σ => ?_⟩
  · obtain ⟨a, ha', rfl⟩ := out a ha
    obtain ⟨b, hb', rfl⟩ := out b hb
    rw [conj, hf.other a ha' b hb']
  · obtain ⟨i, hi', rfl⟩ := mem_map.mp hi
    have e : (S.map π.toEmbedding)ᶜ = Sᶜ.map π.toEmbedding := by
      ext x; simp [mem_map_equiv]
    rw [e, sum_map, ← hf.mean i hi']
    exact sum_congr rfl fun c _ => congrArg f (conj σ i c)

/-- Mean product. -/
noncomputable def inner (f h : Perm (Fin N) → ℝ) : ℝ := avg fun σ => f σ * h σ

lemma inner_shift (f h : Perm (Fin N) → ℝ) (π : Perm (Fin N)) :
    inner (fun σ => f (σ * π)) (fun σ => h (σ * π)) = inner f h :=
  congrArg (· / _) (Equiv.sum_comp (Equiv.mulRight π) fun σ => f σ * h σ)

lemma abs_inner_le {B : ℝ} (hf : inner f f ≤ B) (hh : inner h h ≤ B) : |inner f h| ≤ B := by
  have key : ∀ s : ℝ, s ^ 2 = 1 → s * inner f h ≤ B := by
    intro s hs
    have p : 0 ≤ avg fun σ => (f σ - s * h σ) ^ 2 :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    have e : (avg fun σ => (f σ - s * h σ) ^ 2) = inner f f - 2 * (s * inner f h) + s ^ 2 * inner h h := by
      simp only [inner, avg, mul_div_assoc', mul_sum, ← sub_div, ← add_div, ← sum_sub_distrib,
        ← sum_add_distrib]
      exact congrArg (· / _) (sum_congr rfl fun _ _ => by ring)
    rw [e, hs] at p
    linarith
  exact abs_le.mpr ⟨by linarith [key (-1) (by norm_num)], by linarith [key 1 (by norm_num)]⟩

/-- Clean statistics of `k` cards that differ in `j` cards are nearly orthogonal. -/
theorem clean_corr {k : ℕ} {B : ℝ} (j : ℕ) (hj : j + k ≤ N) (hf : Clean S f) (hh : Clean S' h)
    (hS : #S = k) (hS' : #S' = k) (diff : #(S' \ S) = j) (bf : inner f f ≤ B) (bh : inner h h ≤ B) :
    |inner f h| * (N - k).choose j ≤ B := by
  induction j generalizing S' h with
  | zero => simpa using abs_inner_le bf bh
  | succ j ih =>
    obtain ⟨i, hi⟩ : (S' \ S).Nonempty := card_pos.mp (by omega)
    have hi' := mem_sdiff.mp hi
    have diff' : #(S \ S') = j + 1 := by rw [card_sdiff_comm (hS.trans hS'.symm), diff]
    -- cards outside both sets
    have free : #(S'ᶜ \ (S \ S')) = N - k - (j + 1) := by
      rw [card_sdiff_of_subset fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, card_compl,
        Fintype.card_fin, hS', diff']
    have same : ∀ c ∈ S'ᶜ \ (S \ S'), inner f (fun σ => h (σ * swap i c)) = inner f h := by
      intro c hc
      have hcS : c ∉ S := fun m => (mem_sdiff.mp hc).2
        (mem_sdiff.mpr ⟨m, mem_compl.mp (mem_sdiff.mp hc).1⟩)
      rw [← inner_shift f h (swap i c)]
      congr 1; funext σ
      exact (hf.other i hi'.2 c hcS σ).symm
    have total : ∑ c ∈ S'ᶜ, inner f (fun σ => h (σ * swap i c)) = -inner f h := by
      simp only [inner, avg]
      rw [← sum_div, sum_comm, ← neg_div, ← sum_neg_distrib]
      refine congrArg (· / _) (sum_congr rfl fun σ _ => ?_)
      rw [← mul_sum, hh.mean i hi'.1]; ring
    have near : ∀ c ∈ S \ S', |inner f (fun σ => h (σ * swap i c))| * (N - k).choose j ≤ B := by
      intro c hc
      have hc' := mem_sdiff.mp hc
      refine ih (by omega) (hh.rename (swap i c)) (by rw [card_map, hS']) ?_
        ((inner_shift h h _).trans_le bh)
      have e : S'.map (swap i c).toEmbedding \ S = (S' \ S).erase i := by
        ext x
        simp only [mem_sdiff, mem_erase, mem_map_equiv, symm_swap]
        by_cases xi : x = i
        · subst xi; simp [hc'.2]
        by_cases xc : x = c
        · subst xc; simp [hc'.1]
        · rw [swap_apply_of_ne_of_ne xi xc]; simp [xi]
      rw [e, card_erase_of_mem hi, diff, Nat.add_sub_cancel]
    rw [← sum_sdiff (s₁ := S \ S') fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2,
      sum_congr rfl same, sum_const, free, nsmul_eq_mul] at total
    have sum_near : |∑ c ∈ S \ S', inner f (fun σ => h (σ * swap i c))| * (N - k).choose j ≤
        (j + 1) * B := by
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
      rw [sum_mul]
      refine (sum_le_sum near).trans (le_of_eq ?_)
      rw [sum_const, diff', nsmul_eq_mul]; push_cast; ring
    have e : ∑ c ∈ S \ S', inner f (fun σ => h (σ * swap i c)) =
        -((N - k - (j + 1) : ℕ) + 1) * inner f h := by linarith
    have pos : (0 : ℝ) ≤ (N - k - (j + 1) : ℕ) + 1 := by positivity
    rw [e, abs_mul, abs_neg, abs_of_nonneg pos] at sum_near
    have binom : ((N - k).choose (j + 1) : ℝ) * (j + 1) =
        (N - k).choose j * ((N - k - (j + 1) : ℕ) + 1) := by
      have := Nat.choose_succ_right_eq (N - k) j
      rw [show N - k - j = N - k - (j + 1) + 1 by omega] at this
      exact_mod_cast this
    have : (|inner f h| * (N - k).choose (j + 1)) * (j + 1) ≤ B * (j + 1) := by
      rw [mul_assoc, binom]; linarith
    exact le_of_mul_le_mul_right this (by positivity)

/-- If `n` unit vectors lie in a space of dimension `d`, the squares of all their products add
up to at least `n ^ 2 / d`. -/
theorem rank_bound {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → κ → ℝ)
    (unit : ∀ i, ∑ a, x i a ^ 2 = 1) :
    (Fintype.card ι : ℝ) ^ 2 ≤ Fintype.card κ * ∑ i, ∑ j, (∑ a, x i a * x j a) ^ 2 := by
  -- both sides through the matrix `∑ i, x i a * x i b`
  have flip : ∑ i, ∑ j, (∑ a, x i a * x j a) ^ 2 = ∑ a, ∑ b, (∑ i, x i a * x i b) ^ 2 := by
    simp only [sq, sum_mul_sum]
    calc _ = ∑ i, ∑ a, ∑ j, ∑ b, x i a * x j a * (x i b * x j b) :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, x i a * x j a * (x i b * x j b) := by
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_comm
      _ = _ := by
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have trace : ∑ a, ∑ i, x i a * x i a = Fintype.card ι := by
    rw [sum_comm]
    simp only [← sq, unit, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [flip, ← trace]
  refine (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a => ∑ i, x i a * x i a)).trans ?_
  rw [card_univ]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  exact single_le_sum (f := fun b => (∑ i, x i a * x i b) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)

end Shufflemath.HumanTime
