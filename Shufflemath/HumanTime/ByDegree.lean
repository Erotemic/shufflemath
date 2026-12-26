module

public import Shufflemath.HumanTime.ShuffleNorm

@[expose] public section

/-!
# A pile and two resting cards: the distance by degree

Phases reorder a pile (`reorder`, with any densities `D r`), and between them a fixed move `t` takes place.  A statistic is split into a part
that adds up functions of one card, and a `Flat` rest.

* The first part follows the law of the places that one place draws from.
* For the rest, write the last phase as a perfect one plus an error.  Behind the perfect one only the two cards at rest count, so their
  law bounds that term.  The error shrinks the statistic by a factor `ν`, and it stays flat, so the phase before can be treated alike.

`runs_near` adds this up.  Lists of phases start with the last one.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N s : ℕ}

/-! ### Means and sizes -/

/-- Root mean square. -/
noncomputable def size {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := √(avg fun x => f x ^ 2)

section Size

variable {α : Type*} [Fintype α]

lemma mean_sq_nonneg (f : α → ℝ) : 0 ≤ avg fun x => f x ^ 2 := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma size_nonneg (f : α → ℝ) : 0 ≤ size f := Real.sqrt_nonneg _

lemma size_sq (f : α → ℝ) : size f ^ 2 = avg fun x => f x ^ 2 := Real.sq_sqrt (mean_sq_nonneg f)

lemma size_le {f : α → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : (avg fun x => f x ^ 2) ≤ b ^ 2) : size f ≤ b := Real.sqrt_le_iff.mpr ⟨hb, h⟩

/-- Cauchy and Schwarz. -/
lemma avg_mul_le (f g : α → ℝ) : |avg fun x => f x * g x| ≤ size f * size g := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (size_nonneg f) (size_nonneg g))
  rw [mul_pow, size_sq, size_sq]
  simp only [avg]
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

lemma sum_mul_le (f g : α → ℝ) : |∑ x, f x * g x| ≤ √(∑ x, f x ^ 2) * √(∑ x, g x ^ 2) := by
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)

end Size

/-! ### Two places of a random order -/

/-- Two places hold every pair of cards equally often. -/
lemma avg_pair {x y : Fin N} (ne : x ≠ y) (F : Fin N → Fin N → ℝ) :
    (avg fun σ : Perm (Fin N) => F (σ x) (σ y)) = (∑ a, ∑ b, if a = b then 0 else F a b) / (N * (N - 1)) := by
  let k : Fin N → Fin N → ℝ := fun a b => avg fun σ : Perm (Fin N) => if σ x = a ∧ σ y = b then 1 else 0
  have expand : ∀ F : Fin N → Fin N → ℝ, (avg fun σ : Perm (Fin N) => F (σ x) (σ y)) = ∑ a, ∑ b, F a b * k a b := fun F => by
    simp only [k, ← avg_mul, ← avg_fintype_sum]
    refine congrArg avg (funext fun σ => ?_)
    rw [sum_eq_single (σ x) (fun a _ h => sum_eq_zero fun b _ => by simp [h.symm]) (by simp),
      sum_eq_single (σ y) (fun b _ h => by simp [h.symm]) (by simp)]
    simp
  have diag : ∀ a, k a a = 0 := fun a => by
    have : ∀ σ : Perm (Fin N), ¬(σ x = a ∧ σ y = a) := fun σ h => ne (σ.injective (h.1.trans h.2.symm))
    simp only [k, this, ite_false]; simp [avg]
  have same : ∀ a b a' b', a ≠ b → a' ≠ b' → k a b = k a' b' := fun a b a' b' h h' => by
    let π : Perm (Fin N) := swap (swap a a' b) b' * swap a a'
    have c : swap a a' b ≠ a' := fun e => h (by
      have := congrArg (swap a a') e; rw [swap_apply_right] at this; simpa using this.symm)
    have pa : π a = a' := by simp only [π, Perm.mul_apply, swap_apply_left]; exact swap_apply_of_ne_of_ne c.symm h'
    have pb : π b = b' := by simp only [π, Perm.mul_apply, swap_apply_left]
    simp only [k]
    rw [← avg_mul_left π fun σ : Perm (Fin N) => if σ x = a' ∧ σ y = b' then (1 : ℝ) else 0]
    refine congrArg avg (funext fun σ => ?_)
    simp only [Perm.mul_apply, ← pa, ← pb, EmbeddingLike.apply_eq_iff_eq]
  have form : ∀ F : Fin N → Fin N → ℝ, (avg fun σ : Perm (Fin N) => F (σ x) (σ y)) = (∑ a, ∑ b, if a = b then 0 else F a b) * k x y := fun F => by
    rw [expand, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    split_ifs with e
    · rw [e, diag]; simp
    · rw [same a b x y e ne]
  have total := form fun _ _ => 1
  have cnt : (∑ a : Fin N, ∑ b : Fin N, if a = b then (0 : ℝ) else 1) = N * (N - 1) := by
    have : ∀ a : Fin N, (∑ b : Fin N, if a = b then (0 : ℝ) else 1) = N - 1 := fun a => by
      have : ∀ b : Fin N, (if a = b then (0 : ℝ) else 1) = 1 - if a = b then 1 else 0 := fun b => by split_ifs <;> simp
      simp [this]
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [avg_const, cnt] at total
  rw [form, eq_div_iff (left_ne_zero_of_mul (total ▸ one_ne_zero)), mul_assoc, mul_comm (k x y), ← total, mul_one]

lemma avg_one (x : Fin N) (g : Fin N → ℝ) : (avg fun σ : Perm (Fin N) => g (σ x)) = (∑ a, g a) / N := by
  have := sum_place x g
  have s0 : (0 : ℝ) < N := by exact_mod_cast x.pos
  rw [avg, div_eq_div_iff (by positivity) s0.ne']; linarith

/-! ### The part that adds up functions of one card -/

/-- No function of one card has a share in `f`. -/
def Flat (f : Perm (Fin N) → ℝ) : Prop := ∀ x c, (avg fun σ => if σ x = c then f σ else 0) = 0

lemma Flat.orth {f : Perm (Fin N) → ℝ} (hf : Flat f) (h : Fin N → Fin N → ℝ) : (avg fun σ => (∑ x, h x (σ x)) * f σ) = 0 := by
  have e : ∀ σ : Perm (Fin N), (∑ x, h x (σ x)) * f σ = ∑ x, ∑ c, h x c * if σ x = c then f σ else 0 := fun σ => by
    rw [sum_mul]; exact sum_congr rfl fun x _ => by simp
  simp only [e, avg_fintype_sum, avg_mul, hf _ _, mul_zero, sum_const_zero]

/-- **Every statistic of mean 0 is a sum of functions of one card and a flat rest.** -/
theorem split_one (hN : 2 ≤ N) {f : Perm (Fin N) → ℝ} (h0 : avg f = 0) : ∃ (h : Fin N → Fin N → ℝ) (g : Perm (Fin N) → ℝ),
    (∀ σ, f σ = ∑ x, h x (σ x) + g σ) ∧ Flat g ∧ (∀ x, ∑ c, h x c = 0) ∧
      (∑ x, ∑ c, h x c ^ 2) + (N - 1) * size g ^ 2 = (N - 1) * size f ^ 2 := by
  have n0 : (N : ℝ) ≠ 0 := by positivity
  have n1 : (N : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                  linarith
  let m : Fin N → Fin N → ℝ := fun x c => avg fun σ : Perm (Fin N) => if σ x = c then f σ else 0
  have row : ∀ x, ∑ c, m x c = 0 := fun x => by simp only [m, ← avg_fintype_sum]; simpa using h0
  have col : ∀ c, ∑ x, m x c = 0 := fun c => by
    simp only [m, ← avg_fintype_sum]
    refine (congrArg avg (funext fun σ : Perm (Fin N) => ?_)).trans h0
    rw [sum_eq_single (σ.symm c) (fun x _ h => ite_eq_right fun e => h (by rw [← e, symm_apply_apply])) (by simp)]
    simp
  let h : Fin N → Fin N → ℝ := fun x c => (N - 1) * m x c
  let f₁ : Perm (Fin N) → ℝ := fun σ => ∑ x, h x (σ x)
  -- `f₁` has the same shares as `f`
  have share : ∀ x c, (avg fun σ => if σ x = c then f₁ σ else 0) = m x c := fun a c => by
    have e : ∀ σ : Perm (Fin N), (if σ a = c then f₁ σ else 0) = ∑ x, if σ a = c then h x (σ x) else 0 := fun σ => by
      split_ifs <;> simp [f₁]
    have at_a : (avg fun σ : Perm (Fin N) => if σ a = c then h a (σ a) else 0) = h a c / N := by
      rw [avg_one a fun b => if b = c then h a b else 0]; simp
    have off : ∀ x, x ≠ a → (avg fun σ : Perm (Fin N) => if σ a = c then h x (σ x) else 0) = -h x c / (N * (N - 1)) := fun x ne => by
      rw [avg_pair ne.symm fun u v => if u = c then h x v else 0]
      congr 1
      rw [sum_eq_single c (fun u _ hu => sum_eq_zero fun v _ => by simp [hu]) (by simp)]
      have : ∀ v, (if c = v then (0 : ℝ) else if c = c then h x v else 0) = h x v - if c = v then h x v else 0 := fun v => by
        split_ifs <;> simp_all
      rw [sum_congr rfl fun v _ => this v, sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]
      simp only [h, ← mul_sum, row, mul_zero, zero_sub]
    simp only [e, avg_fintype_sum]
    rw [← add_sum_erase _ _ (mem_univ a), at_a, sum_congr rfl fun x hx => off x (ne_of_mem_erase hx), ← sum_div, sum_neg_distrib]
    have : ∑ x ∈ univ.erase a, h x c = -h a c := by
      have := add_sum_erase univ (fun x => h x c) (mem_univ a)
      simp only [h, ← mul_sum, col, mul_zero] at this ⊢; linarith
    rw [this]; simp only [h]; field_simp; ring
  have flat : Flat fun σ => f σ - f₁ σ := fun x c => by
    have : ∀ σ : Perm (Fin N), (if σ x = c then f σ - f₁ σ else 0) = (if σ x = c then f σ else 0) - if σ x = c then f₁ σ else 0 := fun σ => by
      split_ifs <;> simp
    simp only [this, avg_sub, share]; exact sub_self _
  have self : (avg fun σ => f₁ σ * f₁ σ) = ∑ x, ∑ c, h x c * m x c := by
    have e : ∀ σ : Perm (Fin N), f₁ σ * f₁ σ = ∑ x, ∑ c, h x c * if σ x = c then f₁ σ else 0 := fun σ => by
      conv_lhs => lhs; simp only [f₁]
      rw [sum_mul]; exact sum_congr rfl fun x _ => by simp
    simp only [e, avg_fintype_sum, avg_mul, share]
  refine ⟨h, fun σ => f σ - f₁ σ, fun σ => by simp [f₁], flat, fun x => by simp only [h, ← mul_sum, row, mul_zero], ?_⟩
  have cross := flat.orth h
  have e : ∀ σ, f σ ^ 2 = f₁ σ * f₁ σ + 2 * (f₁ σ * (f σ - f₁ σ)) + (f σ - f₁ σ) ^ 2 := fun σ => by ring
  have key : size f ^ 2 = (∑ x, ∑ c, h x c * m x c) + size (fun σ => f σ - f₁ σ) ^ 2 := by
    rw [size_sq, size_sq]
    simp only [e, avg_add, avg_mul, self]
    rw [show (avg fun σ => f₁ σ * (f σ - f₁ σ)) = 0 from cross]; ring
  rw [key, mul_add]
  congr 1
  simp only [mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun c _ => by simp only [h]; ring

/-! ### Phases -/

variable (ι : Perm (Fin s) →* Perm (Fin N)) (t : Perm (Fin N))

/-- Reorder the pile, orders weighted by `w`. -/
noncomputable def reorder (w : Perm (Fin s) → ℝ) (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : ℝ := avg fun p => w p * f (σ * ι p)

/-- Phases with densities `D`, the last one first, each followed by the move `t`. -/
noncomputable def runs {ρ : Type*} (D : ρ → Perm (Fin s) → ℝ) : List ρ → (Perm (Fin N) → ℝ) → Perm (Fin N) → ℝ
  | [], f => f
  | r :: l, f => runs D l (reorder ι (D r) fun σ => f (σ * t))

variable {ι t} {ρ : Type*} {D : ρ → Perm (Fin s) → ℝ}

lemma reorder_add (w : Perm (Fin s) → ℝ) (f g : Perm (Fin N) → ℝ) : reorder ι w (fun σ => f σ + g σ) = fun σ => reorder ι w f σ + reorder ι w g σ := by
  funext σ; simp only [reorder, mul_add, avg_add]

lemma runs_add (l : List ρ) (f g : Perm (Fin N) → ℝ) : runs ι t D l (fun σ => f σ + g σ) = fun σ => runs ι t D l f σ + runs ι t D l g σ := by
  induction l generalizing f g with
  | nil => rfl
  | cons r l ih => simp only [runs, reorder_add, ih]

/-- A phase is a perfect one plus an error. -/
lemma reorder_split (w : Perm (Fin s) → ℝ) (f : Perm (Fin N) → ℝ) :
    reorder ι w f = fun σ => reorder ι (fun _ => 1) f σ + reorder ι (fun p => w p - 1) f σ := by
  funext σ; simp only [reorder, ← avg_add]; exact congrArg avg (funext fun p => by ring)

lemma Flat.turn {f : Perm (Fin N) → ℝ} (hf : Flat f) (q : Perm (Fin N)) : Flat fun σ => f (σ * q) := fun x c => by
  refine Eq.trans (congrArg avg (funext fun σ => ?_)) ((avg_mul_right q fun σ => if σ (q.symm x) = c then f σ else 0).trans (hf (q.symm x) c))
  simp

lemma Flat.reorder {f : Perm (Fin N) → ℝ} (hf : Flat f) (w : Perm (Fin s) → ℝ) : Flat (reorder ι w f) := fun x c => by
  have e : ∀ σ : Perm (Fin N), (if σ x = c then HumanTime.reorder ι w f σ else 0) = avg fun p => w p * if σ x = c then f (σ * ι p) else 0 := fun σ => by
    split_ifs <;> simp [HumanTime.reorder, avg]
  simp only [e]
  rw [avg_comm]
  simp only [avg_mul, hf.turn _ x c, mul_zero]
  simp [avg]

lemma size_turn (f : Perm (Fin N) → ℝ) (q : Perm (Fin N)) : size (fun σ => f (σ * q)) = size f := by
  unfold size; rw [avg_mul_right q fun σ => f σ ^ 2]

/-- The norm of an error, from that of `push`. -/
lemma size_reorder {w : Perm (Fin s) → ℝ} {ν : ℝ} (hν : 0 ≤ ν) (h : ∀ f, ∑ σ, push w f σ ^ 2 ≤ ν ^ 2 * ∑ σ, f σ ^ 2) (f : Perm (Fin N) → ℝ) :
    size (reorder ι w f) ≤ ν * size f := by
  -- the same for the shuffle on the other side
  have other : ∀ g : Perm (Fin s) → ℝ, ∑ q, (avg fun p => w p * g (q * p)) ^ 2 ≤ ν ^ 2 * ∑ q, g q ^ 2 := fun g => by
    let g' : Perm (Fin s) → ℝ := fun q => g q⁻¹
    let G := push (fun q => w q⁻¹) g'
    have e : ∀ q, (avg fun p => w p * g (q * p)) = G q⁻¹ := fun q => by
      simp only [G, push_apply, g']
      rw [← avg_equiv (Equiv.inv _)]
      exact congrArg avg (funext fun p => by simp)
    have sums : ∑ q, g q ^ 2 = ∑ q, g' q ^ 2 := (Equiv.sum_comp (Equiv.inv _) fun q => g q ^ 2).symm
    have sums' : ∑ q, (avg fun p => w p * g (q * p)) ^ 2 = ∑ q, G q ^ 2 := by
      simp only [e]; exact Equiv.sum_comp (Equiv.inv _) fun q => G q ^ 2
    rw [sums, sums']
    have adj : ∑ q, G q ^ 2 = ∑ q, push w G q * g' q := by
      rw [push_adj]; exact sum_congr rfl fun q _ => sq _
    have cs := sum_mul_sq_le_sq_mul_sq univ (push w G) g'
    rw [← adj] at cs
    have a := sum_nonneg fun q (_ : q ∈ univ) => sq_nonneg (G q)
    have b := sum_nonneg fun q (_ : q ∈ univ) => sq_nonneg (g' q)
    rcases a.eq_or_lt with z | z
    · rw [← z]; positivity
    · have := cs.trans (mul_le_mul_of_nonneg_right (h G) b)
      nlinarith
  refine size_le (mul_nonneg hν (size_nonneg f)) ?_
  rw [mul_pow, size_sq]
  -- cosets of the pile
  have coset : ∀ F : Perm (Fin N) → ℝ, avg F = avg fun σ => avg fun q => F (σ * ι q) := fun F => by
    rw [avg_comm]; simp only [avg_mul_right]; rw [avg_same]
  rw [coset fun σ => reorder ι w f σ ^ 2, coset fun σ => f σ ^ 2, ← avg_mul]
  refine avg_le_avg fun σ => ?_
  have := other fun q => f (σ * ι q)
  simp only [reorder, mul_assoc, ← map_mul] at this ⊢
  rw [avg, avg, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)

/-! ### The law of places -/

section Law

variable {X : Type*} [Fintype X] [MulAction (Perm (Fin N)) X]

variable (ι t D) in
/-- Where places draw from: weights `u`, moved by the phases. -/
noncomputable def law : List ρ → (X → ℝ) → X → ℝ
  | [], u => u
  | r :: l, u => law l fun z => avg fun p => D r p * u ((ι p * t)⁻¹ • z)

lemma runs_law (l : List ρ) (u φ : X → ℝ) (σ : Perm (Fin N)) :
    runs ι t D l (fun σ => ∑ z, u z * φ (σ • z)) σ = ∑ z, law ι t D l u z * φ (σ • z) := by
  induction l generalizing u with
  | nil => rfl
  | cons r l ih =>
    rw [runs, law, ← ih]
    congr 1; funext τ
    simp only [reorder, ← avg_mul, mul_comm (avg _) _, ← avg_fintype_sum]
    refine congrArg avg (funext fun p => ?_)
    rw [mul_sum, ← Equiv.sum_comp (MulAction.toPerm (ι p * t)) fun z => φ (τ • z) * (D r p * u ((ι p * t)⁻¹ • z))]
    refine sum_congr rfl fun z _ => ?_
    simp only [MulAction.toPerm_apply, inv_smul_smul]
    rw [mul_smul, mul_smul, mul_smul]; ring

end Law

/-! ### Two cards at rest -/

/-- The pile is everything but two places. -/
structure Rests (ι : Perm (Fin s) →* Perm (Fin N)) (x₀ y₀ : Fin N) : Prop where
  ne : x₀ ≠ y₀
  size : N = s + 2
  inj : Function.Injective ι
  full : ∀ q : Perm (Fin N), q x₀ = x₀ → q y₀ = y₀ → ∃ p, ι p = q

variable {x₀ y₀ : Fin N}

lemma exists_move {a b a' b' : Fin N} (h : a ≠ b) (h' : a' ≠ b') : ∃ π : Perm (Fin N), π a = a' ∧ π b = b' := by
  have c : swap a a' b ≠ a' := fun e => h (by
    have := congrArg (swap a a') e; rw [swap_apply_right] at this; simpa using this.symm)
  refine ⟨swap (swap a a' b) b' * swap a a', ?_, ?_⟩
  · simp only [Perm.mul_apply, swap_apply_left]; exact swap_apply_of_ne_of_ne c.symm h'
  · simp only [Perm.mul_apply, swap_apply_left]

lemma size_rest (g : Perm (Fin N) → ℝ) : size (reorder ι (fun _ => 1) g) ≤ size g := by
  refine size_le (size_nonneg g) ?_
  rw [size_sq]
  have coset : (avg fun σ => g σ ^ 2) = avg fun σ => avg fun q => g (σ * ι q) ^ 2 := by
    rw [avg_comm]; simp only [avg_mul_right (ι _) fun σ => g σ ^ 2]; rw [avg_same]
  rw [coset]
  refine avg_le_avg fun σ => ?_
  have := avg_mul_le (fun _ : Perm (Fin s) => (1 : ℝ)) fun p => g (σ * ι p)
  have one : size (fun _ : Perm (Fin s) => (1 : ℝ)) = 1 := by simp [size, avg_same]
  rw [one, one_mul] at this
  rw [← size_sq fun q => g (σ * ι q), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- **Behind a perfect phase, a flat statistic depends on the two cards at rest, without margins.** -/
lemma rest_pair (hR : Rests ι x₀ y₀) {g : Perm (Fin N) → ℝ} (hg : Flat g) : ∃ φ : Fin N × Fin N → ℝ,
    (∀ σ, reorder ι (fun _ => 1) g σ = φ (σ x₀, σ y₀)) ∧ (∀ a, ∑ b, φ (a, b) = 0) ∧ (∀ b, ∑ a, φ (a, b) = 0) ∧
      (∀ a, φ (a, a) = 0) ∧ ∑ z, φ z ^ 2 ≤ N * (N - 1) * size g ^ 2 := by
  have n2 : (2 : ℝ) ≤ N := by rw [hR.size]; push_cast; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have pos : (0 : ℝ) < N * (N - 1) := by apply mul_pos <;> linarith
  set G := reorder ι (fun _ => 1) g with hG
  have still : ∀ σ q, G (σ * ι q) = G σ := fun σ q => by
    simp only [hG, reorder, one_mul, mul_assoc, ← map_mul]
    exact avg_mul_left q fun p => g (σ * ι p)
  have sees : ∀ σ τ : Perm (Fin N), σ x₀ = τ x₀ → σ y₀ = τ y₀ → G σ = G τ := fun σ τ h h' => by
    obtain ⟨q, hq⟩ := hR.full (τ⁻¹ * σ) (by rw [Perm.mul_apply, h]; exact τ.symm_apply_apply x₀)
      (by rw [Perm.mul_apply, h']; exact τ.symm_apply_apply y₀)
    rw [← still τ q, hq, mul_inv_cancel_left]
  choose! π h1 h2 using fun (a b : Fin N) (h : a ≠ b) => exists_move hR.ne h
  let φ : Fin N × Fin N → ℝ := fun z => if z.1 = z.2 then 0 else G (π z.1 z.2)
  have eq : ∀ σ, G σ = φ (σ x₀, σ y₀) := fun σ => by
    have ne : σ x₀ ≠ σ y₀ := fun e => hR.ne (σ.injective e)
    simp only [φ, ne, ite_false]
    exact sees _ _ (h1 _ _ ne).symm (h2 _ _ ne).symm
  have flat : Flat G := hg.reorder _
  have off : ∀ a b, (if a = b then 0 else φ (a, b)) = φ (a, b) := fun a b => by simp only [φ]; split_ifs <;> rfl
  refine ⟨φ, eq, fun a => ?_, fun b => ?_, fun a => by simp [φ], ?_⟩
  · have := flat x₀ a
    simp only [eq] at this
    rw [avg_pair hR.ne fun u v => if u = a then φ (u, v) else 0, div_eq_zero_iff, or_iff_left pos.ne',
      sum_eq_single a (fun u _ hu => sum_eq_zero fun v _ => by simp [hu]) (by simp)] at this
    simpa only [ite_true, off] using this
  · have := flat y₀ b
    simp only [eq] at this
    rw [avg_pair hR.ne fun u v => if v = b then φ (u, v) else 0, div_eq_zero_iff, or_iff_left pos.ne', sum_comm,
      sum_eq_single b (fun v _ hv => sum_eq_zero fun u _ => by simp [hv]) (by simp)] at this
    simpa only [ite_true, off] using this
  · have := avg_pair hR.ne fun u v => φ (u, v) ^ 2
    have sq : ∀ a b, (if a = b then 0 else φ (a, b) ^ 2) = φ (a, b) ^ 2 := fun a b => by
      rw [← off a b]; split_ifs <;> simp
    simp only [sq, ← eq] at this
    rw [Fintype.sum_prod_type, ← div_le_iff₀' pos, ← this, ← size_sq]
    exact pow_le_pow_left₀ (size_nonneg _) (size_rest g) 2

/-! ### The bound -/

/-- What flat statistics can leave: `H` bounds the law of the two places at rest, `χ` the root mean square of an error, `ν` its norm. -/
def flatBound {K : Type*} [Semiring K] (C : K) (H : List ρ → K) (χ ν : ρ → K) : List ρ → K
  | [] => 0
  | [r] => C * (H [] + χ r)
  | r :: r' :: l => C * H (r' :: l) + ν r * flatBound C H χ ν (r' :: l)

variable {C : ℝ} {H : List ρ → ℝ} {χ ν : ρ → ℝ}

variable (ι t D x₀ y₀) in
/-- `h` bounds the law of the places that the two at rest draw from, up to functions of one place. -/
def HeadOk (l : List ρ) (h : ℝ) : Prop := 0 ≤ h ∧ ∃ α β : Fin N → ℝ,
  ∑ z : Fin N × Fin N, (if z.1 = z.2 then 0 else law ι t D l (Pi.single (x₀, y₀) 1) z - (α z.1 + β z.2)) ^ 2 ≤ h ^ 2

lemma head_near (hR : Rests ι x₀ y₀) (hC : 0 ≤ C) (hC2 : (N : ℝ) * (N - 1) ≤ C ^ 2) {l : List ρ} {h : ℝ} (ok : HeadOk ι t D x₀ y₀ l h)
    {g : Perm (Fin N) → ℝ} (hg : Flat g) (σ : Perm (Fin N)) : |runs ι t D l (reorder ι (fun _ => 1) g) σ| ≤ C * h * size g := by
  obtain ⟨φ, eq, row, col, diag, sq⟩ := rest_pair hR hg
  obtain ⟨h0, α, β, hl⟩ := ok
  have e : reorder ι (fun _ => 1) g = fun σ => ∑ z : Fin N × Fin N, (Pi.single (x₀, y₀) 1 : Fin N × Fin N → ℝ) z * φ (σ • z) := by
    funext σ
    rw [eq, sum_eq_single (x₀, y₀) (fun z _ hz => by simp [hz]) (by simp)]
    simp
  rw [e, runs_law]
  have free : ∑ z : Fin N × Fin N, (α z.1 + β z.2) * φ (σ • z) = 0 := by
    simp only [add_mul, sum_add_distrib]
    have a : ∀ a, ∑ b, φ (σ • (a, b)) = 0 := fun a => (Equiv.sum_comp σ fun b => φ (σ a, b)).trans (row _)
    have b : ∀ b, ∑ a, φ (σ • (a, b)) = 0 := fun b => (Equiv.sum_comp σ fun a => φ (a, σ b)).trans (col _)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    simp only [← mul_sum, a, b, mul_zero, sum_const_zero, add_zero]
  rw [← sub_zero (∑ z, _), ← free, ← sum_sub_distrib]
  have off : ∀ z : Fin N × Fin N, law ι t D l (Pi.single (x₀, y₀) 1) z * φ (σ • z) - (α z.1 + β z.2) * φ (σ • z) =
      (if z.1 = z.2 then 0 else law ι t D l (Pi.single (x₀, y₀) 1) z - (α z.1 + β z.2)) * φ (σ • z) := fun z => by
    split_ifs with e
    · rw [show σ • z = (σ z.1, σ z.1) from Prod.ext rfl (congrArg σ e.symm), diag]; ring
    · ring
  simp only [off]
  refine (sum_mul_le _ _).trans ?_
  have s1 := Real.sqrt_le_iff.mpr ⟨h0, hl⟩
  have s2 : √(∑ z : Fin N × Fin N, φ (σ • z) ^ 2) ≤ C * size g := by
    rw [show ∑ z : Fin N × Fin N, φ (σ • z) ^ 2 = ∑ z, φ z ^ 2 from Equiv.sum_comp (MulAction.toPerm σ) fun z => φ z ^ 2]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hC (size_nonneg g), sq.trans ?_⟩
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
  calc _ ≤ h * (C * size g) := mul_le_mul s1 s2 (Real.sqrt_nonneg _) h0
    _ = _ := by ring

/-- The error of the phase next to the start. -/
lemma first_near (hR : Rests ι x₀ y₀) (hC : 0 ≤ C) (hC2 : (N : ℝ) * (N - 1) ≤ C ^ 2) (w : Perm (Fin s) → ℝ) (g : Perm (Fin N) → ℝ)
    (σ : Perm (Fin N)) : |reorder ι w g σ| ≤ C * size w * size g := by
  refine (avg_mul_le _ _).trans ?_
  rw [mul_right_comm, mul_comm]
  refine mul_le_mul_of_nonneg_right (size_le (mul_nonneg hC (size_nonneg g)) ?_) (size_nonneg w)
  rw [mul_pow, size_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC2 (mean_sq_nonneg g))
  have few : ∑ p, g (σ * ι p) ^ 2 ≤ ∑ τ, g τ ^ 2 := by
    rw [← sum_image (s := univ) (g := fun p => σ * ι p) (f := fun τ => g τ ^ 2) fun p _ q _ e => hR.inj (mul_left_cancel e)]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have fact : (N.factorial : ℝ) = N * (N - 1) * s.factorial := by
    rw [hR.size, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have pos : (0 : ℝ) < N.factorial := by positivity
  have pos' : (0 : ℝ) < s.factorial := by positivity
  simp only [avg, Fintype.card_perm, Fintype.card_fin]
  rw [fact] at pos ⊢
  have pos'' : (0 : ℝ) < N * (N - 1) := pos_of_mul_pos_left pos pos'.le
  rw [← mul_div_assoc, mul_div_mul_left _ _ pos''.ne']
  exact div_le_div_of_nonneg_right few pos'.le

/-- **What the phases leave of a flat statistic.** -/
theorem flat_near (hR : Rests ι x₀ y₀) (hC : 0 ≤ C) (hC2 : (N : ℝ) * (N - 1) ≤ C ^ 2) (hν0 : ∀ r, 0 ≤ ν r) : ∀ l : List ρ, l ≠ [] →
    (∀ r ∈ l, size (fun p => D r p - 1) ≤ χ r) →
    (∀ r ∈ l, ∀ f, ∑ σ, push (fun p => D r p - 1) f σ ^ 2 ≤ ν r ^ 2 * ∑ σ, f σ ^ 2) →
    (∀ l', l' <:+ l → l' ≠ l → HeadOk ι t D x₀ y₀ l' (H l')) →
    0 ≤ flatBound C H χ ν l ∧ ∀ g, Flat g → ∀ σ, |runs ι t D l g σ| ≤ flatBound C H χ ν l * size g
  | [], h, _, _, _ => absurd rfl h
  | [r], _, hχ, _, hH => by
    have h0 := hH [] List.nil_suffix (by simp)
    have x0 := (size_nonneg _).trans (hχ r (.head _))
    refine ⟨mul_nonneg hC (add_nonneg h0.1 x0), fun g hg σ => ?_⟩
    rw [runs, reorder_split, runs, flatBound]
    have a := head_near hR hC hC2 h0 (hg.turn t) σ
    have b := (first_near hR hC hC2 (fun p => D r p - 1) (fun σ => g (σ * t)) σ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hχ r (.head _)) hC) (size_nonneg _))
    rw [size_turn] at a b
    rw [runs] at a
    exact (abs_add_le _ _).trans (by linarith)
  | r :: r' :: l, _, hχ, hν, hH => by
    have h1 := hH (r' :: l) (List.suffix_cons _ _) (by simp)
    obtain ⟨pos, ih⟩ := flat_near hR hC hC2 hν0 (r' :: l) (by simp) (fun r hr => hχ r (.tail _ hr)) (fun r hr => hν r (.tail _ hr))
      (fun l' hl' _ => hH l' (hl'.trans (List.suffix_cons _ _)) fun e => by
        have := hl'.length_le; rw [e] at this; simp at this)
    refine ⟨add_nonneg (mul_nonneg hC h1.1) (mul_nonneg (hν0 r) pos), fun g hg σ => ?_⟩
    rw [runs, reorder_split, runs_add, flatBound]
    have a := head_near hR hC hC2 h1 (hg.turn t) σ
    have b := ih _ ((hg.turn t).reorder (ι := ι) fun p => D r p - 1) σ
    have c := mul_le_mul_of_nonneg_left (size_reorder (ι := ι) (hν0 r) (hν r (.head _)) fun σ => g (σ * t)) pos
    rw [size_turn] at a c
    exact (abs_add_le _ _).trans (by linarith)

/-- **The distance by degree.**  `S` bounds the law of the place that a place draws from, `flatBound` the rest. -/
theorem runs_near (hR : Rests ι x₀ y₀) (hC : 0 ≤ C) (hC2 : (N : ℝ) * (N - 1) ≤ C ^ 2) (hν0 : ∀ r, 0 ≤ ν r) {l : List ρ} (hl : l ≠ [])
    (hχ : ∀ r ∈ l, size (fun p => D r p - 1) ≤ χ r)
    (hν : ∀ r ∈ l, ∀ f, ∑ σ, push (fun p => D r p - 1) f σ ^ 2 ≤ ν r ^ 2 * ∑ σ, f σ ^ 2)
    (hH : ∀ l', l' <:+ l → l' ≠ l → HeadOk ι t D x₀ y₀ l' (H l')) {S : ℝ}
    (one : (N - 1) * ∑ x : Fin N, ∑ z, (law ι t D l (Pi.single x 1) z - 1 / N) ^ 2 ≤ S)
    {f : Perm (Fin N) → ℝ} (h0 : avg f = 0) (σ : Perm (Fin N)) :
    |runs ι t D l f σ| ≤ √(S + flatBound C H χ ν l ^ 2) * size f := by
  have hN : (2 : ℝ) ≤ N := by rw [hR.size]; push_cast; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  obtain ⟨h, g, split, flat, row, parts⟩ := split_one (by rw [hR.size]; omega) h0
  obtain ⟨pos, near⟩ := flat_near hR hC hC2 hν0 l hl hχ hν hH
  have b := near g flat σ
  set B := flatBound C H χ ν l
  -- the first part
  have e : (fun σ : Perm (Fin N) => ∑ x, h x (σ x)) = fun σ => ∑ z : Fin N × Fin N, h z.1 (σ z.1) * if z.1 = z.2 then 1 else 0 := by
    funext σ; rw [Fintype.sum_prod_type]; simp
  have sums : ∀ (u : Finset (Fin N)) (l : List ρ) (F : Fin N → Perm (Fin N) → ℝ),
      runs ι t D l (fun σ => ∑ x ∈ u, F x σ) = fun σ => ∑ x ∈ u, runs ι t D l (F x) σ := fun u l F => by
    induction u using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      induction l with
      | nil => rfl
      | cons r l ih =>
        have : reorder ι (D r) (fun _ => 0) = fun _ => 0 := by funext σ; simp [reorder, avg]
        rw [runs, this, ih]
    | insert x u hx ih => simp only [sum_insert hx, runs_add, ih]
  have one' : runs ι t D l (fun σ => ∑ x, h x (σ x)) σ = ∑ z : Fin N × Fin N, (law ι t D l (Pi.single z.1 1) z.2 - 1 / N) * h z.1 (σ z.2) := by
    rw [sums, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    have e : (fun σ : Perm (Fin N) => h x (σ x)) = fun σ => ∑ z, (Pi.single x 1 : Fin N → ℝ) z * h x (σ • z) := by
      funext σ; rw [sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]; simp
    rw [e, runs_law]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, Perm.smul_def]
    rw [Equiv.sum_comp σ (h x), row, mul_zero, sub_zero]
  have a := sum_mul_le (fun z : Fin N × Fin N => law ι t D l (Pi.single z.1 1) z.2 - 1 / N) fun z => h z.1 (σ z.2)
  rw [← one'] at a
  have hh : ∑ z : Fin N × Fin N, h z.1 (σ z.2) ^ 2 = (N - 1) * (size f ^ 2 - size g ^ 2) := by
    rw [Fintype.sum_prod_type, mul_sub, ← parts, add_sub_cancel_right]
    exact sum_congr rfl fun x _ => Equiv.sum_comp σ fun c => h x c ^ 2
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), hh, Fintype.sum_prod_type] at a
  have fg : 0 ≤ size f ^ 2 - size g ^ 2 := by
    have : 0 ≤ (N - 1 : ℝ) * (size f ^ 2 - size g ^ 2) := hh ▸ sum_nonneg fun _ _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_right this (by linarith)
  have a' : |runs ι t D l (fun σ => ∑ x, h x (σ x)) σ| ≤ √S * √(size f ^ 2 - size g ^ 2) := by
    refine a.trans ?_
    rw [← Real.sqrt_mul' _ fg]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_assoc, mul_comm _ (N - 1 : ℝ)]
    exact mul_le_mul_of_nonneg_right one fg
  have S0 : 0 ≤ S := le_trans (mul_nonneg (by linarith) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)) one
  rw [show f = fun σ => ∑ x, h x (σ x) + g σ from funext split] at *
  rw [runs_add]
  refine (abs_add_le _ _).trans ((add_le_add a' b).trans ?_)
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _)) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  set u := size fun σ => ∑ x, h x (σ x) + g σ
  have s1 := Real.sq_sqrt S0
  have s2 := Real.sq_sqrt fg
  nlinarith [sq_nonneg (√S * size g - B * √(u ^ 2 - size g ^ 2))]

end Shufflemath.HumanTime
