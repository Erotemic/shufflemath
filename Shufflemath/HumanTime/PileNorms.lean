module

public import Shufflemath.HumanTime.ByDegree

@[expose] public section

/-!
# Reordering two piles, in mean square

`reorder ι w` reorders one pile, the orders weighted by `w`; with all weights 1 the pile is mixed perfectly.  Perfect mixing is an orthogonal projection,
and it absorbs any other reordering of the pile (`even_reorder`, `reorder_even`).

* `two_norm`: if what each of two piles keeps of a statistic is at most `ν` times its size, so it is for both together, and only the part counts that
  perfect mixing would lose.
* `fold_sq`: if a statistic does not see the reorderings in `W₀` and `W₁`, only the weights averaged over these count.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N s s₀ s₁ : ℕ}

section One

variable (ι : Perm (Fin s) →* Perm (Fin N))

/-- Mix the pile. -/
noncomputable abbrev mixPile (f : Perm (Fin N) → ℝ) : Perm (Fin N) → ℝ := reorder ι (fun _ => 1) f

variable {ι}

lemma reorder_sub (w : Perm (Fin s) → ℝ) (f g : Perm (Fin N) → ℝ) : reorder ι w (fun σ => f σ - g σ) = fun σ => reorder ι w f σ - reorder ι w g σ := by
  funext σ; simp only [reorder, mul_sub, avg_sub]

/-- Mixing after a reordering. -/
lemma even_reorder (w : Perm (Fin s) → ℝ) (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : mixPile ι (reorder ι w f) σ = avg w * mixPile ι f σ := by
  simp only [reorder, one_mul]
  rw [avg_comm]
  have : ∀ q, (avg fun p => w q * f (σ * ι p * ι q)) = avg (fun p => f (σ * ι p)) * w q := fun q => by
    rw [avg_mul, mul_comm]; congr 1
    simp only [mul_assoc, ← map_mul]; exact avg_mul_right q fun p => f (σ * ι p)
  simp only [this]
  rw [avg_mul, mul_comm]

lemma even_turn (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) (q : Perm (Fin s)) : mixPile ι f (σ * ι q) = mixPile ι f σ := by
  simp only [reorder, one_mul, mul_assoc, ← map_mul]; exact avg_mul_left q fun p => f (σ * ι p)

/-- A reordering after mixing. -/
lemma reorder_even (w : Perm (Fin s) → ℝ) (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : reorder ι w (mixPile ι f) σ = avg w * mixPile ι f σ := by
  rw [reorder]; simp only [even_turn, mul_comm (w _)]; rw [avg_mul, mul_comm]

/-- Mixing is symmetric. -/
lemma even_symm (f g : Perm (Fin N) → ℝ) : (avg fun σ => mixPile ι f σ * g σ) = avg fun σ => mixPile ι f σ * mixPile ι g σ := by
  have e : ∀ q : Perm (Fin s), (avg fun σ => mixPile ι f σ * g σ) = avg fun σ => mixPile ι f σ * g (σ * ι q) := fun q => by
    rw [← avg_mul_right (ι q)]; simp only [even_turn]
  have : (avg fun σ => mixPile ι f σ * mixPile ι g σ) = avg fun q => avg fun σ => mixPile ι f σ * g (σ * ι q) := by
    rw [avg_comm]; refine congrArg avg (funext fun σ => ?_)
    rw [avg_mul]; simp only [reorder, one_mul]
  rw [this]; simp only [← e, avg_same]

/-- A mixed part and a part that mixing kills are orthogonal. -/
lemma size_split {f g h : Perm (Fin N) → ℝ} (e : ∀ σ, h σ = mixPile ι f σ + g σ) (g0 : ∀ σ, mixPile ι g σ = 0) :
    size h ^ 2 = size (mixPile ι f) ^ 2 + size g ^ 2 := by
  have o := even_symm (ι := ι) f g
  simp only [g0, mul_zero, avg_same] at o
  simp only [size_sq]
  have : ∀ σ, h σ ^ 2 = mixPile ι f σ ^ 2 + g σ ^ 2 + 2 * (mixPile ι f σ * g σ) := fun σ => by rw [e]; ring
  simp only [this, avg_add, avg_mul, o, mul_zero, add_zero]

lemma size_even (f : Perm (Fin N) → ℝ) : size f ^ 2 = size (mixPile ι f) ^ 2 + size (fun σ => f σ - mixPile ι f σ) ^ 2 :=
  size_split (ι := ι) (fun σ => by ring) fun σ => by
    refine (congrFun (reorder_sub (ι := ι) (fun _ => 1) f (mixPile ι f)) σ).trans ?_
    exact sub_eq_zero.mpr ((even_reorder (ι := ι) (fun _ => 1) f σ).trans (by rw [avg_same, one_mul])).symm

/-- What a pile keeps is at most `ν` of what mixing would lose. -/
def Keeps (ι : Perm (Fin s) →* Perm (Fin N)) (w : Perm (Fin s) → ℝ) (ν : ℝ) : Prop :=
  avg w = 1 ∧ ∀ f : Perm (Fin N) → ℝ, size (reorder ι (fun p => w p - 1) f) ^ 2 ≤ ν * size f ^ 2

variable {w : Perm (Fin s) → ℝ} {ν : ℝ}

lemma Keeps.zero (h : Keeps ι w ν) : (avg fun p => w p - 1) = 0 := by rw [avg_sub, h.1, avg_same, sub_self]

lemma Keeps.part (h : Keeps ι w ν) (f : Perm (Fin N) → ℝ) :
    size (reorder ι (fun p => w p - 1) f) ^ 2 ≤ ν * size (fun σ => f σ - mixPile ι f σ) ^ 2 := by
  have := h.2 fun σ => f σ - mixPile ι f σ
  rw [reorder_sub] at this
  simpa only [reorder_even, h.zero, zero_mul, sub_zero] using this

lemma Keeps.contracts (h : Keeps ι w ν) (ν1 : ν ≤ 1) (f : Perm (Fin N) → ℝ) : size (reorder ι w f) ^ 2 ≤ size f ^ 2 := by
  rw [size_split (ι := ι) (f := f) (g := reorder ι (fun p => w p - 1) f) (fun σ => congrFun (reorder_split w f) σ) fun σ => by
    rw [even_reorder, h.zero, zero_mul], size_even (ι := ι) f]
  have := h.part f
  have := mul_le_mul_of_nonneg_right ν1 (sq_nonneg (size fun σ => f σ - mixPile ι f σ))
  linarith

/-- Cauchy and Schwarz for a reordering. -/
lemma reorder_sq (w : Perm (Fin s) → ℝ) (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) :
    reorder ι w f σ ^ 2 ≤ (avg fun p => w p ^ 2) * mixPile ι (fun σ => f σ ^ 2) σ := by
  simp only [reorder, one_mul]; exact avg_cs w fun p => f (σ * ι p)

/-- The weights, averaged over reorderings in `W` that come first. -/
noncomputable def folded (W : Subgroup (Perm (Fin s))) (w : Perm (Fin s) → ℝ) (q : Perm (Fin s)) : ℝ :=
  letI := Fintype.ofFinite W
  avg fun x : W => w (q * (x : Perm (Fin s)))

lemma reorder_fold {W : Subgroup (Perm (Fin s))} {f : Perm (Fin N) → ℝ} (hf : ∀ σ, ∀ x ∈ W, f (σ * ι x) = f σ) (w : Perm (Fin s) → ℝ) :
    reorder ι w f = reorder ι (folded W w) f := by
  let := Fintype.ofFinite W
  funext σ
  have each : ∀ x : W, reorder ι w f σ = avg fun p => w (p * (x : Perm (Fin s))) * f (σ * ι p) := fun x => by
    rw [reorder, ← avg_mul_right (x : Perm (Fin s))]
    refine congrArg avg (funext fun p => ?_)
    rw [map_mul, ← mul_assoc, hf _ x x.2]
  rw [← avg_same (α := W) (reorder ι w f σ)]
  conv_lhs => rw [show (fun _ : W => reorder ι w f σ) = fun x : W => avg fun p => w (p * (x : Perm (Fin s))) * f (σ * ι p) from funext each]
  rw [avg_comm]
  refine congrArg avg (funext fun p => ?_)
  simp only [mul_comm _ (f _), avg_mul]; rfl

end One

section Two

variable {ι₀ : Perm (Fin s₀) →* Perm (Fin N)} {ι₁ : Perm (Fin s₁) →* Perm (Fin N)}

lemma reorder_comm (comm : ∀ p q, ι₀ p * ι₁ q = ι₁ q * ι₀ p) (w₀ : Perm (Fin s₀) → ℝ) (w₁ : Perm (Fin s₁) → ℝ) (f : Perm (Fin N) → ℝ) :
    reorder ι₀ w₀ (reorder ι₁ w₁ f) = reorder ι₁ w₁ (reorder ι₀ w₀ f) := by
  funext σ
  simp only [reorder, ← avg_mul]
  rw [avg_comm]
  refine congrArg avg (funext fun q => congrArg avg (funext fun p => ?_))
  rw [mul_assoc σ, comm, ← mul_assoc σ]; ring

/-- **Two piles keep no more than one**, and only of what mixing both would lose. -/
theorem two_norm (comm : ∀ p q, ι₀ p * ι₁ q = ι₁ q * ι₀ p) {w₀ : Perm (Fin s₀) → ℝ} {w₁ : Perm (Fin s₁) → ℝ} {ν : ℝ} (ν1 : ν ≤ 1)
    (h₀ : Keeps ι₀ w₀ ν) (h₁ : Keeps ι₁ w₁ ν) (f : Perm (Fin N) → ℝ) :
    size (fun σ => reorder ι₀ w₀ (reorder ι₁ w₁ f) σ - mixPile ι₀ (mixPile ι₁ f) σ) ^ 2 ≤
      ν * size (fun σ => f σ - mixPile ι₀ (mixPile ι₁ f) σ) ^ 2 := by
  set m := mixPile ι₀ (mixPile ι₁ f) with hm
  set g : Perm (Fin N) → ℝ := fun σ => f σ - m σ with hg
  have turn : m = mixPile ι₁ (mixPile ι₀ f) := reorder_comm comm _ _ f
  have m₁ : reorder ι₁ w₁ m = m := by
    rw [turn]; funext σ
    rw [reorder_even, h₁.1, one_mul]
  have g0 : mixPile ι₀ (mixPile ι₁ g) = fun _ => 0 := by
    have e₁ : mixPile ι₁ m = m := by rw [turn]; funext σ; refine (reorder_even _ _ σ).trans ?_; rw [avg_same, one_mul]
    have e₀ : mixPile ι₀ m = m := by rw [hm]; funext σ; refine (reorder_even _ _ σ).trans ?_; rw [avg_same, one_mul]
    rw [hg, mixPile, mixPile, reorder_sub, reorder_sub]
    funext σ
    change m σ - mixPile ι₀ (mixPile ι₁ m) σ = 0
    rw [e₁, e₀, sub_self]
  have err : ∀ σ, reorder ι₀ w₀ (reorder ι₁ w₁ f) σ - m σ = mixPile ι₀ (reorder ι₁ (fun p => w₁ p - 1) g) σ +
      reorder ι₀ (fun p => w₀ p - 1) (reorder ι₁ w₁ g) σ := fun σ => by
    have a := congrFun (reorder_split (ι := ι₀) w₀ (reorder ι₁ w₁ g)) σ
    have b : reorder ι₀ w₀ (reorder ι₁ w₁ g) σ = reorder ι₀ w₀ (reorder ι₁ w₁ f) σ - m σ := by
      rw [hg, reorder_sub, m₁, reorder_sub]
      change _ - reorder ι₀ w₀ m σ = _
      rw [hm, reorder_even, h₀.1, one_mul]
    have c : mixPile ι₀ (reorder ι₁ w₁ g) σ = mixPile ι₀ (reorder ι₁ (fun p => w₁ p - 1) g) σ := by
      rw [reorder_split w₁ g, mixPile, reorder_add]
      change mixPile ι₀ (mixPile ι₁ g) σ + _ = _
      rw [g0, zero_add]
    rw [← b, a]
    exact congrArg (· + _) c
  rw [size_split (ι := ι₀) err fun σ => by rw [even_reorder, h₀.zero, zero_mul], mixPile, reorder_comm comm, reorder_comm comm]
  have x := h₁.2 (mixPile ι₀ g)
  have y := (h₁.contracts ν1 _).trans (h₀.part g)
  have z := size_even (ι := ι₀) g
  calc _ ≤ ν * size (mixPile ι₀ g) ^ 2 + ν * size (fun σ => g σ - mixPile ι₀ g σ) ^ 2 := add_le_add x y
    _ = ν * size g ^ 2 := by rw [z]; ring

/-- **Only folded weights count** for a statistic that does not see `W₀` and `W₁`. -/
theorem fold_sq (comm : ∀ p q, ι₀ p * ι₁ q = ι₁ q * ι₀ p) {W₀ : Subgroup (Perm (Fin s₀))} {W₁ : Subgroup (Perm (Fin s₁))} {f : Perm (Fin N) → ℝ}
    (f₀ : ∀ σ, ∀ x ∈ W₀, f (σ * ι₀ x) = f σ) (f₁ : ∀ σ, ∀ x ∈ W₁, f (σ * ι₁ x) = f σ) (w₀ : Perm (Fin s₀) → ℝ) (w₁ : Perm (Fin s₁) → ℝ)
    (σ : Perm (Fin N)) : reorder ι₀ w₀ (reorder ι₁ w₁ f) σ ^ 2 ≤
      (avg fun p => folded W₀ w₀ p ^ 2) * (avg fun p => folded W₁ w₁ p ^ 2) * mixPile ι₀ (mixPile ι₁ fun σ => f σ ^ 2) σ := by
  rw [reorder_fold f₁ w₁, reorder_fold (W := W₀) (fun σ x hx => by
    simp only [reorder, mul_assoc, comm]; simp only [← mul_assoc, f₀ _ x hx]) w₀]
  refine (reorder_sq _ _ σ).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (avg_sq_nonneg _)
  simp only [mixPile, reorder, one_mul, ← avg_mul]
  refine avg_le_avg fun p => ?_
  have := reorder_sq (ι := ι₁) (folded W₁ w₁) f (σ * ι₀ p)
  simpa only [reorder, one_mul, avg_mul] using this

end Two

end Shufflemath.HumanTime
