module

public import Shufflemath.HumanTime.MomentTensor

@[expose] public section

/-!
# Comparing a middle batch with a uniform one through a final kernel

Average the comparison over relabelings within the packets. Right
translation preserves the uniform reference in the middle. This
avoids choosing representatives of the possible packet sets.
-/

namespace Shufflemath.HumanTime

open Equiv

variable {H Y D : Type*} [Group H] [Fintype H] [Fintype Y] [Fintype D] [Nonempty Y]

/-- Average the middle weight over the internal orders of the packets. -/
noncomputable def marginal (route : Y → H) (f : H → ℝ) (a : H) : ℝ :=
  avg fun y => f (a * route y)

/-- The signed output weight, retaining the middle reference order
as an auxiliary observation. -/
noncomputable def residual (route : Y → H) (k : Y → D → ℝ) (f : H → ℝ)
    (p : H × D) : ℝ := transport k (fun y => f (p.1 * route y)) p.2

variable {k : Y → D → ℝ} {W Z : ℝ}

lemma avg_translated_sq (route : Y → H) (f : H → ℝ) :
    (avg fun a => size (fun y => f (a * route y)) ^ 2) = size f ^ 2 := by
  simp only [size_sq]
  rw [avg_comm]
  have e (y) : (avg fun a => f (a * route y) ^ 2) = avg fun a => f a ^ 2 :=
    avg_equiv (Equiv.mulRight (route y)) (fun a => f a ^ 2)
  simp only [e,avg_same]

theorem MomentBound.residual_sq (h : MomentBound k W Z) (route : Y → H) (f : H → ℝ) :
    size (residual route k f)^2 ≤ Z * size f ^ 2 + (W-Z) * size (marginal route f) ^ 2 := by
  have bound := avg_le_avg fun a => h (fun y => f (a * route y))
  rw [avg_add,avg_mul,avg_translated_sq,avg_mul] at bound
  rw [size_sq,avg_prod_type,size_sq (marginal route f)]
  simp only [size_sq] at bound ⊢
  exact bound

omit [Nonempty Y] in
private lemma transport_test (w : Y → ℝ) (g : D → ℝ) :
    (avg fun z => transport k w z * g z) =
      avg fun y => w y * avg fun z => k y z * g z := by
  simp only [transport,mul_comm (avg _),← avg_mul]
  rw [avg_comm]
  exact congrArg avg (funext fun _ => congrArg avg (funext fun _ => by ring))

theorem residual_test (route : Y → H) (f U : H → ℝ) (g : H × D → ℝ)
    (link : ∀ a y, (avg fun z => k y z * g (a,z)) = U (a * route y)) :
    (avg fun p => residual route k f p * g p) = avg fun a => f a * U a := by
  rw [avg_prod_type]
  have e (a) : (avg fun z => residual route k f (a,z) * g (a,z)) =
      avg fun y => f (a * route y) * U (a * route y) := by
    simp only [residual]
    rw [transport_test (k := k) _ (fun z => g (a,z))]
    simp only [link]
  simp only [e]
  rw [avg_comm]
  have turn (y) : (avg fun a => f (a * route y) * U (a * route y)) =
      avg fun a => f a * U a := avg_equiv (Equiv.mulRight (route y)) (fun a => f a * U a)
  simp only [turn,avg_same]

variable [Nonempty D]

/-- A squared moment budget bounds the error on every test with
range of width one. The required link is just the effect of first
permuting packets and then performing the last batch. -/
theorem substitute_of_sq (route : Y → H)
    (f U : H → ℝ) (hf : avg f = 0) (g : H × D → ℝ) (hg : Within 1 g)
    (one : ∀ y, avg (k y) = 1)
    (link : ∀ a y, (avg fun z => k y z * g (a,z)) = U (a * route y))
    {M : ℝ} (hm : 0 ≤ M)
    (budget : size (residual route k f)^2 ≤ (2*M)^2) :
    |avg fun a => f a * U a| ≤ M := by
  obtain ⟨l,hl⟩ := hg
  let c := l + 1/2
  let G := fun p => g p - c
  have small : size G ≤ 1/2 := by
    refine size_le (by norm_num) ?_
    rw [← avg_same (α := H × D) ((1/2 : ℝ)^2)]
    refine avg_le_avg fun p => ?_
    rw [sq_le_sq,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    unfold G c
    exact abs_le.mpr ⟨by linarith [(hl p).1],by linarith [(hl p).2]⟩
  have e := residual_test (k := k) route f (fun a => U a - c) G fun a y => by
    simp only [G,mul_sub,avg_sub,link,mul_comm _ c,avg_mul,one,mul_one]
  have zero : (avg fun a => f a * c) = 0 := by simp only [mul_comm _ c,avg_mul,hf,mul_zero]
  simp only [mul_sub,avg_sub,zero,sub_zero] at e
  have big : size (residual route k f) ≤ 2*M := by
    refine size_le (by positivity) ?_
    rw [← size_sq]
    exact budget
  rw [← e]
  exact (avg_mul_le _ _).trans ((mul_le_mul big small (size_nonneg _) (by positivity)).trans_eq
    (by ring))

theorem MomentBound.substitute (h : MomentBound k W Z) (route : Y → H)
    (f U : H → ℝ) (hf : avg f = 0) (g : H × D → ℝ) (hg : Within 1 g)
    (one : ∀ y, avg (k y) = 1)
    (link : ∀ a y, (avg fun z => k y z * g (a,z)) = U (a * route y))
    {M : ℝ} (hm : 0 ≤ M)
    (budget : Z * size f ^ 2 + (W-Z) * size (marginal route f) ^ 2 ≤ (2*M)^2) :
    |avg fun a => f a * U a| ≤ M := by
  exact substitute_of_sq route f U hf g hg one link hm ((h.residual_sq route f).trans budget)

variable {X E : Type*} [Fintype X] [Fintype E] [Nonempty X]

omit [Nonempty D] [Nonempty Y] in
lemma avg_partial_sq (route : X × Y → H) (a : X → H) (b : Y → H)
    (split : ∀ x y, route (x,y) = a x * b y) (f : H → ℝ) :
    (avg fun p => size (fun x => avg fun y => f (p * route (x,y))) ^ 2) =
      size (marginal b f) ^ 2 := by
  simp only [split,← mul_assoc]
  exact avg_translated_sq a (marginal b f)

omit [Nonempty D] in
/-- Independent final kernels with commuting actions on the input.
Each one-sided term averages over the opposite action. -/
theorem MomentBound.residual_marginals {l : X → E → ℝ} {V U : ℝ}
    (hl : MomentBound l V U) (hk : MomentBound k W Z)
    (hu : 0 ≤ U) (hv : U ≤ V)
    (route : X × Y → H) (a : X → H) (b : Y → H)
    (ab : ∀ x y, route (x,y) = a x * b y)
    (ba : ∀ y x, route (x,y) = b y * a x) (f : H → ℝ) :
    size (residual route (tensorKernel l k) f)^2 ≤
      U * (Z * size f ^ 2 + (W-Z) * size (marginal b f) ^ 2) +
      (V-U) * (Z * size (marginal a f) ^ 2 + (W-Z) * size (marginal route f) ^ 2) := by
  have bound := avg_le_avg fun p => hl.tensor_marginals hk hu hv (fun y => f (p * route y))
  simp only [avg_add,avg_mul] at bound
  rw [avg_translated_sq,avg_partial_sq route a b ab,
    avg_partial_sq (fun yx => route (yx.2,yx.1)) b a ba] at bound
  rw [size_sq,avg_prod_type,size_sq (marginal route f)]
  simp only [size_sq] at bound ⊢
  exact bound

end Shufflemath.HumanTime
