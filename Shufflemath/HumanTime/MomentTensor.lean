module

public import Shufflemath.HumanTime.OneCard

@[expose] public section

/-!
# Second moment bounds for a pair of finite kernels

Each kernel may have a larger squared multiplier on constants than
on centered weights. With two kernels the constant multipliers multiply.
On the remainder, take the larger of the two mixed products. The
incoming weight can depend jointly on both coordinates.
-/

namespace Shufflemath.HumanTime

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

lemma avg_prod_type (f : α × β → ℝ) :
    avg f = avg fun x => avg fun y => f (x,y) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div,
    div_div,mul_comm]

/-- Transport a weight through a kernel expressed as densities
relative to uniform counting measure on the output. -/
noncomputable def transport (k : α → γ → ℝ) (f : α → ℝ) (z : γ) : ℝ :=
  avg fun x => f x * k x z

/-- Squared multipliers W on the mean and Z on the centered part. -/
def MomentBound (k : α → γ → ℝ) (W Z : ℝ) : Prop :=
  ∀ f : α → ℝ, size (transport k f)^2 ≤ Z * size f ^ 2 + (W-Z) * avg f ^ 2

variable [Nonempty α] [Nonempty β]

lemma center_energy (f : α → ℝ) :
    (avg fun x => (f x - avg f)^2) = size f ^ 2 - avg f ^ 2 := by
  have e (x) : (f x - avg f)^2 = f x ^ 2 - (2 * avg f) * f x + avg f ^ 2 := by ring
  simp only [e,avg_add,avg_sub,avg_mul,avg_same,size_sq]
  ring

/-- The two centered marginal energies fit in the centered joint energy. -/
theorem marginals_le (w : α → β → ℝ) :
    size (fun x => avg (w x))^2 + size (fun y => avg fun x => w x y)^2 ≤
      (avg fun x => size (w x)^2) + (avg fun x => avg (w x))^2 := by
  have e : (avg fun y => ((avg fun x => w x y) - avg fun x => avg (w x))^2) ≤
      avg fun y => avg fun x => (w x y - avg (w x))^2 := by
    exact avg_le_avg fun y => by rw [← avg_sub]; exact sq_avg_le _
  rw [avg_comm (fun y x => (w x y - avg (w x))^2)] at e
  simp only [center_energy,avg_sub] at e
  have c := center_energy (fun y => avg fun x => w x y)
  rw [← avg_comm w] at c
  rw [c] at e
  rw [size_sq (fun x => avg (w x))]
  linarith

variable {W Z V Y : ℝ}

private lemma combine_marginals (hw : Z ≤ W) (hy : 0 ≤ Y)
    {L R A B F : ℝ} (a : F ≤ A) (b : F ≤ B) (m : A+B ≤ R+F)
    (h : L ≤ Z*(Y*R + (V-Y)*A) + (W-Z)*(Y*B + (V-Y)*F)) :
    L ≤ max (W*Y) (Z*V) * R + (W*V-max (W*Y) (Z*V)) * F := by
  let M := max (W*Y) (Z*V)
  have x := mul_le_mul_of_nonneg_right (show Z*V ≤ M from le_max_right _ _) (sub_nonneg.mpr a)
  have y := mul_le_mul_of_nonneg_right (show W*Y ≤ M from le_max_left _ _) (sub_nonneg.mpr b)
  have z := mul_le_mul_of_nonneg_right (show Z*Y ≤ M from
    (mul_le_mul_of_nonneg_right hw hy).trans (le_max_left _ _)) (sub_nonneg.mpr m)
  change L ≤ M * R + (W*V-M) * F
  linarith only [h,x,y,z]

/-- Independent kernels act on an arbitrary joint input. -/
noncomputable def tensorKernel (k : α → γ → ℝ) (l : β → δ → ℝ)
    (x : α × β) (z : γ × δ) := k x.1 z.1 * l x.2 z.2

omit [Fintype γ] [Fintype δ] [Nonempty α] [Nonempty β] in
lemma transport_tensor (k : α → γ → ℝ) (l : β → δ → ℝ) (w : α × β → ℝ)
    (z : γ) (p : δ) :
    transport (tensorKernel k l) w (z,p) =
      transport k (fun x => transport l (fun y => w (x,y)) p) z := by
  unfold transport
  rw [avg_prod_type]
  congr 1
  funext x
  rw [mul_comm _ (k x z),← avg_mul]
  congr 1
  funext y
  unfold tensorKernel
  ring

omit [Nonempty α] [Nonempty β] in
/-- Keep the energy of each marginal. An interaction invisible in both
marginals receives the product of the two centered multipliers. -/
theorem MomentBound.tensor_marginals {k : α → γ → ℝ} {l : β → δ → ℝ}
    (hk : MomentBound k W Z) (hl : MomentBound l V Y)
    (hz : 0 ≤ Z) (hw : Z ≤ W) (f : α × β → ℝ) :
    size (transport (tensorKernel k l) f)^2 ≤
      Z * (Y * size f ^ 2 + (V-Y) * size (fun x => avg fun y => f (x,y)) ^ 2) +
      (W-Z) * (Y * size (fun y => avg fun x => f (x,y)) ^ 2 + (V-Y) * avg f ^ 2) := by
  let w := fun x y => f (x,y)
  let g := fun p x => transport l (w x) p
  let a := fun x => avg (w x)
  let b := fun y => avg fun x => w x y
  have out : size (transport (tensorKernel k l) f)^2 =
      avg fun p => size (transport k (g p))^2 := by
    simp only [size_sq]
    rw [avg_prod_type,avg_comm]
    simp only [transport_tensor,g,w]
  have total : size f ^ 2 = avg fun x => size (w x)^2 := by
    simp only [size_sq]
    exact avg_prod_type _
  have first : (avg fun p => size (g p)^2) ≤
      Y * (avg fun x => size (w x)^2) + (V-Y) * size a ^ 2 := by
    rw [show (avg fun p => size (g p)^2) = avg fun x => size (transport l (w x))^2 by
      simp only [size_sq,g]; rw [avg_comm]]
    have h := avg_le_avg fun x => hl (w x)
    rw [avg_add,avg_mul,avg_mul] at h
    rw [size_sq a]
    exact h
  have second : (avg fun p => avg (g p) ^ 2) ≤
      Y * size b ^ 2 + (V-Y) * avg a ^ 2 := by
    have e (p) : avg (g p) = transport l b p := by
      unfold g transport b
      rw [avg_comm]
      congr 1
      funext y
      rw [mul_comm _ (l y p),← avg_mul]
      exact congrArg avg (funext fun x => mul_comm _ _)
    simp only [e,← size_sq]
    rw [show avg a = avg b from avg_comm w]
    exact hl b
  rw [total,out,show avg f = avg a from avg_prod_type f]
  have h := avg_le_avg fun p => hk (g p)
  rw [avg_add,avg_mul,avg_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left first hz)
    (mul_le_mul_of_nonneg_left second (sub_nonneg.mpr hw)))

/-- Two bounds tensorize without any independence hypothesis on w.
Use the larger centered rate relative to the corresponding constant. -/
theorem MomentBound.tensor {k : α → γ → ℝ} {l : β → δ → ℝ}
    (hk : MomentBound k W Z) (hl : MomentBound l V Y)
    (hz : 0 ≤ Z) (hw : Z ≤ W) (hy : 0 ≤ Y) :
    MomentBound (tensorKernel k l) (W*V) (max (W*Y) (Z*V)) := by
  intro f
  let w := fun x y => f (x,y)
  let a := fun x => avg (w x)
  let b := fun y => avg fun x => w x y
  have total : size f ^ 2 = avg fun x => size (w x)^2 := by
    simp only [size_sq]
    exact avg_prod_type _
  have bound := hk.tensor_marginals hl hz hw f
  have b0 : avg a ^ 2 ≤ size b ^ 2 := by
    rw [show avg a = avg b from avg_comm w,size_sq]
    exact sq_avg_le b
  rw [total,show avg f = avg a from avg_prod_type f] at bound ⊢
  exact combine_marginals hw hy (show avg a ^ 2 ≤ size a ^ 2 by rw [size_sq]; exact sq_avg_le _)
    b0 (marginals_le w) bound

end Shufflemath.HumanTime
