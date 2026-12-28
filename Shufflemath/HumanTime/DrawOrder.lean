module

public import Shufflemath.HumanTime.Damping
public import Shufflemath.HumanTime.OrderedDraws
public import Shufflemath.HumanTime.Squares

@[expose] public section

/-!
# Ordering the observed cards

Sample an ideal assignment of names, then an independent uniform order.
The assignment density is 1 + S + J. We control S in mean square and
the interaction J in absolute mean. The last phase has a conditional
density D which may depend on the assignment. Its normalization cancels
the cross term with S and preserves the absolute mean of J exactly.
-/

namespace Shufflemath.HumanTime

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Bounds in TV units, with all averages relative to the ideal experiment.
The index α may include auxiliary randomness used to produce the sets. -/
structure OrderErrors (S J : α → ℝ) (D : α → β → ℝ) (L H F : ℝ) : Prop where
  centered : avg S = 0
  singles : (avg fun x => S x ^ 2) ≤ 4 * L ^ 2
  interaction : (avg fun x => |J x|) ≤ 2 * H
  nonneg : ∀ x y, 0 ≤ D x y
  normalized : ∀ x, avg (D x) = 1
  finish : ∀ x, (avg fun y => (D x y - 1) ^ 2) ≤ 4 * F ^ 2


section Mixtures

open Finset

variable {γ : Type*} [Fintype γ]

lemma sq_ex_le (p : Dist γ) (g : γ → ℝ) :
    (ex p g)^2 ≤ ex p (fun z => g z ^ 2) := by
  let w := fun z => (Dist.mass p z : ℝ)
  have hw (z) : 0 ≤ w z := by unfold w; exact_mod_cast Dist.mass_nonneg p z
  have bound := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun z => w z * g z) (f := w) (g := fun z => w z * g z ^ 2)
    (fun z _ => hw z) (fun z _ => mul_nonneg (hw z) (sq_nonneg _)) (fun z _ => by
      rw [mul_pow,sq,mul_assoc])
  rw [show ∑ z, w z = 1 from sum_mass p,one_mul] at bound
  exact bound

lemma avg_ex (p : Dist γ) (f : γ → β → ℝ) :
    (avg fun y => ex p (fun z => f z y)) = ex p (fun z => avg (f z)) := by
  unfold ex
  rw [avg_fintype_sum]
  simp only [avg_mul]

/-- The unknown incoming order may depend arbitrarily on the named sets.
A mixture of relabellings of the final density preserves its mean and
cannot increase its mean squared deviation from uniform. -/
theorem OrderErrors.of_mixture {S J : α → ℝ} {L H F : ℝ}
    (centered : avg S = 0) (singles : (avg fun x => S x ^ 2) ≤ 4 * L ^ 2)
    (interaction : (avg fun x => |J x|) ≤ 2 * H)
    (p : α → Dist γ) (e : α → γ → Equiv.Perm β) (d : β → ℝ)
    (pos : ∀ y, 0 ≤ d y) (one : avg d = 1)
    (last : (avg fun y => (d y - 1) ^ 2) ≤ 4 * F ^ 2) :
    OrderErrors S J (fun x y => ex (p x) (fun z => d (e x z y))) L H F where
  centered := centered
  singles := singles
  interaction := interaction
  nonneg x y := (ex_const (p x) 0).ge.trans (ex_mono _ fun _ => pos _)
  normalized x := by
    rw [avg_ex]
    simp only [avg_equiv,one,ex_const]
  finish x := by
    simp only [← ex_sub_const]
    refine (avg_le_avg (fun y => sq_ex_le (p x) (fun z => d (e x z y) - 1))).trans ?_
    rw [avg_ex]
    refine (ex_mono _ ?_).trans (ex_const (p x) (4 * F ^ 2)).le
    intro z
    rw [avg_equiv (e x z) (fun y => (d y - 1)^2)]
    exact last

end Mixtures

section Independent

open Finset Equiv

lemma avg_product (f : α → ℝ) (g : β → ℝ) :
    (avg fun p : α × β => f p.1 * g p.2) = avg f * avg g := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_mul_div_comm, ← mul_sum, ← sum_mul]

variable [Nonempty α] [Nonempty β]

private lemma avg_center_sq {f : α → ℝ} (h : avg f = 1) :
    (avg fun x => (f x - 1)^2) = (avg fun x => f x ^ 2) - 1 := by
  rw [show (fun x => (f x - 1)^2) = (fun x => f x ^ 2 - 2 * f x + 1) by funext x; ring,
    avg_add,avg_sub,avg_mul,h,avg_same]
  ring

/-- The second moments multiply for independent densities. The two
piles can have different sizes and different batches of riffles. -/
theorem product_density_sq {f : α → ℝ} {g : β → ℝ} (hf : avg f = 1) (hg : avg g = 1) :
    (avg fun p : α × β => (f p.1 * g p.2 - 1)^2) =
      (1 + avg fun x => (f x - 1)^2) * (1 + avg fun y => (g y - 1)^2) - 1 := by
  have one := (avg_product f g).trans (by rw [hf,hg,one_mul])
  rw [avg_center_sq one,avg_center_sq hf,avg_center_sq hg]
  simp only [mul_pow]
  rw [avg_product (fun x => f x ^ 2) (fun y => g y ^ 2)]
  ring

end Independent

/-- Exact chi-square divergence of a batch of forward GSR passes. -/
def batchChiSq (s r : ℕ) : ℚ := meanSq s (2 ^ r) (allOrders s (2 ^ r))

/-- Two independently riffled output piles with arbitrary incoming orders
conditional on the assignment of names. -/
theorem OrderErrors.of_two_riffles {γ : Type*} [Fintype γ] {S J : α → ℝ}
    {L H : ℝ} {F : ℚ} (centered : avg S = 0)
    (singles : (avg fun x => S x ^ 2) ≤ 4 * L ^ 2)
    (interaction : (avg fun x => |J x|) ≤ 2 * H)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (r s : ℕ)
    (last : (1 + batchChiSq a r) * (1 + batchChiSq b s) - 1 ≤ 4 * F ^ 2)
    (p : α → Dist γ) (e : α → γ → Equiv.Perm (Equiv.Perm (Fin a) × Equiv.Perm (Fin b))) :
    OrderErrors S J (fun x y => ex (p x) (fun z =>
      dens a r (e x z y).1 * dens b s (e x z y).2)) L H F := by
  let d := fun q : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) => dens a r q.1 * dens b s q.2
  apply OrderErrors.of_mixture centered singles interaction p e d
  · intro y
    have nonneg (n t : ℕ) (q : Equiv.Perm (Fin n)) : 0 ≤ dens n t q :=
      mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast Dist.mass_nonneg _ q)
    exact mul_nonneg (nonneg _ _ _) (nonneg _ _ _)
  · rw [show avg d = _ from avg_product (dens a r) (dens b s),dens_one,dens_one,one_mul]
  · unfold d
    rw [product_density_sq (dens_one a r) (dens_one b s),dens_sq ha,dens_sq hb]
    unfold batchChiSq at last
    exact_mod_cast last

namespace OrderErrors

variable [Nonempty α] [Nonempty β] {S J : α → ℝ} {D : α → β → ℝ} {L H F : ℝ}

/-- Mean square of the main term. This step requires only a normalized
final density and a uniform conditional second moment bound. -/
theorem joint_sq (h : OrderErrors S J D L H F) :
    (avg fun x => avg fun y => ((1 + S x) * D x y - 1) ^ 2) ≤
      4 * (L^2 * (1 + 4*F^2) + F^2) := by
  have step (x) : (avg fun y => ((1 + S x) * D x y - 1) ^ 2) ≤
      (1 + 4*F^2) * S x ^ 2 + (8*F^2) * S x + 4*F^2 := by
    have e : (fun y => ((1 + S x) * D x y - 1) ^ 2) =
        fun y => S x ^ 2 + (2 * S x * (1 + S x)) * (D x y - 1) +
          (1 + S x) ^ 2 * (D x y - 1) ^ 2 := by funext y; ring
    rw [e,avg_add,avg_add,avg_same,avg_mul,avg_sub,h.normalized,avg_same,avg_mul]
    linarith [mul_le_mul_of_nonneg_left (h.finish x) (sq_nonneg (1 + S x))]
  refine (avg_le_avg step).trans ?_
  rw [avg_add,avg_add,avg_mul,avg_mul,h.centered,avg_same]
  linarith [mul_le_mul_of_nonneg_left h.singles (by positivity : 0 ≤ 1 + 4*F^2)]

/-- The L¹ error does not pay a second time for the final shuffle. -/
theorem joint_abs (h : OrderErrors S J D L H F) :
    (avg fun x => avg fun y => |(1 + S x + J x) * D x y - 1|) ≤
      2 * (Real.sqrt (L^2 * (1 + 4*F^2) + F^2) + H) := by
  let A := fun x y => |(1 + S x) * D x y - 1|
  have main : (avg fun x => avg (A x)) ≤ 2 * Real.sqrt (L^2 * (1 + 4*F^2) + F^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    refine (sq_avg_le _).trans ((avg_le_avg fun x => sq_avg_le (A x)).trans ?_)
    simpa only [A,sq_abs,show (2 : ℝ)^2 = 4 by norm_num] using h.joint_sq
  have step (x) : (avg fun y => |(1 + S x + J x) * D x y - 1|) ≤ avg (A x) + |J x| := by
    calc
      _ ≤ avg fun y => A x y + |J x| * D x y := by
        apply avg_le_avg
        intro y
        rw [add_mul, add_sub_right_comm]
        exact (abs_add_le _ _).trans (by rw [abs_mul,abs_of_nonneg (h.nonneg x y)])
      _ = _ := by rw [avg_add,avg_mul,h.normalized,mul_one]
  refine (avg_le_avg step).trans ?_
  rw [avg_add,mul_add]
  exact add_le_add main h.interaction

end OrderErrors

variable [Nonempty α] [Nonempty β] {S J : α → ℝ} {D : α → β → ℝ}
  {L H F I : ℝ} {ι : Type*} {n k : ℕ} {P : Fin k ↪ Fin n}
  {T : ((ι → List ℕ) → ℝ) → ℝ} {r : ι}

/-- Compare a test event after reweighting a two-stage experiment. -/
private lemma event_shift (w : α → β → ℝ) (one : (avg fun x => avg (w x)) = 1)
    (E : α → β → Prop) [∀ x, DecidablePred (E x)] :
    (avg fun x => avg fun y => if E x y then w x y else 0) ≤
      (avg fun x => avg fun y => if E x y then (1 : ℝ) else 0) +
      (avg fun x => avg fun y => |w x y - 1|) / 2 := by
  have step (x y) : (if E x y then w x y else 0) ≤
      (if E x y then (1 : ℝ) else 0) + (1/2) * (w x y - 1 + |w x y - 1|) := by
    split <;> linarith [le_abs_self (w x y - 1),neg_le_abs (w x y - 1)]
  refine (avg_le_avg fun x => avg_le_avg (step x)).trans ?_
  simp only [avg_add,avg_mul,avg_sub,avg_same,one]
  linarith

/-- TV bound from the ideal assignment error, half RMS of the single
errors, half absolute mean of their interaction, and half RMS of the
conditional order error, in that order. -/
noncomputable def orderBound (I L H F : ℝ) : ℝ :=
  I + Real.sqrt (L^2 * (1 + 4*F^2) + F^2) + H

/-- An event-level certificate for a joint ordered draw. The ideal experiment
uses a uniform seed for the named sets and a uniform order. It may be
many-to-one. Only the observed tuple must have the stated law. -/
theorem DrawsWithin.of_order (h : OrderErrors S J D L H F) (sample : α → β → Fin k → ℕ)
    (ideal : ∀ E : (Fin k → ℕ) → Prop, ∀ [DecidablePred E],
      (avg fun x => avg fun y => if E (sample x y) then (1 : ℝ) else 0) ≤
        share n (fun l => E (observe P l)) + I)
    (one : T (fun _ => 1) = 1)
    (actual : ∀ E : (Fin k → ℕ) → Prop, ∀ [DecidablePred E],
      T (fun s => if E (observe P (s r)) then 1 else 0) =
        avg fun x => avg fun y => if E (sample x y) then (1+S x+J x)*D x y else 0) :
    DrawsWithin T r P (orderBound I L H F) := by
  let w := fun x y => (1+S x+J x)*D x y
  have norm : (avg fun x => avg (w x)) = 1 := by
    simpa [w,one] using (actual (fun _ => True)).symm
  intro E dec
  rw [actual E]
  refine (event_shift w norm (fun x y => E (sample x y))).trans ?_
  have err := h.joint_abs
  unfold w orderBound
  linarith [ideal E]

/-- Check an upper bound using only rational arithmetic. -/
theorem orderBound_le {I L H F t : ℚ} (room : 0 ≤ t - H - I)
    (sq : L^2 * (1 + 4*F^2) + F^2 ≤ (t-H-I)^2) :
    orderBound I L H F ≤ t := by
  unfold orderBound
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le']
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by exact_mod_cast room, by exact_mod_cast sq⟩

end Shufflemath.HumanTime
