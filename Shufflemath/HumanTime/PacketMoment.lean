module

public import Shufflemath.HumanTime.SwapNumbers

@[expose] public section

/-!
# The second moment after forgetting order inside packets

Two copies of an order have the same recorded assignment when each
name has the same packet label in both. Averaging a density inside the
packets and squaring gives a weighted count of these pairs.
-/

namespace Shufflemath.HumanTime.PacketMoment

open Equiv FiniteDeck Finset

variable {s t : ℕ} {C : Type*} [DecidableEq C]

/-- Ordered pairs of position maps recording the same packet for every name. -/
def matching (u : Fin s → C) : Finset (Perm (Fin s) × Perm (Fin s)) :=
  univ.filter fun p => ∀ i, u (p.2 i) = u (p.1 i)

lemma fiber_sum {R : Type*} [AddCommMonoid R] (u : Fin s → C) (p : Perm (Fin s))
    (f : Perm (Fin s) → R) :
    ∑ x ∈ keeps u, f (x * p) =
      ∑ q ∈ univ.filter (fun q : Perm (Fin s) => ∀ i, u (q i) = u (p i)), f q := by
  refine sum_bij (fun x _ => x * p) ?_ (fun _ _ _ _ h => mul_right_cancel h) ?_
    (fun _ _ => rfl)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun i => mem_keeps.mp hx (p i)⟩
  · intro q hq
    refine ⟨q * p⁻¹,mem_keeps.mpr (fun i => ?_),inv_mul_cancel_right _ _⟩
    simpa using (mem_filter.mp hq).2 (p⁻¹ i)

/-- Arbitrary real weights and any partition into packets. -/
theorem mean_square (u : Fin s → C) (f : Perm (Fin s) → ℝ) :
    (avg fun p => mean u f p ^ 2) =
      (∑ pq ∈ matching u, f pq.1 * f pq.2) / (#(keeps u) * (s.factorial : ℝ)) := by
  rw [avg,Fintype.card_perm,Fintype.card_fin]
  simp only [sq]
  rw [mean_symm (u := u) f (mean u f),mean_of_coloured (mean_coloured f)]
  simp only [mean_apply,fiber_sum,mul_div_assoc',← sum_div,div_div]
  congr 1
  rw [matching,sum_filter,Fintype.sum_prod_type]
  simp only [← sum_filter,mul_sum]

lemma slices_mem {x : Perm (Fin s)} : x ∈ slices s t ↔ x ∈ keeps (half s t) := by
  rw [mem_keeps]
  change (∀ i, (x i : ℕ) < t ↔ (i : ℕ) < t) ↔ _
  simp only [half]
  constructor
  · intro h i
    simp only [h]
  · intro h i
    have := h i
    split_ifs at this <;> simp_all
    omega

lemma folded_eq (t : ℕ) (w : Perm (Fin s) → ℝ) (p : Perm (Fin s)) :
    folded (slices s t) w p⁻¹ = mean (half s t) (fun q => w q⁻¹) p := by
  let := Fintype.ofFinite (slices s t)
  have sum (g : Perm (Fin s) → ℝ) :
      (∑ x : slices s t, g (x : Perm (Fin s))) = ∑ x ∈ keeps (half s t), g x := by
    exact sum_bij (fun x _ => x.val) (fun x _ => slices_mem.mp x.property)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x,slices_mem.mpr hx⟩,mem_univ _,rfl⟩)
      (fun _ _ => rfl)
  have card := sum (fun _ => 1)
  simp at card
  rw [mean_apply,← sum_keeps_inv]
  simp only [mul_inv_rev,inv_inv]
  unfold folded avg
  rw [sum (fun x => w (p⁻¹*x))]
  congr 1
  exact_mod_cast card

/-- Count the two inverse descent numbers of output orders, represented
by maps from names to positions. This is a specification for run counting. -/
def countsFor (u : Fin s → C) (i j : ℕ) : ℕ :=
  #((matching u).filter fun pq =>
    (descentCount s pq.1, descentCount s pq.2) = (i,j))

theorem by_descents_for {R : Type*} [Semiring R] (hs : 0 < s) (u : Fin s → C) (f : ℕ → ℕ → R) :
    (∑ pq ∈ matching u, f (descentCount s pq.1) (descentCount s pq.2)) =
      ∑ i ∈ range s, ∑ j ∈ range s, (countsFor u i j : R) * f i j := by
  rw [← sum_fiberwise_of_maps_to
    (g := fun pq : Perm (Fin s) × Perm (Fin s) =>
      (descentCount s pq.1,descentCount s pq.2))
    (t := range s ×ˢ range s) (fun pq _ => mem_product.mpr
      ⟨mem_range.mpr (descentCount_lt _ hs _),mem_range.mpr (descentCount_lt _ hs _)⟩),
    sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl (g := fun _ => f i j) (fun pq h => by
    obtain ⟨a,b⟩ := Prod.mk.inj (mem_filter.mp h).2
    rw [a,b]),sum_const,nsmul_eq_mul]
  rfl

def counts (s t i j : ℕ) : ℕ := countsFor (half s t) i j

theorem by_descents {R : Type*} [Semiring R] (hs : 0 < s) (t : ℕ) (f : ℕ → ℕ → R) :
    (∑ pq ∈ matching (half s t), f (descentCount s pq.1) (descentCount s pq.2)) =
      ∑ i ∈ range s, ∑ j ∈ range s, (counts s t i j : R) * f i j := by
  exact by_descents_for hs (half s t) f

/-- Forgetting the second descent count recovers an Eulerian row,
with one copy for each reordering inside the two packets. -/
theorem row_sum {i : ℕ} (hi : i < s) (ht : t ≤ s) :
    ∑ j ∈ range s, counts s t i j =
      (eulerRow s).getD i 0 * (t.factorial * (s-t).factorial) := by
  have hs : 0 < s := by omega
  let g (d : ℕ) := if d = i then 1 else 0
  have h := by_descents hs t (fun d _ => g d)
  rw [matching,sum_filter,Fintype.sum_prod_type] at h
  simp only [← sum_filter,← fiber_sum] at h
  simp only [sum_const,nsmul_eq_mul,card_keeps,
    Fin.prod_univ_two,room_half ht,ite_true,one_ne_zero,ite_false] at h
  rw [← mul_sum,sum_descents hs g] at h
  simp [g,hi] at h
  rw [mul_comm]
  simpa using h.symm

def numerator (s t a : ℕ) : ℕ :=
  ∑ i ∈ range s, ∑ j ∈ range s, counts s t i j *
    (labelFiberNum s a i * labelFiberNum s a j)

/-- Exact second moment of the likelihood of the set above a cut. -/
def moment (s t r : ℕ) : ℚ :=
  ((s.choose t * numerator s t (2^r) : ℕ) : ℚ) / ((2^r : ℚ)^s)^2

lemma likelihood (r : ℕ) (p : Perm (Fin s)) :
    dens s r p⁻¹ =
      s.factorial / ((2:ℝ)^r)^s * (labelFiberNum s (2^r) (descentCount s p) : ℝ) := by
  rw [dens,riffles_mass,show (p⁻¹).symm = p from inv_inv p,labelFiberNum]
  push_cast
  ring

/-- The exact scalar that may be supplied to `swap_ends` in place of
the reversal bound, for any cut (including an empty packet). -/
theorem folded_moment (hs : 0 < s) (ht : t ≤ s) (r : ℕ) :
    (avg fun p => folded (slices s t) (dens s r) p ^ 2) = (moment s t r : ℝ) := by
  rw [← avg_equiv (Equiv.inv (Perm (Fin s)))]
  simp only [Equiv.inv_apply,folded_eq]
  rw [mean_square,card_keeps,Fin.prod_univ_two,room_half ht,room_half ht]
  simp only [ite_true,one_ne_zero,ite_false]
  let d := labelFiberNum s (2^r)
  let c := (s.factorial : ℝ) / ((2:ℝ)^r)^s
  have e (p q : Perm (Fin s)) :
      dens s r p⁻¹ * dens s r q⁻¹ = c^2 * ((d (descentCount s p) : ℝ) * d (descentCount s q)) := by
    rw [likelihood,likelihood]
    unfold c d
    ring
  simp only [e,← mul_sum]
  rw [by_descents hs t (fun i j => (d i : ℝ) * d j)]
  have h : (s.choose t : ℝ) * t.factorial * (s-t).factorial = s.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ht
  unfold c d moment numerator
  push_cast
  field_simp
  rw [← h]
  ring

end Shufflemath.HumanTime.PacketMoment
