module

public import Shufflemath.HumanTime.InputPacket

@[expose] public section

/-!
# The comparison between two input packets

Given the output slots of the two packets, rank the slots of each
separately. The two internal orders are independent and uniform.
One comparison, across the join, is left over. We can bound its
effect without assuming independence from either order.
-/

namespace Shufflemath.HumanTime.InputPacket

open Equiv Finset FiniteDeck

variable {s t : ℕ}

/-- A contiguous segment of comparisons depends only on relative order. -/
lemma segment {m b : ℕ} (hb : b + m ≤ s) (p : Perm (Fin s)) (x : Perm (Fin m))
    (ord : ∀ i j : Fin m, x i < x j ↔
      p ⟨b+i, by omega⟩ < p ⟨b+j, by omega⟩) :
    ∑ i ∈ range (m-1), descentMask s p (b+i) = descentCount m x := by
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have e := ord ⟨i+1,by omega⟩ ⟨i,by omega⟩
  simp only [Fin.lt_def] at e
  simp only [descentMask,show b+(i+1) < s by omega,show i+1 < m by omega,dite_true,
    add_assoc,gt_iff_lt,e]

/-- For a fixed output, changing variables by two fixed permutations
makes both internal descent counts the ordinary Eulerian statistics. -/
theorem join_descents (ht : 0 < t) (hu : t < s) (hs : ∑ i, caps s t i = s)
    (p : Perm (Fin s)) :
    ∃ (a : Perm (Fin t)) (b : Perm (Fin (s-t))), ∀ (x : Perm (Fin t)) (y : Perm (Fin (s-t))),
      let d := descentCount t (a*x) + descentCount (s-t) (b*y)
      let z := p * pile hs 1 y * pile hs 0 x
      descentCount s z = d + descentMask s z (t-1) := by
  let slot (i : Fin (s-t)) : Fin s := ⟨t+i,by omega⟩
  have inj : Function.Injective slot := fun _ _ e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  obtain ⟨b,hb⟩ := exists_order (p.injective.comp inj)
  refine ⟨pat hu.le p,b,fun x y => ?_⟩
  let z := p * pile hs 1 y * pile hs 0 x
  have left : ∑ i ∈ range (t-1), descentMask s z (0+i) = descentCount t (pat hu.le p * x) := by
    apply segment (by omega)
    intro i j
    have e (k : Fin t) : z ⟨0+k,by omega⟩ = p (Fin.castLE hu.le (x k)) := by
      rw [show (⟨0+k,by omega⟩ : Fin s) = Fin.castLE hu.le k by ext; simp]
      change p (embedOneDeck s 2 (caps s t) hs 1 y
        (embedOneDeck s 2 (caps s t) hs 0 x (Fin.castLE hu.le k))) = _
      rw [embed_left hs _ _ hu.le,embed_right_left hs _ _ hu.le]
    rw [e,e,Perm.mul_apply,Perm.mul_apply,pat_lt]
  have right : ∑ i ∈ range (s-t-1), descentMask s z (t+i) = descentCount (s-t) (b*y) := by
    apply segment (by omega)
    intro i j
    have e (k : Fin (s-t)) : z ⟨t+k,by omega⟩ = p (slot (y k)) := by
      change p (embedOneDeck s 2 (caps s t) hs 1 y
        (embedOneDeck s 2 (caps s t) hs 0 x ⟨t+k,by omega⟩)) = _
      rw [embed_left_right hs _ _ hu.le,embed_right hs _ _ hu.le]
    rw [e,e,Perm.mul_apply,Perm.mul_apply]
    exact hb _ _
  simp only [zero_add] at left
  have split : (∑ i ∈ range t, descentMask s z i) =
      descentCount t (pat hu.le p * x) + descentMask s z (t-1) := by
    rw [← left,← sum_range_succ,Nat.sub_add_cancel ht]
  change (∑ i ∈ range (s-1), descentMask s z i) = _
  rw [show s-1 = t+(s-t-1) by omega,sum_range_add,split,right,add_right_comm]

/-- Eulerian average with the comparison at the join forced to k.
Only k=0 and k=1 are used. -/
def endpoint (s t r k : ℕ) : ℚ :=
  let u := s-t
  let raw := ∑ j ∈ range u, (eulerRow u).getD j 0 *
    ∑ i ∈ range t, (eulerRow t).getD i 0 * labelFiberNum s (2^r) (i+j+k)
  (s.factorial * raw : ℕ) / (((2:ℚ)^r)^s * t.factorial * u.factorial)

lemma endpoint_eq (ht : 0 < t) (hu : t < s) (r k : ℕ)
    (a : Perm (Fin t)) (b : Perm (Fin (s-t))) :
    (endpoint s t r k : ℝ) = avg fun y => avg fun x =>
      s.factorial / ((2:ℝ)^r)^s *
        (labelFiberNum s (2^r) (descentCount t (a*x) + descentCount (s-t) (b*y) + k) : ℝ) := by
  let f (i j : ℕ) := (labelFiberNum s (2^r) (i+j+k) : ℝ)
  have e (y : Perm (Fin (s-t))) :
      ∑ x, f (descentCount t (a*x)) (descentCount (s-t) (b*y)) =
        ∑ i ∈ range t, ((eulerRow t).getD i 0 : ℝ) * f i (descentCount (s-t) (b*y)) :=
    (Equiv.sum_comp (Equiv.mulLeft a)
      (fun z => f (descentCount t z) (descentCount (s-t) (b*y)))).trans
        (sum_descents ht (fun i => f i (descentCount (s-t) (b*y))))
  let g (j : ℕ) := ∑ i ∈ range t, ((eulerRow t).getD i 0 : ℝ) * f i j
  have e' := (Equiv.sum_comp (Equiv.mulLeft b)
    (fun z => g (descentCount (s-t) z))).trans (sum_descents (Nat.sub_pos_of_lt hu) g)
  simp only [avg,Fintype.card_perm,Fintype.card_fin,← mul_sum,← sum_div]
  unfold f at e
  rw [sum_congr rfl fun y _ => e y]
  change (∑ i, g (descentCount (s-t) (b*i))) = _ at e'
  unfold g f at e'
  rw [e']
  unfold endpoint
  push_cast
  ring

/-- The two endpoints hold uniformly over the order p. -/
theorem between (ht : 0 < t) (hu : t < s) (hs : ∑ i, caps s t i = s)
    (r : ℕ) (p : Perm (Fin s)) :
    let f := mixPile (pile hs 1) (mixPile (pile hs 0) (fun z => dens s r z⁻¹))
    (endpoint s t r 1 : ℝ) ≤ f p ∧ f p ≤ (endpoint s t r 0 : ℝ) := by
  obtain ⟨a,b,join⟩ := join_descents ht hu hs p
  have bound {d e : ℕ} (h : d ≤ e) :
      (labelFiberNum s (2^r) e : ℝ) ≤ labelFiberNum s (2^r) d := by
    exact_mod_cast Nat.choose_le_choose s (Nat.sub_le_sub_left h (2^r+s-1))
  simp only [endpoint_eq ht hu r 1 a b,endpoint_eq ht hu r 0 a b,mixPile,reorder,
    one_mul,PacketMoment.likelihood]
  constructor
  · refine avg_le_avg fun y => avg_le_avg fun x =>
      mul_le_mul_of_nonneg_left (bound ?_) (by positivity)
    rw [join x y]
    exact Nat.add_le_add_left (descentMask_le_one ..) _
  · refine avg_le_avg fun y => avg_le_avg fun x =>
      mul_le_mul_of_nonneg_left (bound ?_) (by positivity)
    rw [join x y]
    exact Nat.add_le_add_left (Nat.zero_le _) _

/-- A density of mean one with values between l and h has variance
at most (1-l)(h-1). -/
theorem size_between {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℝ} {l h : ℝ} (one : avg f = 1) (bounds : ∀ p, l ≤ f p ∧ f p ≤ h) :
    1 ≤ size f ^ 2 ∧ size f ^ 2 ≤ 1 + (1-l)*(h-1) := by
  rw [size_sq]
  constructor
  · simpa only [one,one_pow] using sq_avg_le f
  · have e : (avg fun p => f p ^ 2) ≤ avg fun p => (h+l)*f p - h*l := by
      refine avg_le_avg fun p => ?_
      nlinarith [mul_nonneg (sub_nonneg.mpr (bounds p).1) (sub_nonneg.mpr (bounds p).2)]
    rw [avg_sub,avg_mul,avg_same,one] at e
    linarith

lemma avg_mixPile {m : ℕ} (ι : Perm (Fin m) →* Perm (Fin s)) (f : Perm (Fin s) → ℝ) :
    avg (mixPile ι f) = avg f := by
  unfold mixPile reorder
  simp only [one_mul]
  rw [avg_comm]
  simp only [avg_mul_right _ f,avg_same]

def joinBound (s t r : ℕ) : ℚ :=
  1 + (1 - endpoint s t r 1) * (endpoint s t r 0 - 1)

/-- Squared constant multiplier, for any cut into two nonempty packets. -/
theorem mix_both (ht : 0 < t) (hu : t < s) (hs : ∑ i, caps s t i = s) (r : ℕ) :
    let w := size (mixPile (pile hs 1) (mixPile (pile hs 0) (fun p => dens s r p⁻¹)))^2
    1 ≤ w ∧ w ≤ (joinBound s t r : ℝ) := by
  unfold joinBound
  push_cast
  refine size_between ?_ (between ht hu hs r)
  rw [avg_mixPile,avg_mixPile]
  exact (avg_equiv (Equiv.inv _) (dens s r)).trans (dens_one s r)

end Shufflemath.HumanTime.InputPacket
