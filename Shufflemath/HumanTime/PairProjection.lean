module

public import Shufflemath.HumanTime.Sampling
public import Shufflemath.HumanTime.LowerBound
public import Shufflemath.HumanTime.Squares

@[expose] public section

/-!
# What remains of a pair after piles are grouped?

Write σ for the positions of the names in uniform order. Each position
has a fine pile label f and a recorded group label c. A test may know
the entire recorded assignment. Conditional on that information the
chance of sharing a fine pile can be computed without enumerating the
permutations, by exchanging a marked card with a peer in its group.
-/

namespace Shufflemath.HumanTime.PairProjection

open Finset Equiv

variable {n : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]
  {a b : Fin n} {f : Fin n → A} {c : Fin n → B}

/-- Number of positions besides x bearing the same label. -/
def peers (c : Fin n → B) (x : Fin n) :=
  #{y ∈ univ.erase x | c x = c y}

def same (c : Fin n → B) (x y : Fin n) : ℝ := if c x = c y then 1 else 0

lemma sum_same (c : Fin n → B) (a : Fin n) (σ : Perm (Fin n)) :
    ∑ i ∈ univ.erase a, same c (σ a) (σ i) = (peers c (σ a) : ℝ) := by
  unfold same peers
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  exact card_bij (fun i _ => σ i) (by simp +contextual)
    (fun _ _ _ _ eq => σ.injective eq) fun i hi =>
      ⟨σ.symm i,by simpa [Equiv.symm_apply_eq] using hi,by simp⟩

lemma same_sq (c : Fin n → B) (x y : Fin n) : same c x y ^ 2 = same c x y := by
  unfold same; split <;> simp

private lemma exchange (hab : a ≠ b) {i : Fin n} (hai : a ≠ i)
    (refines : ∀ x y, f x = f y → c x = c y) (T : Fin n → (Fin n → B) → ℝ) :
    (avg fun σ : Perm (Fin n) =>
      same f (σ a) (σ b) * same c (σ a) (σ i) * T (σ a) (c ∘ σ)) =
    (avg fun σ : Perm (Fin n) =>
      same f (σ a) (σ i) * same c (σ a) (σ b) * T (σ a) (c ∘ σ)) := by
  rw [← avg_mul_right (swap b i)]
  congr 1
  funext σ
  simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hab hai, swap_apply_left, swap_apply_right]
  by_cases eq : c (σ b) = c (σ i)
  · have perm : c ∘ ⇑(σ * swap b i) = c ∘ σ :=
      funext (fun j => apply_swap_eq_self (v := c ∘ σ) (i := b) (j := i) eq j)
    rw [perm]
  · by_cases fine : f (σ a) = f (σ i)
    · have ne : c (σ a) ≠ c (σ b) := fun h => eq (h.symm.trans (refines _ _ fine))
      simp [same, ne]
    · simp [same, fine]

private lemma average_peers (hab : a ≠ b)
    (refines : ∀ x y, f x = f y → c x = c y) (T : Fin n → (Fin n → B) → ℝ) :
    (avg fun σ : Perm (Fin n) =>
      same f (σ a) (σ b) * (peers c (σ a) : ℝ) * T (σ a) (c ∘ σ)) =
    (avg fun σ : Perm (Fin n) =>
      (peers f (σ a) : ℝ) * same c (σ a) (σ b) * T (σ a) (c ∘ σ)) := by
  simp only [← sum_same _ a, mul_sum, sum_mul, avg]
  rw [sum_comm, sum_comm (s := univ) (t := univ.erase a)]
  rw [sum_div,sum_div]
  exact sum_congr rfl fun i hi => exchange hab (ne_of_mem_erase hi).symm refines T


lemma peers_comp (c : Fin n → B) (σ : Perm (Fin n)) (a : Fin n) :
    peers (c ∘ σ) a = peers c (σ a) := by
  apply Nat.cast_injective (R := ℝ)
  rw [← sum_same c a σ]
  exact (sum_same (c ∘ σ) a 1).symm

/-- Conditional expectation against *any* test on the recorded labels.
We may also keep the exact position of the first card. Pile sizes may differ. -/
theorem conditional (hab : a ≠ b) (refines : ∀ x y, f x = f y → c x = c y)
    (T : Fin n → (Fin n → B) → ℝ) :
    (avg fun σ : Perm (Fin n) => same f (σ a) (σ b) * T (σ a) (c ∘ σ)) =
    avg fun σ : Perm (Fin n) => same c (σ a) (σ b) *
      ((peers f (σ a) : ℝ) / peers c (σ a)) * T (σ a) (c ∘ σ) := by
  have h := average_peers hab refines (fun x v => T x v / (peers c x : ℝ))
  refine Eq.trans ?_ (h.trans ?_) <;> congr 1 <;> funext σ
  · by_cases e : f (σ a) = f (σ b)
    · have pos : 0 < peers c (σ a) :=
        card_pos.mpr ⟨σ b,mem_filter.mpr ⟨mem_erase.mpr ⟨σ.injective.ne hab.symm,mem_univ _⟩,
          refines _ _ e⟩⟩
      have ne : (peers c (σ a) : ℝ) ≠ 0 := by positivity
      field_simp
    · simp [same,e]
  · ring

lemma avg_position (a : Fin n) (g : Fin n → ℝ) :
    (avg fun σ : Perm (Fin n) => g (σ a)) = avg g := by
  have one (i : Fin n) : (avg fun σ : Perm (Fin n) => g (σ i)) =
      avg fun σ : Perm (Fin n) => g (σ a) := by
    rw [← avg_mul_right (swap i a) (fun σ => g (σ i))]
    simp
  have h := avg_comm (fun (σ : Perm (Fin n)) (i : Fin n) => g (σ i))
  let : Nonempty (Fin n) := ⟨a⟩
  simpa only [one,avg_same,avg_equiv] using h.symm

/-- Probability of sharing a pile of size s. -/
noncomputable def rate (s n : ℕ) : ℝ := ((s-1 : ℕ) : ℝ) / (n-1 : ℕ)

variable {s : ℕ}

theorem same_weight (hab : a ≠ b) (equal : ∀ x, peers f x = s-1) (g : Fin n → ℝ) :
    (avg fun σ : Perm (Fin n) => same f (σ a) (σ b) * g (σ a)) =
      rate s n * avg g := by
  have h := conditional (c := fun _ => ()) hab (f := f) (by simp) (fun x _ => g x)
  simp only [equal] at h
  simpa [same,peers,rate,avg_mul,avg_position] using h

/-- Prediction from the recorded assignment alone for equal fine piles. -/
noncomputable def predict (s : ℕ) (v : Fin n → B) (a b : Fin n) : ℝ :=
  same v a b * ((s-1 : ℕ) : ℝ) / peers v a

theorem predict_test (hab : a ≠ b) (equal : ∀ x, peers f x = s-1)
    (refines : ∀ x y, f x = f y → c x = c y) (T : (Fin n → B) → ℝ) :
    (avg fun σ : Perm (Fin n) => same f (σ a) (σ b) * T (c ∘ σ)) =
    avg fun σ : Perm (Fin n) => predict s (c ∘ σ) a b * T (c ∘ σ) := by
  rw [conditional hab refines (fun _ v => T v)]
  simp only [predict, peers_comp,equal,← mul_div_assoc]
  rfl

theorem predict_mean (hab : a ≠ b) (equal : ∀ x, peers f x = s-1)
    (refines : ∀ x y, f x = f y → c x = c y) :
    (avg fun σ : Perm (Fin n) => predict s (c ∘ σ) a b) = rate s n := by
  let : Nonempty (Fin n) := ⟨a⟩
  simpa only [mul_one,avg_same] using (predict_test hab equal refines (fun _ => 1)).symm.trans
    (same_weight hab equal (fun _ => 1))

theorem predict_second (hab : a ≠ b) (equal : ∀ x, peers f x = s-1)
    (refines : ∀ x y, f x = f y → c x = c y) :
    (avg fun σ : Perm (Fin n) => predict s (c ∘ σ) a b ^ 2) =
    rate s n * avg (fun x => ((s-1 : ℕ) : ℝ) / peers c x) := by
  simp only [sq, ← predict_test hab equal refines (fun v => predict s v a b)]
  rw [← same_weight hab equal]
  congr 1
  funext σ
  rw [predict,peers_comp]
  by_cases e : f (σ a) = f (σ b)
  · simp [same,refines _ _ e]
  · simp [same,e]


/-- Second moment when r positions form the reserve and all other
piles of size s are recorded individually. -/
noncomputable def reserveSecond (s n r : ℕ) : ℝ :=
  rate s n * (((n-r : ℕ) : ℝ) + r * rate s r) / n

theorem reserve_second (hab : a ≠ b) (hs : 1 < s) (equal : ∀ x, peers f x = s-1)
    (refines : ∀ x y, f x = f y → c x = c y) (R : Finset (Fin n))
    (inside : ∀ x ∈ R, peers c x = R.card-1) (outside : ∀ x ∉ R, peers c x = s-1) :
    (avg fun σ : Perm (Fin n) => predict s (c ∘ σ) a b ^ 2) = reserveSecond s n R.card := by
  rw [predict_second hab equal refines, reserveSecond, avg, Fintype.card_fin, mul_div_assoc]
  congr 2
  rw [← sum_add_sum_compl R]
  have ne : ((s-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt hs
  rw [sum_congr rfl fun x hx => by rw [inside x hx],
    sum_congr (s₁ := Rᶜ) rfl fun x hx => by rw [outside x (mem_compl.mp hx),div_self ne]]
  simp [rate,add_comm,card_compl]

private lemma centered {Ω : Type*} [Fintype Ω] [Nonempty Ω] (g : Ω → ℝ) {u : ℝ}
    (h : avg g = u) :
    (avg fun x => (g x - u)^2) = (avg fun x => g x ^ 2) - u^2 := by
  rw [show (fun x => (g x - u)^2) = (fun x => g x ^ 2 - (2*u) * g x + u^2) by funext x; ring,
      avg_add,avg_sub,avg_mul,h,avg_same]
  ring

/-- Fraction of the original centered squared norm retained after pooling. -/
noncomputable def retained (s n r : ℕ) : ℝ :=
  (reserveSecond s n r - rate s n ^ 2) / (rate s n * (1 - rate s n))

theorem reserve_fraction (hab : a ≠ b) (hs : 1 < s) (equal : ∀ x, peers f x = s-1)
    (refines : ∀ x y, f x = f y → c x = c y) (R : Finset (Fin n))
    (inside : ∀ x ∈ R, peers c x = R.card-1) (outside : ∀ x ∉ R, peers c x = s-1) :
    (avg fun σ : Perm (Fin n) => (predict s (c ∘ σ) a b - rate s n)^2) /
      (avg fun σ : Perm (Fin n) => (same f (σ a) (σ b) - rate s n)^2) = retained s n R.card := by
  let : Nonempty (Fin n) := ⟨a⟩
  have mean : (avg fun σ : Perm (Fin n) => same f (σ a) (σ b)) = rate s n := by
    simpa only [mul_one,avg_same] using same_weight hab equal (fun _ => 1)
  rw [centered _ (predict_mean hab equal refines),centered _ mean,
    reserve_second hab hs equal refines R inside outside,retained]
  simp only [same_sq,mean]
  ring

theorem retained_100_of_500 : retained 50 500 400 = 569 / 2565 := by
  norm_num [retained,reserveSecond,rate]


/-- Forget the distinction between piles in H, keeping all other names. -/
def record (f : Fin n → A) (H : Finset A) (x : Fin n) : Option A :=
  if f x ∈ H then none else some (f x)

lemma peers_eq (c : Fin n → B) (x : Fin n) :
    peers c x = #{y | c y = c x} - 1 := by
  unfold peers
  rw [filter_erase,card_erase_of_mem (by simp)]
  simp_rw [eq_comm (a := c x)]

/-- Each hidden pile contributes its whole size to the reserve. Thus the
formula works for any choice of the visible piles and any layout. -/
theorem merge (hab : a ≠ b) (hs : 1 < s) (uniform : ∀ i, #{x | f x = i} = s) (H : Finset A) :
    (avg fun σ : Perm (Fin n) => (predict s (record f H ∘ σ) a b - rate s n)^2) /
      (avg fun σ : Perm (Fin n) => (same f (σ a) (σ b) - rate s n)^2) =
        retained s n (H.card * s) := by
  let R := univ.filter fun x => f x ∈ H
  have size : R.card = H.card * s := by
    rw [card_eq_sum_card_fiberwise (s := R) (f := f) (t := H) (fun _ h => (mem_filter.mp h).2)]
    have e (i) (hi : i ∈ H) : R.filter (fun x => f x = i) = univ.filter fun x => f x = i := by
      ext; simp [R]; grind
    rw [sum_congr rfl fun i hi => by rw [e i hi,uniform], sum_const,smul_eq_mul]
  rw [← size]
  apply reserve_fraction hab hs (fun x => by rw [peers_eq,uniform])
    (fun x y h => by simp only [record,h]) R
  · intro x hx
    rw [peers_eq]
    have mem := (mem_filter.mp hx).2
    simp [R,record,mem]
  · intro x hx
    have mem : f x ∉ H := by simpa [R] using hx
    rw [peers_eq,← uniform (f x)]
    congr 2
    ext y
    simp [record,mem]
    grind

end Shufflemath.HumanTime.PairProjection
