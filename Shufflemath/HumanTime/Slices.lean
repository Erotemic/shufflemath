module

public import Shufflemath.FiniteDeck.EulerianTriangle
public import Shufflemath.HumanTime.Passes

@[expose] public section

/-!
# Riffle errors cancel inside a shuffled slice

To first order in `2⁻ʳ` the law of `r` passes depends only on which neighbours of the pile
change order.  If the pile is made of slices in uniform order, two neighbours of one slice are
as likely either way round, so only the junctions of slices count, and there only the average
over all pairs of cards, whose variance is small: `slices_near`, with the bound `slicedTV`.
-/

namespace Shufflemath.HumanTime

open Function Equiv FiniteDeck

/-! ### Averages -/

section Averages

variable {α β : Type*} [Fintype α] [Fintype β]

lemma avg_add (f g : α → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]

lemma avg_mul (c : ℝ) (f : α → ℝ) : avg (fun x => c * f x) = c * avg f := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_neg (f : α → ℝ) : avg (fun x => -f x) = -avg f := by simp [avg, neg_div]

lemma avg_fintype_sum (f : β → α → ℝ) : avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  simp only [avg]; rw [Finset.sum_comm, Finset.sum_div]

lemma avg_comm (f : α → β → ℝ) : avg (fun x => avg (f x)) = avg fun y => avg fun x => f x y := by
  simp only [avg, ← Finset.sum_div]; rw [Finset.sum_comm, div_right_comm]

lemma avg_equiv (e : α ≃ β) (f : β → ℝ) : avg (fun x => f (e x)) = avg f := by
  rw [avg, avg, Equiv.sum_comp e, Fintype.card_congr e]

lemma avg_le_avg {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma avg_same [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have : (Fintype.card α : ℝ) ≠ 0 := by simp
  simp [avg, mul_div_cancel_left₀ _ this]

lemma abs_avg_le (f : α → ℝ) : |avg f| ≤ avg fun x => |f x| := by
  rw [avg, abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card α)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- The mean size is at most the root of the mean square. -/
lemma avg_abs_le [Nonempty α] {f : α → ℝ} {v : ℝ} (hv : 0 < v) (h : avg (fun x => f x * f x) ≤ v ^ 2) :
    avg (fun x => |f x|) ≤ v := by
  have := avg_le_avg fun x => show 2 * v * |f x| ≤ f x * f x + v ^ 2 by
    nlinarith [sq_nonneg (|f x| - v), abs_mul_abs_self (f x)]
  rw [avg_mul, avg_add, avg_same] at this
  nlinarith

/-- If all values of `ev` in `K` are alike, each has the same chance. -/
lemma avg_eq_one_div {κ : Type*} [DecidableEq κ] [Nonempty α] (K : Finset κ) (ev : α → κ)
    (mem : ∀ x, ev x ∈ K) {k : κ} (move : ∀ k' ∈ K, ∃ e : α ≃ α, ∀ x, ev (e x) = k' ↔ ev x = k) :
    avg (fun x => if ev x = k then (1 : ℝ) else 0) = 1 / K.card := by
  have one : ∑ k' ∈ K, avg (fun x => if ev x = k' then (1 : ℝ) else 0) = 1 := by
    simp only [avg, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp [mem]
  have same : ∀ k' ∈ K, avg (fun x => if ev x = k' then (1 : ℝ) else 0) =
      avg fun x => if ev x = k then (1 : ℝ) else 0 := fun k' h => by
    obtain ⟨e, he⟩ := move k' h
    rw [← avg_equiv e]
    simp only [he]
  rw [Finset.sum_congr rfl same, Finset.sum_const, nsmul_eq_mul] at one
  exact eq_one_div_of_mul_eq_one_right one

end Averages

variable {s : ℕ}

/-! ### Which of two cards comes first -/

/-- `1` if `p` keeps `x` before `y`, else `-1`. -/
noncomputable def sg (p : Perm (Fin s)) (x y : Fin s) : ℝ := if p x < p y then 1 else -1

lemma sg_swap (p : Perm (Fin s)) {x y : Fin s} (h : x ≠ y) : sg p y x = -sg p x y := by
  have : p x ≠ p y := p.injective.ne h
  rcases lt_or_gt_of_ne this with l | l <;> simp [sg, l, l.not_gt]

lemma sg_self (p : Perm (Fin s)) (x y : Fin s) : sg p x y * sg p x y = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma avg_shift (r : Perm (Fin s)) (f : Perm (Fin s) → ℝ) : avg (fun p => f (p * r)) = avg f :=
  avg_equiv (Equiv.mulRight r) f

/-- Pairs without a common card are independent. -/
lemma corr_apart {x y u v : Fin s} (xy : x ≠ y) (xu : u ≠ x) (xv : v ≠ x) (yu : u ≠ y) (yv : v ≠ y) :
    avg (fun p : Perm (Fin s) => sg p x y * sg p u v) = 0 := by
  have := avg_shift (swap x y) fun p => sg p x y * sg p u v
  have e : ∀ p : Perm (Fin s), sg (p * swap x y) x y * sg (p * swap x y) u v =
      -(sg p x y * sg p u v) := fun p => by
    rw [← neg_mul, ← sg_swap p xy]
    simp [sg, swap_apply_of_ne_of_ne xu yu, swap_apply_of_ne_of_ne xv yv]
  simp only [e, avg_neg] at this
  linarith

/-- Two pairs with a common card have correlation one third. -/
lemma corr_common {x y z : Fin s} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    avg (fun p : Perm (Fin s) => sg p x y * sg p x z) = 1 / 3 := by
  have a := avg_shift (swap x y) fun p => sg p x y * sg p x z
  have b := avg_shift (swap x z) fun p => sg p x y * sg p x z
  have a' : ∀ p : Perm (Fin s), sg (p * swap x y) x y * sg (p * swap x y) x z =
      sg p y x * sg p y z := fun p => by simp [sg, swap_apply_of_ne_of_ne xz.symm yz.symm]
  have b' : ∀ p : Perm (Fin s), sg (p * swap x z) x y * sg (p * swap x z) x z =
      sg p z y * sg p z x := fun p => by simp [sg, swap_apply_of_ne_of_ne xy.symm yz]
  simp only [a'] at a
  simp only [b'] at b
  have sum : ∀ p : Perm (Fin s), sg p x y * sg p x z + sg p y x * sg p y z +
      sg p z y * sg p z x = 1 := fun p => by
    have h1 := p.injective.ne xy; have h2 := p.injective.ne xz; have h3 := p.injective.ne yz
    simp only [sg]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have total := avg_same (α := Perm (Fin s)) (1 : ℝ)
  rw [← funext sum, avg_add, avg_add, a, b] at total
  linarith

/-! ### The law of `r` passes to first order -/

/-- `2 aˢ` times the likelihood ratio at `d` descents, less its first two orders. -/
def secondOrder (s a d : ℕ) : ℤ :=
  2 * (s.factorial * labelFiberNum s a d : ℕ) - 2 * (a ^ s : ℕ) -
    (a ^ (s - 1) * s : ℕ) * ((s : ℤ) - 1 - 2 * d)

/-- Distance from uniform after `r` passes over slices whose junctions have deviation `v`. -/
def slicedTV (s : ℕ) (v : ℚ) (r : ℕ) : ℚ :=
  s * v / (4 * 2 ^ r) +
    (let es := eulerianCounts s
     ∑ d ∈ Finset.range s, es.getD d 0 * (secondOrder s (2 ^ r) d).natAbs : ℕ) /
      (4 * (2 ^ r) ^ s * s.factorial : ℕ)

/-- Neighbours kept in order, less neighbours that change order. -/
noncomputable def kept (p : Perm (Fin s)) : ℝ :=
  ∑ i : Fin (s - 1), sg p ⟨i, by omega⟩ ⟨i + 1, by omega⟩

lemma kept_eq (hs : 0 < s) (p : Perm (Fin s)) : kept p = s - 1 - 2 * descentCount s p := by
  have e : (descentCount s p : ℝ) = ∑ i : Fin (s - 1), (descentMask s p i : ℝ) := by
    rw [show descentCount s p = ∑ i ∈ Finset.range (s - 1), descentMask s p i from rfl,
      Finset.sum_range]
    push_cast; rfl
  have c : ((s : ℝ) - 1) = ∑ _i : Fin (s - 1), (1 : ℝ) := by
    simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hs.ne')]
  rw [e, c, Finset.mul_sum, ← Finset.sum_sub_distrib, kept]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (i : ℕ) + 1 < s := by omega
  have ne : p ⟨i, by omega⟩ ≠ p ⟨i + 1, h⟩ := p.injective.ne (by simp)
  rcases lt_or_gt_of_ne ne with l | l
  · have l' : (p ⟨i, by omega⟩ : ℕ) < p ⟨i + 1, h⟩ := l
    simp [sg, descentMask, h, l, l'.not_gt]
  · have l' : (p ⟨i + 1, h⟩ : ℕ) < p ⟨i, by omega⟩ := l
    simp [sg, descentMask, h, l', l.not_gt]; norm_num

lemma mass_passes (hs : 0 < s) (r : ℕ) (q : Perm (Fin s)) :
    (Dist.mass (powConv (singleRiffleLaw s) r) q : ℝ) = (1 +
      s / 2 ^ r * ((s - 1) / 2 - descentCount s q⁻¹) +
      secondOrder s (2 ^ r) (descentCount s q⁻¹) / (2 * (2 ^ r) ^ s)) / s.factorial := by
  rw [powConv_singleRiffleLaw_eq_gsrPermutationLaw s hs r, gsrPermutationLaw_mass]
  rw [show q.symm = q⁻¹ from rfl]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have f : ((t + 1).factorial : ℝ) ≠ 0 := by positivity
  have a : (2 : ℝ) ^ r ≠ 0 := by positivity
  rw [secondOrder, labelFiberNum]
  push_cast
  field_simp
  ring

/-- `kept`, averaged over the reorderings in `W`. -/
noncomputable def keptOver (W : Subgroup (Perm (Fin s))) (p : Perm (Fin s)) : ℝ :=
  letI := Fintype.ofFinite W
  avg fun w : W => kept (p * (w : Perm (Fin s)))

/-- The part of second order. -/
noncomputable def rest (s r : ℕ) (p : Perm (Fin s)) : ℝ :=
  secondOrder s (2 ^ r) (descentCount s p) / (2 * (2 ^ r) ^ s)

lemma avg_rest (hs : 0 < s) (v : ℚ) (r : ℕ) :
    avg (fun p : Perm (Fin s) => |rest s r p|) =
      2 * ((slicedTV s v r : ℚ) : ℝ) - s * v / (2 * 2 ^ r) := by
  have count := sum_fiber_constant_rat (descentCountF s hs) fun d : Fin s =>
    ((secondOrder s (2 ^ r) d).natAbs : ℚ)
  have flip : ∑ p : Perm (Fin s), |rest s r p| = ∑ q : Perm (Fin s),
      (((secondOrder s (2 ^ r) (descentCountF s hs q)).natAbs : ℚ) : ℝ) / (2 * (2 ^ r) ^ s) :=
    Finset.sum_congr rfl fun q _ => by
      rw [rest, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 ^ r) ^ s)]
      simp [descentCountF, Nat.cast_natAbs]
  have euler : ∑ d : Fin s, (Fintype.card {q // descentCountF s hs q = d} : ℚ) *
      ((secondOrder s (2 ^ r) d).natAbs : ℚ) = ((∑ d ∈ Finset.range s,
        (eulerianCounts s).getD d 0 * (secondOrder s (2 ^ r) d).natAbs : ℕ) : ℚ) := by
    rw [Finset.sum_range]
    push_cast
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 2
    refine Eq.trans ?_ (countDesc_eq_semanticDescentCount s hs d).symm
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun q => by simp [descentCountF, Fin.ext_iff])
  rw [avg, flip, ← Finset.sum_div, ← Rat.cast_sum, count, euler, slicedTV, Fintype.card_perm,
    Fintype.card_fin]
  push_cast
  field_simp
  ring

/-- The error of `r` passes, averaged over the reorderings in `W`. -/
theorem slices_near (hs : 0 < s) (W : Subgroup (Perm (Fin s))) [Fintype W] {v : ℚ} (hv : 0 < v)
    (var : avg (fun p => keptOver W p * keptOver W p) ≤ (v : ℝ) ^ 2) (r : ℕ)
    {g : Perm (Fin s) → ℝ} {w : ℝ} (hg : Within w g) :
    |avg fun x : W => ex (powConv (singleRiffleLaw s) r) (fun q => g ((x : Perm (Fin s)) * q)) - avg g| ≤
        w * (slicedTV s v r : ℚ) := by
  set b : Perm (Fin s) → ℝ := fun p =>
    s / (2 * 2 ^ r) * keptOver W p + avg fun x : W => rest s r (p * (x : Perm (Fin s)))
  have av : ∀ p, keptOver W p = avg fun x : W => kept (p * (x : Perm (Fin s))) := fun p => by
    unfold keptOver; congr!
  have main : ∀ h : Perm (Fin s) → ℝ,
      (avg fun x : W => ex (powConv (singleRiffleLaw s) r) (fun q => h ((x : Perm (Fin s)) * q)) - avg h) =
        avg fun q => b q⁻¹ * h q := fun h => by
    have one : ∀ x : W, ex (powConv (singleRiffleLaw s) r) (fun q => h ((x : Perm (Fin s)) * q)) - avg h =
        avg fun q => (s / (2 * 2 ^ r) * kept (q⁻¹ * (x : Perm (Fin s))) + rest s r (q⁻¹ * (x : Perm (Fin s)))) * h q := fun x => by
      rw [ex, ← Equiv.sum_comp (Equiv.mulLeft (x : Perm (Fin s))⁻¹), avg, avg, Finset.sum_div,
        Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Equiv.coe_mulLeft, mul_inv_cancel_left, mass_passes hs, mul_inv_rev, inv_inv, kept_eq hs,
        rest, Fintype.card_perm, Fintype.card_fin]
      ring
    simp only [one]
    rw [avg_comm]
    congr 1; funext q
    simp only [mul_comm _ (h q)]
    rw [avg_mul, avg_add, avg_mul, ← av]
  have zero : avg (fun q : Perm (Fin s) => b q⁻¹) = 0 := by
    have := main fun _ => 1
    have e1 : ex (powConv (singleRiffleLaw s) r) (fun _ => 1) = 1 := by simp [ex, sum_mass]
    simp only [mul_one, e1, avg_same, sub_self] at this
    exact this.symm
  obtain ⟨lo, hg⟩ := hg
  have center : avg (fun q => b q⁻¹ * g q) = avg fun q => b q⁻¹ * (g q - (lo + w / 2)) := by
    have : (fun q => b q⁻¹ * (g q - (lo + w / 2))) =
        fun q => b q⁻¹ * g q + -(lo + w / 2) * b q⁻¹ := funext fun q => by ring
    rw [this, avg_add, avg_mul, zero, mul_zero, add_zero]
  have hw : 0 ≤ w := by linarith [(hg 1).1, (hg 1).2]
  rw [main, center]
  refine (abs_avg_le _).trans ?_
  have size : avg (fun p => |b p|) ≤ 2 * ((slicedTV s v r : ℚ) : ℝ) := by
    have tri : ∀ p, |b p| ≤ s / (2 * 2 ^ r) * |keptOver W p| + avg fun x : W => |rest s r (p * (x : Perm (Fin s)))| :=
      fun p => (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_nonneg (by positivity)]) (abs_avg_le _))
    refine (avg_le_avg tri).trans ?_
    rw [avg_add, avg_mul, avg_comm]
    simp only [avg_shift _ fun p => |rest s r p|]
    rw [avg_same, avg_rest hs v]
    have := mul_le_mul_of_nonneg_left (avg_abs_le (by exact_mod_cast hv) var)
      (by positivity : (0 : ℝ) ≤ s / (2 * 2 ^ r))
    have e : (s : ℝ) / (2 * 2 ^ r) * v = s * v / (2 * 2 ^ r) := by ring
    linarith
  calc _ ≤ avg fun q : Perm (Fin s) => w / 2 * |b q⁻¹| := avg_le_avg fun q => by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [(hg q).1], by linarith [(hg q).2]⟩) (abs_nonneg _)
    _ = w / 2 * avg fun p => |b p| := by
        rw [avg_mul]
        exact congrArg (w / 2 * ·) (avg_equiv (Equiv.inv (Perm (Fin s))) fun p => |b p|)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left size (by linarith : 0 ≤ w / 2)]

/-! ### The variance at the junctions -/

section Variance

variable (W : Subgroup (Perm (Fin s))) [Fintype W]

/-- Two cards that `W` may swap count for nothing. -/
lemma avg_sg_eq_zero {x y : Fin s} (h : x ≠ y) (mem : swap x y ∈ W) (p : Perm (Fin s)) :
    avg (fun w : W => sg (p * (w : Perm (Fin s))) x y) = 0 := by
  have := avg_equiv (Equiv.mulRight (⟨swap x y, mem⟩ : W)) fun w : W => sg (p * (w : Perm (Fin s))) x y
  have e : ∀ w : W, sg (p * ((w * ⟨swap x y, mem⟩ : W) : Perm (Fin s))) x y = -sg (p * (w : Perm (Fin s))) x y :=
    fun w => by rw [← sg_swap _ h]; simp [sg]; congr
  simp only [Equiv.coe_mulRight, e, avg_neg] at this
  linarith

/-- The mean square of an average is an average of correlations. -/
lemma avg_sq (T : Perm (Fin s) → ℝ) :
    avg (fun p => (avg fun w : W => T (p * (w : Perm (Fin s)))) * avg fun w : W => T (p * (w : Perm (Fin s)))) =
      avg fun w : W => avg fun p => T p * T (p * (w : Perm (Fin s))) := by
  have a : ∀ p : Perm (Fin s), (avg fun w : W => T (p * (w : Perm (Fin s)))) * (avg fun w : W => T (p * (w : Perm (Fin s)))) =
      avg fun u : W => avg fun w : W => T (p * (u : Perm (Fin s))) * T (p * (w : Perm (Fin s))) := fun p => by
    simp only [avg_mul]
    rw [← avg_mul]
    congr 1; funext u; ring
  simp only [a]
  rw [avg_comm]
  have b : ∀ u : W, avg (fun p : Perm (Fin s) => avg fun w : W => T (p * (u : Perm (Fin s))) * T (p * (w : Perm (Fin s)))) =
      avg fun w : W => avg fun p => T p * T (p * (w : Perm (Fin s))) := fun u => by
    rw [avg_comm, ← avg_equiv (Equiv.mulLeft u)]
    congr 1; funext w
    have := avg_shift (u : Perm (Fin s)) fun p => T p * T (p * (w : Perm (Fin s)))
    simpa only [Equiv.coe_mulLeft, Subgroup.coe_mul, mul_assoc] using this
  simp only [b, avg_same]

end Variance

/-- Reorderings of the first `t` places and of the others. -/
def slices (s t : ℕ) : Subgroup (Perm (Fin s)) where
  carrier := {π | ∀ x, (π x : ℕ) < t ↔ (x : ℕ) < t}
  mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
  one_mem' := fun _ => Iff.rfl
  inv_mem' := fun {a} ha x => by
    have := ha (a⁻¹ x)
    rwa [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, iff_comm] at this

lemma swap_mem_slices {t : ℕ} {x y : Fin s} (h : (x : ℕ) < t ↔ (y : ℕ) < t) :
    swap x y ∈ slices s t := fun z => by
  by_cases zx : z = x
  · subst zx; rw [swap_apply_left]; exact h.symm
  by_cases zy : z = y
  · subst zy; rw [swap_apply_right]; exact h
  · rw [swap_apply_of_ne_of_ne zx zy]

lemma card_low {t : ℕ} (ht : t ≤ s) :
    (Finset.univ.filter fun x : Fin s => (x : ℕ) < t).card = t := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Fin.castLEquiv ht).symm, Fintype.card_fin]

/-- Reorderings of the first `t` places. -/
def topSlice (s t : ℕ) : Subgroup (Perm (Fin s)) where
  carrier := {π | ∀ x : Fin s, t ≤ x → π x = x}
  mul_mem' := fun {a b} ha hb x hx => by rw [Perm.mul_apply, hb x hx, ha x hx]
  one_mem' := fun _ _ => rfl
  inv_mem' := fun {a} ha x hx => by rw [Perm.inv_def, Equiv.symm_apply_eq, ha x hx]

lemma topSlice_le (s t : ℕ) : topSlice s t ≤ slices s t := fun π h x => by
  constructor <;> intro l <;> by_contra c
  · have := h x (by omega); rw [this] at l; omega
  · have := π.injective (h (π x) (by omega)); rw [this] at c; omega

section Chance

variable {W : Subgroup (Perm (Fin s))} [Fintype W] {t : ℕ}

lemma swap_iff (x k y : Fin s) : swap x k y = k ↔ y = x := by
  rw [Equiv.swap_apply_eq_iff, swap_apply_right]

lemma chance_low (ht : t ≤ s) (le : W ≤ slices s t) {x : Fin s} (hx : (x : ℕ) < t)
    (mem : ∀ y : Fin s, (y : ℕ) < t → swap x y ∈ W) :
    avg (fun w : W => if (w : Perm (Fin s)) x = x then (1 : ℝ) else 0) = 1 / t := by
  rw [avg_eq_one_div (Finset.univ.filter fun y : Fin s => (y : ℕ) < t)
    (fun w : W => (w : Perm (Fin s)) x) (fun w => by simpa using (le w.2 x).mpr hx), card_low ht]
  exact fun y hy => ⟨Equiv.mulLeft ⟨swap x y, mem y (by simpa using hy)⟩, fun w => swap_iff x y _⟩

lemma card_high (ht : t ≤ s) :
    (Finset.univ.filter fun x : Fin s => ¬ (x : ℕ) < t).card = s - t := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
    fun x : Fin s => (x : ℕ) < t
  rw [card_low ht, Finset.card_univ, Fintype.card_fin] at this
  omega

end Chance

/-- The correlation of a pair with its image. -/
lemma corr_image {x y u v : Fin s} (xy : x ≠ y) (uy : u ≠ y) (vx : v ≠ x) (uv : u ≠ v) :
    avg (fun p : Perm (Fin s) => sg p x y * sg p u v) =
      1 / 3 * ((if u = x then 1 else 0) + (if v = y then 1 else 0) +
        if (u, v) = (x, y) then 1 else 0) := by
  by_cases a : u = x <;> by_cases b : v = y
  · subst a b; simp only [sg_self, avg_same]; norm_num
  · subst a; rw [corr_common xy uv (Ne.symm b)]; simp [b]
  · subst b
    have e : ∀ p : Perm (Fin s), sg p x v * sg p u v = sg p v x * sg p v u := fun p => by
      rw [sg_swap p xy, sg_swap p uv]; ring
    simp only [e]
    rw [corr_common xy.symm uv.symm (Ne.symm a)]; simp [a]
  · rw [corr_apart xy a vx uy b]; simp [a, b]

/-- Variance of the one junction of two slices. -/
theorem slices_var {t : ℕ} (h0 : 0 < t) (ht : t < s) [Fintype (slices s t)] :
    avg (fun p => keptOver (slices s t) p * keptOver (slices s t) p) =
      ((s : ℝ) + 1) / (3 * t * (s - t)) := by
  set x : Fin s := ⟨t - 1, by omega⟩ with hx
  set y : Fin s := ⟨t, ht⟩ with hy
  have xt : (x : ℕ) < t := by simp [hx]; omega
  have yt : ¬ (y : ℕ) < t := by simp [hy]
  have xy : x ≠ y := fun c => yt (c ▸ xt)
  have only : ∀ p, keptOver (slices s t) p =
      avg fun w : slices s t => sg (p * (w : Perm (Fin s))) x y := fun p => by
    have : keptOver (slices s t) p =
        avg fun w : slices s t => kept (p * (w : Perm (Fin s))) := by unfold keptOver; congr!
    simp only [this, kept]
    rw [avg_fintype_sum, Finset.sum_eq_single ⟨t - 1, by omega⟩]
    · congr! 3; exact Fin.ext (by simp [hy]; omega)
    · intro i _ hi
      have : (i : ℕ) ≠ t - 1 := fun c => hi (Fin.ext c)
      exact avg_sg_eq_zero _ (by simp) (swap_mem_slices (by simp; omega)) p
    · simp
  simp only [only]
  rw [avg_sq (slices s t) fun p => sg p x y]
  have keep := fun (w : slices s t) (z : Fin s) => w.2 z
  have ne : ∀ {a b : Fin s}, (a : ℕ) < t → ¬ (b : ℕ) < t → a ≠ b := fun ha hb c => hb (c ▸ ha)
  have c : ∀ w : slices s t, avg (fun p : Perm (Fin s) => sg p x y *
      sg (p * (w : Perm (Fin s))) x y) = _ := fun w =>
    corr_image xy (ne ((keep w x).mpr xt) yt) (ne xt fun c => yt ((keep w y).mp c)).symm
      ((w : Perm (Fin s)).injective.ne xy)
  simp only [c]
  rw [avg_mul, avg_add, avg_add,
    chance_low ht.le le_rfl xt fun z hz => swap_mem_slices (iff_of_true xt hz)]
  have high : avg (fun w : slices s t => if (w : Perm (Fin s)) y = y then (1 : ℝ) else 0) =
      1 / (s - t : ℕ) := by
    rw [avg_eq_one_div (Finset.univ.filter fun z : Fin s => ¬ (z : ℕ) < t)
      (fun w : slices s t => (w : Perm (Fin s)) y)
      (fun w => by simpa using mt (keep w y).mp yt), card_high ht.le]
    exact fun z hz => ⟨Equiv.mulLeft ⟨swap y z, swap_mem_slices (iff_of_false yt (by simpa using hz))⟩,
      fun w => swap_iff y z _⟩
  have both : avg (fun w : slices s t =>
      if ((w : Perm (Fin s)) x, (w : Perm (Fin s)) y) = (x, y) then (1 : ℝ) else 0) =
      1 / (t * (s - t : ℕ) : ℕ) := by
    rw [avg_eq_one_div ((Finset.univ.filter fun z : Fin s => (z : ℕ) < t) ×ˢ
        Finset.univ.filter fun z : Fin s => ¬ (z : ℕ) < t)
      (fun w : slices s t => ((w : Perm (Fin s)) x, (w : Perm (Fin s)) y))
      (fun w => Finset.mem_product.mpr ⟨by simpa using (keep w x).mpr xt,
        by simpa using mt (keep w y).mp yt⟩), Finset.card_product, card_low ht.le, card_high ht.le]
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    let σ : slices s t := ⟨swap x a, swap_mem_slices (iff_of_true xt ha)⟩ *
      ⟨swap y b, swap_mem_slices (iff_of_false yt hb)⟩
    have σx : (σ : Perm (Fin s)) x = a := by
      change swap x a (swap y b x) = a
      rw [swap_apply_of_ne_of_ne xy (ne xt hb), swap_apply_left]
    have σy : (σ : Perm (Fin s)) y = b := by
      change swap x a (swap y b y) = b
      rw [swap_apply_left, swap_apply_of_ne_of_ne (ne xt hb).symm (ne ha hb).symm]
    refine ⟨Equiv.mulLeft σ, fun w => ?_⟩
    have e : ∀ z, ((σ * w : slices s t) : Perm (Fin s)) z =
      (σ : Perm (Fin s)) ((w : Perm (Fin s)) z) := fun _ => rfl
    simp only [Equiv.coe_mulLeft, e, Prod.mk.injEq]
    rw [← σx, ← σy, (σ : Perm (Fin s)).apply_eq_iff_eq, (σ : Perm (Fin s)).apply_eq_iff_eq]
  rw [high, both]
  push_cast [Nat.cast_sub ht.le]
  have t0 : (t : ℝ) ≠ 0 := by positivity
  have t1 : (s : ℝ) - t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne')
  field_simp
  ring

/-- Variance when only the first slice is shuffled and two cards follow it. -/
theorem topSlice_var {t : ℕ} (h0 : 0 < t) (hs : s = t + 2) [Fintype (topSlice s t)] :
    avg (fun p => keptOver (topSlice s t) p * keptOver (topSlice s t) p) =
      2 / 3 * (1 + 1 / (t : ℝ)) := by
  set x : Fin s := ⟨t - 1, by omega⟩ with hx
  set y : Fin s := ⟨t, by omega⟩ with hy
  set z : Fin s := ⟨t + 1, by omega⟩ with hz
  have xt : (x : ℕ) < t := by simp [hx, h0]
  have xy : x ≠ y := fun c => by have := congrArg Fin.val c; simp [hx, hy] at this; omega
  have xz : x ≠ z := fun c => by have := congrArg Fin.val c; simp [hx, hz] at this
  have yz : y ≠ z := fun c => by simpa [hy, hz] using congrArg Fin.val c
  have only : ∀ p, keptOver (topSlice s t) p = avg fun w : topSlice s t =>
      sg (p * (w : Perm (Fin s))) x y + sg (p * (w : Perm (Fin s))) y z := fun p => by
    have : keptOver (topSlice s t) p =
        avg fun w : topSlice s t => kept (p * (w : Perm (Fin s))) := by unfold keptOver; congr!
    simp only [this, kept]
    rw [avg_fintype_sum, avg_add, ← Finset.sum_subset (Finset.subset_univ
      {(⟨t - 1, by omega⟩ : Fin (s - 1)), ⟨t, by omega⟩}), Finset.sum_pair]
    · congr! 4; exact Fin.ext (by simp [hy]; omega)
    · intro c; have := congrArg Fin.val c; simp at this; omega
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hi
      refine avg_sg_eq_zero _ (by simp) (fun q hq => ?_) p
      exact swap_apply_of_ne_of_ne (fun c => by subst c; simp at hq; omega)
        fun c => by subst c; simp at hq; omega
  simp only [only]
  rw [avg_sq (topSlice s t) fun p => sg p x y + sg p y z]
  have c : ∀ w : topSlice s t, avg (fun p : Perm (Fin s) => (sg p x y + sg p y z) *
      (sg (p * (w : Perm (Fin s))) x y + sg (p * (w : Perm (Fin s))) y z)) =
      2 / 3 + 2 / 3 * if (w : Perm (Fin s)) x = x then 1 else 0 := fun w => by
    have wy : (w : Perm (Fin s)) y = y := w.2 y (by simp [hy])
    have wz : (w : Perm (Fin s)) z = z := w.2 z (by simp [hz])
    set u := (w : Perm (Fin s)) x with hu
    have uy : u ≠ y := by rw [← wy]; exact (w : Perm (Fin s)).injective.ne xy
    have uz : u ≠ z := by rw [← wz]; exact (w : Perm (Fin s)).injective.ne xz
    have e : ∀ p : Perm (Fin s), (sg p x y + sg p y z) *
        (sg (p * (w : Perm (Fin s))) x y + sg (p * (w : Perm (Fin s))) y z) =
        sg p x y * sg p u y + -(sg p y x * sg p y z) + (-(sg p y u * sg p y z) + 1) := fun p => by
      have e1 : sg (p * (w : Perm (Fin s))) x y = sg p u y := by simp [sg, wy, hu]
      have e2 : sg (p * (w : Perm (Fin s))) y z = sg p y z := by simp [sg, wy, wz]
      rw [e1, e2, sg_swap p xy, sg_swap p uy, ← sg_self p y z]; ring
    simp only [e]
    rw [avg_add, avg_add, avg_add, avg_neg, avg_neg, avg_same, corr_common xy.symm yz xz,
      corr_common uy.symm yz uz, corr_image xy uy xy.symm uy]
    by_cases a : u = x <;> simp [a] <;> norm_num
  simp only [c]
  rw [avg_add, avg_same, avg_mul, chance_low (by omega) (topSlice_le s t) xt fun q hq r hr =>
    swap_apply_of_ne_of_ne (fun c => by subst c; omega) fun c => by subst c; omega]
  ring

end Shufflemath.HumanTime
