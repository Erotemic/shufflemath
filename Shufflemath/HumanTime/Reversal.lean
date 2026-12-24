module

public import Shufflemath.HumanTime.Passes

@[expose] public section

/-!
# Riffle errors cancel under reversal

To first order in `2⁻ʳ` the law of `r` passes depends on the number of descents only.
Turning a slice of the pile around turns its descents into ascents.  So if a pile is as
likely as the same pile with its slices turned, the first-order errors cancel except at
the neighbours that are not turned: `turn_near`, with the bound `turnedTV`.
-/

namespace Shufflemath.HumanTime

open Function Equiv FiniteDeck

variable {s : ℕ}

/-- Neighbours `i`, `i + 1` that `ρ` leaves neighbours, in the other order. -/
def turned (ρ : Perm (Fin s)) : Finset ℕ :=
  (Finset.range (s - 1)).filter fun i =>
    ∃ h : i + 1 < s, (ρ ⟨i, by omega⟩ : ℕ) = ρ ⟨i + 1, h⟩ + 1

/-- Where the pair at `i` goes. -/
def turnedTo (ρ : Perm (Fin s)) (i : ℕ) : ℕ := if h : i + 1 < s then ρ ⟨i + 1, h⟩ else 0

lemma descentCount_eq (p : Perm (Fin s)) :
    descentCount s p = ∑ i ∈ Finset.range (s - 1), descentMask s p i := rfl

lemma turned_spec {ρ : Perm (Fin s)} (hρ : Involutive ρ) {i : ℕ} (hi : i ∈ turned ρ) :
    turnedTo ρ i ∈ turned ρ ∧ turnedTo ρ (turnedTo ρ i) = i ∧
      ∀ p : Perm (Fin s), descentMask s (p * ρ) i + descentMask s p (turnedTo ρ i) = 1 := by
  obtain ⟨-, h, e⟩ := Finset.mem_filter.mp hi
  have lt := (ρ ⟨i, by omega⟩).isLt
  have t : turnedTo ρ i = ρ ⟨i + 1, h⟩ := dite_eq_left h
  have h' : turnedTo ρ i + 1 < s := by omega
  have a : (⟨turnedTo ρ i, by omega⟩ : Fin s) = ρ ⟨i + 1, h⟩ := Fin.ext t
  have b : (⟨turnedTo ρ i + 1, h'⟩ : Fin s) = ρ ⟨i, by omega⟩ := Fin.ext (by simp; omega)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h', ?_⟩, ?_, fun p => ?_⟩
  · rw [a, b, hρ, hρ]
  · rw [turnedTo, dite_eq_left h', b, hρ]
  · have ne : (p (ρ ⟨i, by omega⟩) : ℕ) ≠ p (ρ ⟨i + 1, h⟩) := fun c => by
      have := ρ.injective (p.injective (Fin.ext c)); simp at this
    simp only [descentMask, dite_eq_left h, dite_eq_left h', a, b, Perm.mul_apply]
    rcases lt_or_gt_of_ne ne with l | l <;> simp [l, l.not_gt]

/-- Descents before and after turning, up to the neighbours not turned. -/
lemma descents_turned {ρ : Perm (Fin s)} (hρ : Involutive ρ) (p : Perm (Fin s)) :
    (turned ρ).card ≤ descentCount s p + descentCount s (p * ρ) ∧
      descentCount s p + descentCount s (p * ρ) + (turned ρ).card ≤ 2 * (s - 1) := by
  have flips : ∑ i ∈ turned ρ, descentMask s (p * ρ) i + ∑ i ∈ turned ρ, descentMask s p i =
      (turned ρ).card := by
    have : ∑ i ∈ turned ρ, descentMask s p i = ∑ i ∈ turned ρ, descentMask s p (turnedTo ρ i) :=
      Finset.sum_nbij' (turnedTo ρ) (turnedTo ρ) (fun i hi => (turned_spec hρ hi).1)
        (fun i hi => (turned_spec hρ hi).1) (fun i hi => (turned_spec hρ hi).2.1)
        (fun i hi => (turned_spec hρ hi).2.1) fun i hi => by rw [(turned_spec hρ hi).2.1]
    rw [this, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i hi => (turned_spec hρ hi).2.2 p]
    simp
  have sub : turned ρ ⊆ Finset.range (s - 1) := Finset.filter_subset _ _
  have cut := fun q : Perm (Fin s) => Finset.sum_sdiff (f := descentMask s q) sub
  have off : ∀ q : Perm (Fin s), ∑ i ∈ Finset.range (s - 1) \ turned ρ, descentMask s q i ≤
      (Finset.range (s - 1) \ turned ρ).card := fun q => by
    simpa using Finset.sum_le_card_nsmul _ _ 1 fun i _ => descentMask_le_one s q i
  have card := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_range] at card
  have a := cut p; have b := cut (p * ρ); have c := off p; have d := off (p * ρ)
  rw [descentCount_eq, descentCount_eq]
  omega

/-! ### The law of `r` passes to first order -/

/-- `2 aˢ` times the likelihood ratio at `d` descents, less its first two orders. -/
def secondOrder (s a d : ℕ) : ℤ :=
  2 * (s.factorial * labelFiberNum s a d : ℕ) - 2 * (a ^ s : ℕ) -
    (a ^ (s - 1) * s : ℕ) * ((s : ℤ) - 1 - 2 * d)

/-- Distance from uniform after `r` passes when all but `j` neighbours can be turned. -/
def turnedTV (s j r : ℕ) : ℚ :=
  (s * j : ℕ) / (4 * 2 ^ r : ℕ) +
    (let es := eulerianCounts s
     ∑ d ∈ Finset.range s, es.getD d 0 * (secondOrder s (2 ^ r) d).natAbs : ℕ) /
      (4 * (2 ^ r) ^ s * s.factorial : ℕ)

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

/-- The error of `r` passes, averaged over a turn. -/
theorem turn_near (hs : 0 < s) {j : ℕ} {ρ : Perm (Fin s)} (hρ : Involutive ρ)
    (hj : s - 1 ≤ (turned ρ).card + j) (r : ℕ) {g : Perm (Fin s) → ℝ} {w : ℝ} (hg : Within w g) :
    |(ex (powConv (singleRiffleLaw s) r) g - avg g) +
      (ex (powConv (singleRiffleLaw s) r) (fun q => g (ρ * q)) - avg g)| ≤
        2 * (w * (turnedTV s j r : ℚ)) := by
  set M : Perm (Fin s) → ℝ := fun q => Dist.mass (powConv (singleRiffleLaw s) r) q
  set T : Perm (Fin s) → ℝ := fun q =>
    |(secondOrder s (2 ^ r) (descentCount s q⁻¹) : ℝ)| / (2 * (2 ^ r) ^ s)
  have hw := hg.nonneg
  have fpos : (0 : ℝ) < s.factorial := by positivity
  have apos : (0 : ℝ) < 2 ^ r := by positivity
  have inv : ρ⁻¹ = ρ := inv_eq_of_mul_eq_one_left (Equiv.ext hρ)
  have move : ex (powConv (singleRiffleLaw s) r) (fun q => g (ρ * q)) = ∑ q, M (ρ * q) * g q := by
    rw [ex, ← Equiv.sum_comp (Equiv.mulLeft ρ)]
    refine Finset.sum_congr rfl fun q _ => ?_
    have : ρ * (ρ * q) = q := by rw [← mul_assoc]; nth_rw 1 [← inv]; simp
    simp [M, this]
  have total : ∑ q, M q = 1 := sum_mass _
  have total' : ∑ q, M (ρ * q) = 1 := (Equiv.sum_comp (Equiv.mulLeft ρ) M).trans total
  have card : (Fintype.card (Perm (Fin s)) : ℝ) = s.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have point : ∀ q, |M q + M (ρ * q) - 2 / s.factorial| ≤
      (s * j / 2 ^ r + T q + T (ρ * q)) / s.factorial := fun q => by
    have e : (ρ * q)⁻¹ = q⁻¹ * ρ := by rw [mul_inv_rev, inv]
    have two := descents_turned hρ q⁻¹
    have lin : |(s : ℝ) - 1 - (descentCount s q⁻¹ + descentCount s (q⁻¹ * ρ))| ≤ j := by
      have a : s ≤ descentCount s q⁻¹ + descentCount s (q⁻¹ * ρ) + j + 1 := by omega
      have b : descentCount s q⁻¹ + descentCount s (q⁻¹ * ρ) + 1 ≤ s + j := by omega
      have a' : (s : ℝ) ≤ descentCount s q⁻¹ + descentCount s (q⁻¹ * ρ) + j + 1 := by
        exact_mod_cast a
      have b' : (descentCount s q⁻¹ + descentCount s (q⁻¹ * ρ) + 1 : ℝ) ≤ s + j := by
        exact_mod_cast b
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have split : M q + M (ρ * q) - 2 / s.factorial =
        (s / 2 ^ r * ((s : ℝ) - 1 - (descentCount s q⁻¹ + descentCount s (q⁻¹ * ρ))) +
          secondOrder s (2 ^ r) (descentCount s q⁻¹) / (2 * (2 ^ r) ^ s) +
          secondOrder s (2 ^ r) (descentCount s (q⁻¹ * ρ)) / (2 * (2 ^ r) ^ s)) /
            s.factorial := by
      simp only [M, mass_passes hs, e]; ring
    rw [split, abs_div, abs_of_pos fpos]
    refine div_le_div_of_nonneg_right ?_ fpos.le
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ (s : ℝ) / 2 ^ r * j := mul_le_mul_of_nonneg_left lin (by positivity)
        _ = _ := by ring
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 ^ r) ^ s)]
    · simp only [T, e]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 ^ r) ^ s)]
  have sumT : (∑ q, T q) / s.factorial = 2 * ((turnedTV s j r : ℚ) : ℝ) - s * j / (2 * 2 ^ r) := by
    have count := sum_fiber_constant_rat (descentCountF s hs) fun d : Fin s =>
      ((secondOrder s (2 ^ r) d).natAbs : ℚ)
    have flip : ∑ q, T q = ∑ q : Perm (Fin s),
        (((secondOrder s (2 ^ r) (descentCountF s hs q)).natAbs : ℚ) : ℝ) / (2 * (2 ^ r) ^ s) := by
      rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin s)))]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [T, descentCountF, Nat.cast_natAbs]
    have euler : ∑ d : Fin s, (Fintype.card {q // descentCountF s hs q = d} : ℚ) *
        ((secondOrder s (2 ^ r) d).natAbs : ℚ) = ((∑ d ∈ Finset.range s,
          (eulerianCounts s).getD d 0 * (secondOrder s (2 ^ r) d).natAbs : ℕ) : ℚ) := by
      rw [Finset.sum_range]
      push_cast
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 2
      refine Eq.trans ?_ (countDesc_eq_semanticDescentCount s hs d).symm
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun q => by simp [descentCountF, Fin.ext_iff])
    rw [flip, ← Finset.sum_div, ← Rat.cast_sum, count, euler, turnedTV]
    push_cast
    field_simp
    ring
  have sumT' : ∑ q, T (ρ * q) = ∑ q, T q := Equiv.sum_comp (Equiv.mulLeft ρ) T
  obtain ⟨lo, hg⟩ := hg
  have center : (ex (powConv (singleRiffleLaw s) r) g - avg g) +
      (ex (powConv (singleRiffleLaw s) r) (fun q => g (ρ * q)) - avg g) =
      ∑ q, (M q + M (ρ * q) - 2 / s.factorial) * (g q - (lo + w / 2)) := by
    have z : ∑ q : Perm (Fin s), (M q + M (ρ * q) - 2 / s.factorial) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, total, total', Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, card]
      field_simp; norm_num
    simp only [mul_sub _ (g _)]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, z, zero_mul, sub_zero, move, ex, avg, card]
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [center]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ q, (s * j / 2 ^ r + T q + T (ρ * q)) / s.factorial * (w / 2) :=
        Finset.sum_le_sum fun q _ => by
          rw [abs_mul]
          exact mul_le_mul (point q)
            (abs_le.mpr ⟨by linarith [(hg q).1], by linarith [(hg q).2]⟩) (abs_nonneg _)
            (by positivity)
    _ = (s * j / 2 ^ r + 2 * ((∑ q, T q) / s.factorial)) * (w / 2) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
          sumT', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card]
        field_simp
        ring
    _ = _ := by rw [sumT]; field_simp; ring

/-! ### Turning the slices of a pile -/

/-- Turn the first `t` cards around, and the others too if `both`. -/
def turnFun (both : Bool) (t : ℕ) (ht : t ≤ s) (i : Fin s) : Fin s :=
  if h : (i : ℕ) < t then ⟨t - 1 - i, by omega⟩
  else if both then ⟨s + t - 1 - i, by omega⟩ else i

lemma turnFun_val (both : Bool) (t : ℕ) (ht : t ≤ s) (i : Fin s) : (turnFun both t ht i : ℕ) =
    if (i : ℕ) < t then t - 1 - i else if both then s + t - 1 - i else i := by
  unfold turnFun; split_ifs <;> rfl

lemma turnFun_involutive (both : Bool) (t : ℕ) (ht : t ≤ s) :
    Involutive (turnFun both t ht) := fun i => by
  ext
  have := i.isLt
  cases both <;> simp only [turnFun_val, ite_true, Bool.false_eq_true, ite_false] <;>
    split_ifs <;> omega

def turn (both : Bool) (t : ℕ) (ht : t ≤ s) : Perm (Fin s) := (turnFun_involutive both t ht).toPerm

lemma turned_both {t : ℕ} (ht : t ≤ s) : s - 1 ≤ (turned (turn true t ht)).card + 1 := by
  have : Finset.range (s - 1) \ {t - 1} ⊆ turned (turn true t ht) := fun i hi => by
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, by omega, ?_⟩
    simp only [turn, Involutive.coe_toPerm, turnFun_val, ite_true]
    split_ifs <;> omega
  have a := Finset.card_le_card this
  have b := Finset.le_card_sdiff {t - 1} (Finset.range (s - 1))
  simp at b
  omega

lemma turned_top {t : ℕ} (ht : t ≤ s) : s - 1 ≤ (turned (turn false t ht)).card + (s - t) := by
  have : Finset.range (t - 1) ⊆ turned (turn false t ht) := fun i hi => by
    simp only [Finset.mem_range] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
    simp only [turn, Involutive.coe_toPerm, turnFun_val, Bool.false_eq_true, ite_false]
    split_ifs <;> omega
  have a := Finset.card_le_card this
  simp at a
  omega

end Shufflemath.HumanTime
