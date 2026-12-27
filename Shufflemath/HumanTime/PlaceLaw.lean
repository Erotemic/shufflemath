module

public import Shufflemath.HumanTime.PairRow
public import Shufflemath.HumanTime.RiffleNorm
public import Shufflemath.HumanTime.ByDegree

@[expose] public section

/-!
# The law of places, in whole numbers

`law` moves weights on places (or on pairs of places) through the phases of a plan.  Here the weights are kept as digits of one large number, in
units of `2 ^ -K`, and rounded down after every pass.  `Good` says how far they are off in total: every pass adds at most one unit for each
place (`Good.pass`), and shuffles do not enlarge the error.
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

variable {N s M K : ℕ} {X : Type*} [Fintype X] [MulAction (Perm (Fin N)) X] (ι : Perm (Fin s) →* Perm (Fin N)) (t : Perm (Fin N))

/-- One riffle. -/
noncomputable def onePass (u : X → ℝ) (z : X) : ℝ := avg fun p => dens s 1 p * u ((ι p)⁻¹ • z)

omit [Fintype X] in
/-- `r` passes are one pass, `r` times. -/
lemma dens_passes (r : ℕ) (u : X → ℝ) (z : X) : (avg fun p => dens s r p * u ((ι p)⁻¹ • z)) = (onePass ι)^[r] u z := by
  induction r generalizing u z with
  | zero =>
    rw [← ex_dens s 0 fun p => u ((ι p)⁻¹ • z)]
    refine (ex_pointMass _ _).trans ?_
    rw [show (Equiv.refl (Fin s) : Perm (Fin s)) = 1 from rfl, map_one, inv_one, one_smul]; rfl
  | succ r ih =>
    rw [← ex_dens s (r + 1) fun p => u ((ι p)⁻¹ • z), show powConv (singleRiffleLaw s) (r + 1) = conv (powConv (singleRiffleLaw s) r) (singleRiffleLaw s) from rfl,
      ex_conv, ex_dens, Function.iterate_succ_apply, ← ih]
    refine congrArg avg (funext fun p => ?_)
    congr 1
    have one : ∀ g, ex (singleRiffleLaw s) g = avg fun q => dens s 1 q * g q := fun g => by
      rw [← ex_dens, show powConv (singleRiffleLaw s) 1 = conv (Dist.pointMass (Equiv.refl _)) (singleRiffleLaw s) from rfl, ex_conv, ex_pointMass]
      exact congrArg _ (funext fun q => congrArg g (one_mul q).symm)
    rw [one, onePass]
    exact congrArg avg (funext fun q => by rw [map_mul, mul_inv_rev, mul_smul])

/-- The phases, pass by pass. -/
lemma law_cons (r : ℕ) (l : List ℕ) (u : X → ℝ) :
    law ι t (dens s) (r :: l) u = law ι t (dens s) l ((onePass ι)^[r] fun z => u (t⁻¹ • z)) := by
  rw [law]; congr 1; funext z
  rw [← dens_passes]
  exact congrArg avg (funext fun p => by rw [mul_inv_rev, mul_smul])

omit [Fintype X] in
/-- One pass, by coins. -/
lemma onePass_coins (hs : 0 < s) (u : X → ℝ) (z : X) :
    onePass ι u z = (∑ ℓ : Fin s → Fin 2, u ((ι (Tuple.standardize ℓ))⁻¹ • z)) / 2 ^ s := by
  rw [onePass, avg_labels 1 hs fun p => u ((ι p)⁻¹ • z)]; simp

variable (K) in
/-- Weights `d`, in units of `2 ^ -K`, are off by at most `ε` in total. -/
def Good (d : X → ℕ) (u : X → ℝ) (ε : ℝ) : Prop := ∑ z, |u z - d z / 2 ^ K| ≤ ε ∧ ∑ z, d z ≤ 2 ^ K

/-- Ways to come to `z`. -/
noncomputable def comes (hs : 0 < s) (d : X → ℕ) (z : X) : ℕ := ∑ ℓ : Fin s → Fin 2, d ((ι (Tuple.standardize ℓ))⁻¹ • z)

lemma sum_comes (hs : 0 < s) (d : X → ℕ) : ∑ z, comes ι hs d z = 2 ^ s * ∑ z, d z := by
  simp only [comes]
  rw [sum_comm]
  have : ∀ q : Perm (Fin N), ∑ z, d (q • z) = ∑ z, d z := fun q => Equiv.sum_comp (MulAction.toPerm q) d
  simp [this]

variable {ι t}

lemma Good.pass (hs : 0 < s) {d : X → ℕ} {u : X → ℝ} {ε : ℝ} (h : Good K d u ε) :
    Good K (fun z => comes ι hs d z / 2 ^ s) (onePass ι u) (ε + Fintype.card X / 2 ^ K) := by
  have p2 : (0 : ℝ) < 2 ^ s := by positivity
  have pK : (0 : ℝ) < 2 ^ K := by positivity
  constructor
  · have each : ∀ z, |onePass ι u z - ((comes ι hs d z / 2 ^ s : ℕ) : ℝ) / 2 ^ K| ≤
        (∑ ℓ : Fin s → Fin 2, |u ((ι (Tuple.standardize ℓ))⁻¹ • z) - d ((ι (Tuple.standardize ℓ))⁻¹ • z) / 2 ^ K|) / 2 ^ s + 1 / 2 ^ K := fun z => by
      have a : |onePass ι u z - (comes ι hs d z : ℝ) / 2 ^ s / 2 ^ K| ≤
          (∑ ℓ : Fin s → Fin 2, |u ((ι (Tuple.standardize ℓ))⁻¹ • z) - d ((ι (Tuple.standardize ℓ))⁻¹ • z) / 2 ^ K|) / 2 ^ s := by
        rw [onePass_coins ι hs, comes, div_right_comm, ← sub_div, abs_div, abs_of_pos p2]
        push_cast
        rw [sum_div, ← sum_sub_distrib]
        exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) p2.le
      have b : |(comes ι hs d z : ℝ) / 2 ^ s / 2 ^ K - ((comes ι hs d z / 2 ^ s : ℕ) : ℝ) / 2 ^ K| ≤ 1 / 2 ^ K := by
        rw [← sub_div, abs_div, abs_of_pos pK]
        refine div_le_div_of_nonneg_right ?_ pK.le
        have lo := Nat.div_mul_le_self (comes ι hs d z) (2 ^ s)
        have hi := Nat.lt_div_mul_add (a := comes ι hs d z) (b := 2 ^ s) (by positivity)
        have lo' : ((comes ι hs d z / 2 ^ s : ℕ) : ℝ) * 2 ^ s ≤ comes ι hs d z := by exact_mod_cast lo
        have hi' : (comes ι hs d z : ℝ) < ((comes ι hs d z / 2 ^ s : ℕ) : ℝ) * 2 ^ s + 2 ^ s := by exact_mod_cast hi
        rw [abs_le]
        constructor
        · have := (le_div_iff₀ p2).mpr lo'; linarith
        · have := (div_le_iff₀ p2).mpr (show (comes ι hs d z : ℝ) ≤ (((comes ι hs d z / 2 ^ s : ℕ) : ℝ) + 1) * 2 ^ s by linarith)
          linarith
      exact (abs_sub_le _ _ _).trans (add_le_add a b)
    refine (sum_le_sum fun z _ => each z).trans ?_
    rw [sum_add_distrib, ← sum_div, sum_comm]
    have : ∀ q : Perm (Fin N), ∑ z, |u (q • z) - d (q • z) / 2 ^ K| = ∑ z, |u z - d z / 2 ^ K| := fun q =>
      Equiv.sum_comp (MulAction.toPerm q) fun z => |u z - d z / 2 ^ K|
    simp only [this, sum_const, card_univ, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_div_cancel_left₀ _ p2.ne', mul_one_div]
    linarith [h.1]
  · refine le_trans ?_ h.2
    have a := sum_comes ι hs d
    refine Nat.le_of_mul_le_mul_left (?_ : 2 ^ s * _ ≤ 2 ^ s * _) (by positivity)
    rw [← a, mul_sum]
    exact sum_le_sum fun z _ => Nat.mul_div_le _ _

lemma Good.move {d : X → ℕ} {u : X → ℝ} {ε : ℝ} (h : Good K d u ε) (q : Perm (Fin N)) :
    Good K (fun z => d (q • z)) (fun z => u (q • z)) ε :=
  ⟨(Equiv.sum_comp (MulAction.toPerm q) fun z => |u z - d z / 2 ^ K|).trans_le h.1, (Equiv.sum_comp (MulAction.toPerm q) d).trans_le h.2⟩

/-! ### Packed -/

/-- The digit of `G` for the index `i`, rounded down. -/
def floorDigit (s W G i : ℕ) : ℕ := G / W ^ i % W / 2 ^ s

variable (e : X ≃ Fin M)

/-- One pass costs one product for each place: `row z` packs where `z` goes. -/
lemma digit_pass (hs : 0 < s) {W : ℕ} (hW : 2 ^ (s + K) < W) {d : X → ℕ} (hd : ∑ z, d z ≤ 2 ^ K) {row : X → ℕ}
    (hrow : ∀ z, row z = ∑ ℓ : Fin s → Fin 2, W ^ (e (ι (Tuple.standardize ℓ) • z) : ℕ)) (z : X) :
    floorDigit s W (∑ z, d z * row z) (e z) = comes ι hs d z / 2 ^ s := by
  let v : ℕ → ℕ := fun i => if h : i < M then comes ι hs d (e.symm ⟨i, h⟩) else 0
  have eq : ∑ z, d z * row z = pack W v M := by
    rw [pack, ← Fin.sum_univ_eq_sum_range (fun i => v i * W ^ i) M, ← Equiv.sum_comp e]
    have ve : ∀ z, v (e z) = comes ι hs d z := fun z => by simp [v]
    simp only [ve, comes, sum_mul, hrow, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [← Equiv.sum_comp (MulAction.toPerm (ι (Tuple.standardize ℓ))) fun z => d ((ι (Tuple.standardize ℓ))⁻¹ • z) * W ^ (e z : ℕ)]
    exact sum_congr rfl fun z _ => by simp only [MulAction.toPerm_apply, inv_smul_smul]
  have small : ∀ i, v i < W := fun i => by
    simp only [v]
    split_ifs with h
    · refine lt_of_le_of_lt ?_ hW
      refine (single_le_sum (f := comes ι hs d) (fun _ _ => Nat.zero_le _) (mem_univ _)).trans ?_
      rw [sum_comes, pow_add]; exact Nat.mul_le_mul_left _ hd
    · exact (Nat.zero_le _).trans_lt hW
  rw [floorDigit, eq, pack_digit v small M _ (e z).isLt]
  simp [v]

/-- The start: all weight on one place. -/
lemma good_start [DecidableEq X] {W : ℕ} (hW : 2 ^ (s + K) < W) (z₀ : X) :
    Good K (fun z => floorDigit s W (2 ^ (s + K) * W ^ (e z₀ : ℕ)) (e z)) (Pi.single z₀ 1) 0 := by
  let v : ℕ → ℕ := fun i => if i = e z₀ then 2 ^ (s + K) else 0
  have W0 : 0 < W := (Nat.zero_le _).trans_lt hW
  have eq : 2 ^ (s + K) * W ^ (e z₀ : ℕ) = pack W v M := by simp [pack, v]
  have dig : ∀ z, floorDigit s W (2 ^ (s + K) * W ^ (e z₀ : ℕ)) (e z) = if z = z₀ then 2 ^ K else 0 := fun z => by
    rw [floorDigit, eq, pack_digit v (fun i => by simp only [v]; split_ifs <;> assumption) M _ (e z).isLt]
    simp only [v, ← Fin.ext_iff, e.apply_eq_iff_eq]
    split_ifs
    · rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
    · simp
  simp only [Good, dig]
  constructor
  · refine le_of_eq (sum_eq_zero fun z _ => ?_)
    by_cases h : z = z₀
    · subst h; simp
    · simp [h]
  · simp

/-- Rounding costs at most its total in the root of a sum of squares. -/
lemma squares_near {Y : Type*} [Fintype Y] {a b g : Y → ℝ} {ε h : ℝ} (h0 : 0 ≤ h) (hab : ∑ z, |a z - b z| ≤ ε) (hb : ∑ z, (b z - g z) ^ 2 ≤ h ^ 2) :
    ∑ z, (a z - g z) ^ 2 ≤ (h + ε) ^ 2 := by
  have ε0 : 0 ≤ ε := (sum_nonneg fun _ _ => abs_nonneg _).trans hab
  have sq : ∑ z, (a z - b z) ^ 2 ≤ ε ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hab 2)
    simp only [← sq_abs (a _ - b _)]
    exact sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  have cs := (le_abs_self _).trans (sum_mul_le (fun z => a z - b z) fun z => b z - g z)
  have cs' := cs.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨ε0, sq⟩) (Real.sqrt_le_iff.mpr ⟨h0, hb⟩) (Real.sqrt_nonneg _) ε0)
  have e : ∀ z, (a z - g z) ^ 2 = (a z - b z) ^ 2 + 2 * ((a z - b z) * (b z - g z)) + (b z - g z) ^ 2 := fun z => by ring
  simp only [e, sum_add_distrib, ← mul_sum]
  nlinarith

end Shufflemath.HumanTime
