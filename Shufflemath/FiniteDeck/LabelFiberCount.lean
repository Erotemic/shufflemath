module

public import Shufflemath.FiniteDeck.FixedPairExchange
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# Bayer-Diaconis admissible label-sequence count (E.2)

The admissible label sequences for a required-increase mask `e : Nat → Nat`
(weakly increasing labels with the required adjacent jumps) form an exact
count — the `E.2` capstone of the exact Bayer-Diaconis GSR arc.

The count is `choose (a + n - 1 - d) n` where `d = totalIncreases n e`
(the sum of the required jumps up to position `n - 1`), provided `0 < a` and
`0 < n`.  Otherwise (`d >= a`) the fiber is empty and the formula reads zero
via `Nat.choose_eq_zero_of_lt`.

The proof is the "z-shift" bijection with the `n`-element subsets of
`Fin (a + n - 1 - d)`.  The forward map uses `z(i) = b(i).val + (i - c(i))`
where `c(i) = prefixIncreases e i`; the complementary prefix `h(i) = i - c(i)` satisfies
`h(i+1) = h(i) + 1 - e(i)`, so `z(i+1) >= z(i) + 1` for free.  The inverse
reads `b(i).val = z(i).val - i.val + c(i)`.
-/

/-- The cumulative required-increase count up to position `i`. -/
def prefixIncreases (e : Nat → Nat) (i : Nat) : Nat := ∑ j ∈ Finset.range i, e j

theorem prefixIncreases_zero (e : Nat → Nat) : prefixIncreases e 0 = 0 := by simp [prefixIncreases]

theorem prefixIncreases_succ (e : Nat → Nat) (i : Nat) : prefixIncreases e (i + 1) = prefixIncreases e i + e i := by
  simp [prefixIncreases, Finset.sum_range_succ]

theorem prefixIncreases_mono (e : Nat → Nat) {i j : Nat} (h : i ≤ j) : prefixIncreases e i ≤ prefixIncreases e j := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun x _ _ => Nat.zero_le _)

theorem prefixIncreases_le (e : Nat → Nat) (he : ∀ j, e j ≤ 1) (i : Nat) : prefixIncreases e i ≤ i := by
  induction i with
  | zero => simp [prefixIncreases]
  | succ k ih =>
    rw [prefixIncreases_succ]
    exact Nat.add_le_add ih (he k)

/-- The admissible label sequences: weakly increasing labels with the required
adjacent jumps. -/
def AdmissibleSeq (n a : Nat) (e : Nat → Nat) : Type :=
  {b : Fin n → Fin a // (∀ i j, i < j → (b i).val ≤ (b j).val) ∧
    (∀ i : Nat, ∀ hi : i < n, ∀ hi1 : i + 1 < n,
      (b ⟨i + 1, hi1⟩).val ≥ (b ⟨i, hi⟩).val + e i)}

instance (n a : Nat) (e : Nat → Nat) : Fintype (AdmissibleSeq n a e) := by
  classical
  exact Fintype.subtype (Finset.univ.filter fun b : Fin n → Fin a =>
    (∀ i j, i < j → (b i).val ≤ (b j).val) ∧
      (∀ i : Nat, ∀ hi : i < n, ∀ hi1 : i + 1 < n,
        (b ⟨i + 1, hi1⟩).val ≥ (b ⟨i, hi⟩).val + e i))
    (fun _ => by simp)

/-- The total required increases (the `d` in the Bayer-Diaconis formula). -/
def totalIncreases (n : Nat) (e : Nat → Nat) : Nat := prefixIncreases e (n - 1)

theorem totalIncreases_le (n : Nat) (e : Nat → Nat) (he : ∀ j, e j ≤ 1) :
    totalIncreases n e ≤ n - 1 := by
  rw [totalIncreases]
  have h : prefixIncreases e (n - 1) ≤ n - 1 := prefixIncreases_le e he (n - 1)
  omega

/-- Admissible label sequences are bounded below by the prefix mask. -/
theorem admissible_ge_maskCum_aux (n a : Nat) (e : Nat → Nat) (b : AdmissibleSeq n a e) (k : Nat) :
    ∀ hk : k < n, (b.val ⟨k, hk⟩).val ≥ prefixIncreases e k := by
  induction k with
  | zero =>
    intro _
    simp [prefixIncreases]
  | succ m ih =>
    intro hk
    have hstep : (b.val ⟨m + 1, by omega⟩).val ≥ (b.val ⟨m, by omega⟩).val + e m :=
      b.2.2 m (by omega) (by omega)
    rw [prefixIncreases_succ]
    have hm : (b.val ⟨m, by omega⟩).val ≥ prefixIncreases e m := ih (by omega)
    omega

theorem admissible_ge_maskCum (n a : Nat) (e : Nat → Nat) (b : AdmissibleSeq n a e) (i : Fin n) :
    (b.val i).val ≥ prefixIncreases e i.val :=
  admissible_ge_maskCum_aux n a e b i.val i.2

/-- The label value at the last position is at most `a - 1`. -/
theorem admissible_last_bound (n a : Nat) (e : Nat → Nat) (b : AdmissibleSeq n a e) (hn : 0 < n) :
    (b.val ⟨n - 1, by omega⟩).val ≤ a - 1 :=
  Nat.le_pred_of_lt (b.val ⟨n - 1, by omega⟩).isLt

/-- The forward z-value on a Nat index: `z(i) = b(i).val + (i - c(i))`. -/
noncomputable def zValueNat (n a : Nat) (e : Nat → Nat) (b : AdmissibleSeq n a e) (i : Nat) (hi : i < n) :
    Nat :=
  (b.val ⟨i, hi⟩).val + (i - prefixIncreases e i)

/-- `z(i) >= i`. -/
theorem zValueNat_ge_self (n a : Nat) (e : Nat → Nat) (b : AdmissibleSeq n a e)
    (i : Nat) (hi : i < n) :
    i ≤ zValueNat n a e b i hi := by
  have hge := admissible_ge_maskCum_aux n a e b i hi
  show i ≤ (b.val ⟨i, hi⟩).val + (i - prefixIncreases e i)
  omega

/-- `z(i+1) >= z(i) + 1` for `i + 1 < n`. -/
theorem zValueNat_succ_ge (n a : Nat) (e : Nat → Nat) (b : AdmissibleSeq n a e)
    (he : ∀ j, e j ≤ 1) (i : Nat) (hi : i < n) (hi1 : i + 1 < n) :
    zValueNat n a e b (i + 1) hi1 ≥ zValueNat n a e b i hi + 1 := by
  have hb : (b.val ⟨i + 1, hi1⟩).val ≥ (b.val ⟨i, hi⟩).val + e i := b.2.2 i hi hi1
  have hcum : prefixIncreases e i ≤ i := prefixIncreases_le e he i
  show (b.val ⟨i + 1, hi1⟩).val + ((i + 1) - prefixIncreases e (i + 1)) ≥
    (b.val ⟨i, hi⟩).val + (i - prefixIncreases e i) + 1
  rw [prefixIncreases_succ]
  omega

/-- The step-sum form: `z(j) >= z(i) + (j - i)` for `i ≤ j`. -/
theorem zValueNat_step_sum (n a : Nat) (e : Nat → Nat) (b : AdmissibleSeq n a e)
    (he : ∀ j, e j ≤ 1) (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) (h : i ≤ j) :
    zValueNat n a e b i hi + (j - i) ≤ zValueNat n a e b j hj := by
  induction j, h using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hmlt : m < n := by omega
    have hstep := zValueNat_succ_ge n a e b he m (by omega) (by omega)
    have hmj := ih hmlt
    omega

/-- The last z-value is bounded: `z(n-1) <= M - 1`. -/
theorem zValueNat_last_bound (n a : Nat) (e : Nat → Nat) (b : AdmissibleSeq n a e)
    (he : ∀ j, e j ≤ 1) (hn : 0 < n) :
    zValueNat n a e b (n - 1) (by omega) ≤ a + n - 1 - totalIncreases n e - 1 := by
  show (b.val ⟨n - 1, by omega⟩).val + ((n - 1) - prefixIncreases e (n - 1)) ≤
    a + n - 1 - totalIncreases n e - 1
  have hb := admissible_last_bound n a e b hn
  have hmask := prefixIncreases_le e he (n - 1)
  rw [totalIncreases]
  omega

/-- Every z-value is bounded by `M - 1`. -/
theorem zValueNat_lt (n a : Nat) (e : Nat → Nat) (b : AdmissibleSeq n a e)
    (he : ∀ j, e j ≤ 1) (hn : 0 < n) (i : Nat) (hi : i < n) :
    zValueNat n a e b i hi ≤ a + n - 1 - totalIncreases n e - 1 := by
  have hlast := zValueNat_last_bound n a e b he hn
  have hstep := zValueNat_step_sum n a e b he i hi (n - 1) (by omega) (by omega)
  omega

/-- The forward z-map as a `Fin n → Fin M` function. -/
noncomputable def forwardZFun (n a : Nat) (e : Nat → Nat) (b : AdmissibleSeq n a e)
    (he : ∀ j, e j ≤ 1) (hn : 0 < n) (hd : totalIncreases n e < a) (i : Fin n) :
    Fin (a + n - 1 - totalIncreases n e) :=
  ⟨zValueNat n a e b i.val i.2, by
    have hbound := zValueNat_lt n a e b he hn i.val i.2
    omega⟩

/-- The forward z-map is strictly monotone. -/
theorem forwardZFun_strictMono (n a : Nat) (e : Nat → Nat) (b : AdmissibleSeq n a e)
    (he : ∀ j, e j ≤ 1) (hn : 0 < n) (hd : totalIncreases n e < a) :
    StrictMono (forwardZFun n a e b he hn hd) := by
  intro i j hij
  show zValueNat n a e b i.val i.2 < zValueNat n a e b j.val j.2
  have hstep := zValueNat_step_sum n a e b he i.val i.2 j.val j.2 hij.le
  omega

/-! ## Supporting lemmas for the inverse -/

/-- For a strictly monotone `z`, `z(j) >= z(i) + (j - i)` for `i ≤ j`. -/
theorem strictMono_step_sum_nat {M : Nat} {n : Nat} {z : Fin n → Fin M} (hz : StrictMono z)
    (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) (h : i ≤ j) :
    (z ⟨i, hi⟩).val + (j - i) ≤ (z ⟨j, hj⟩).val := by
  induction j, h using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hmlt : m < n := by omega
    have hstep : (z ⟨m, hmlt⟩).val + 1 ≤ (z ⟨m + 1, hj⟩).val := by
      have hgt : z ⟨m, hmlt⟩ < z ⟨m + 1, hj⟩ := hz (by simp)
      omega
    have hmj := ih hmlt
    omega

/-- For a strictly monotone `z`, `z(i) >= i`. -/
theorem strictMono_ge_self {M : Nat} {n : Nat} {z : Fin n → Fin M} (hz : StrictMono z)
    (i : Nat) (hi : i < n) :
    i ≤ (z ⟨i, hi⟩).val := by
  induction i with
  | zero =>
    simp
  | succ k ih =>
    have hk : k < n := by omega
    have ih' : k ≤ (z ⟨k, hk⟩).val := ih hk
    have hstep := strictMono_step_sum_nat hz k hk (k + 1) (by omega) (Nat.le_succ _)
    omega

/-- The last z-value is at most `M - 1` (trivially from the Fin bound). -/
theorem strictMono_last_bound {M : Nat} {n : Nat} {z : Fin n → Fin M} (hn : 0 < n) :
    (z ⟨n - 1, by omega⟩).val ≤ M - 1 := by
  have hlt := (z ⟨n - 1, by omega⟩).isLt
  omega

/-- Fin-indexed step-sum form. -/
theorem strictMono_step_sum_fin {M : Nat} {n : Nat} {z : Fin n → Fin M} (hz : StrictMono z)
    (i j : Fin n) (h : i ≤ j) :
    (z i).val + (j.val - i.val) ≤ (z j).val := by
  have h2 := strictMono_step_sum_nat hz i.val i.2 j.val j.2 h
  show (z ⟨i.val, i.2⟩).val + (j.val - i.val) ≤ (z ⟨j.val, j.2⟩).val
  exact h2

/-! ## The inverse map -/

/-- The inverse admissible sequence read off from a strictly monotone `z`. -/
noncomputable def strictMonoToAdmissible (n a : Nat) (e : Nat → Nat)
    (z : Fin n → Fin (a + n - 1 - totalIncreases n e)) (hz : StrictMono z) (hn : 0 < n)
    (hd : totalIncreases n e < a) :
    AdmissibleSeq n a e :=
  { val := fun i => ⟨(z i).val - i.val + prefixIncreases e i.val, by
      have hstep := strictMono_step_sum_fin hz i ⟨n - 1, by omega⟩ (Nat.le_pred_of_lt i.2)
      have hlast := strictMono_last_bound (z := z) hn
      have hcum := prefixIncreases_mono e (Nat.le_pred_of_lt i.2)
      rw [show prefixIncreases e n.pred = totalIncreases n e from rfl] at hcum
      have hA : (z ⟨i.val, i.2⟩).val ≤ (z ⟨n - 1, by omega⟩).val - ((n - 1) - i.val) :=
        Nat.le_sub_of_add_le (show (z ⟨i.val, i.2⟩).val + ((n - 1) - i.val) ≤ (z ⟨n - 1, by omega⟩).val from hstep)
      show (z ⟨i.val, i.2⟩).val - i.val + prefixIncreases e i.val < a
      omega⟩
    property := by
      constructor
      · intro i j hij
        show (z i).val - i.val + prefixIncreases e i.val ≤ (z j).val - j.val + prefixIncreases e j.val
        have hstep := strictMono_step_sum_fin hz i j hij.le
        have hcum := prefixIncreases_mono e hij.le
        have h2 : (z i).val ≤ (z j).val := by omega
        omega
      · intro i hi hi1
        show (z ⟨i + 1, hi1⟩).val - (i + 1) + prefixIncreases e (i + 1) ≥
          (z ⟨i, hi⟩).val - i + prefixIncreases e i + e i
        have hstep := strictMono_step_sum_nat hz i hi (i + 1) hi1 (Nat.le_succ _)
        rw [prefixIncreases_succ]
        omega }

/-! ## The equivalence -/

/-- The forward admissible→strict-monotone map. -/
noncomputable def admissibleToStrictMono (n a : Nat) (e : Nat → Nat) (hn : 0 < n)
    (hd : totalIncreases n e < a) (he : ∀ j, e j ≤ 1) (b : AdmissibleSeq n a e) :
    {z : Fin n → Fin (a + n - 1 - totalIncreases n e) // StrictMono z} :=
  ⟨forwardZFun n a e b he hn hd, forwardZFun_strictMono n a e b he hn hd⟩

/-- Round trip 1: forward then inverse gives the original sequence. -/
theorem strictMonoToAdmissible_of_admissible (n a : Nat) (e : Nat → Nat) (hn : 0 < n)
    (hd : totalIncreases n e < a) (he : ∀ j, e j ≤ 1) (b : AdmissibleSeq n a e) :
    strictMonoToAdmissible n a e (admissibleToStrictMono n a e hn hd he b).1
      (admissibleToStrictMono n a e hn hd he b).2 hn hd = b := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  show zValueNat n a e b i.val i.2 - i.val + prefixIncreases e i.val = (b.val ⟨i.val, i.2⟩).val
  rw [zValueNat]
  have hge := admissible_ge_maskCum n a e b ⟨i.val, i.2⟩
  have hcum := prefixIncreases_le e he i.val
  have hge2 : (b.val ⟨i.val, i.2⟩).val ≥ prefixIncreases e i.val := hge
  show (b.val ⟨i.val, i.2⟩).val + (i.val - prefixIncreases e i.val) - i.val + prefixIncreases e i.val =
    (b.val ⟨i.val, i.2⟩).val
  omega

/-- Round trip 2: forward then inverse on strict-monotone maps is identity. -/
theorem admissibleToStrictMono_of_strictMono (n a : Nat) (e : Nat → Nat) (hn : 0 < n)
    (hd : totalIncreases n e < a) (he : ∀ j, e j ≤ 1)
    (z : Fin n → Fin (a + n - 1 - totalIncreases n e)) (hz : StrictMono z) :
    (admissibleToStrictMono n a e hn hd he (strictMonoToAdmissible n a e z hz hn hd)).1 = z := by
  funext i
  exact Fin.ext (by
    show zValueNat n a e (strictMonoToAdmissible n a e z hz hn hd) i.val i.2 = (z i).val
    show ((strictMonoToAdmissible n a e z hz hn hd).1 ⟨i.val, i.2⟩).val + (i.val - prefixIncreases e i.val) = (z i).val
    show (z ⟨i.val, i.2⟩).val - i.val + prefixIncreases e i.val + (i.val - prefixIncreases e i.val) = (z ⟨i.val, i.2⟩).val
    have hge := strictMono_ge_self hz i.val i.2
    have hcum := prefixIncreases_le e he i.val
    omega)

/-- The equivalence AdmissibleSeq ≃ strict-monotone maps. -/
noncomputable def admissibleEquivStrictMono (n a : Nat) (e : Nat → Nat) (hn : 0 < n)
    (hd : totalIncreases n e < a) (he : ∀ j, e j ≤ 1) :
    AdmissibleSeq n a e ≃ {z : Fin n → Fin (a + n - 1 - totalIncreases n e) // StrictMono z} :=
  { toFun := fun b => admissibleToStrictMono n a e hn hd he b
    invFun := fun z => strictMonoToAdmissible n a e z.1 z.2 hn hd
    left_inv := fun b => strictMonoToAdmissible_of_admissible n a e hn hd he b
    right_inv := fun z => by
      apply Subtype.ext
      exact admissibleToStrictMono_of_strictMono n a e hn hd he z.1 z.2 }

/-! ## The subset carrier -/

/-- The strict-monotone/subset equivalence. -/
noncomputable def strictMonoEquivPick (n M : Nat) :
    {z : Fin n → Fin M // StrictMono z} ≃ Pick M n :=
  { toFun := fun z => ⟨Finset.image z.1 Finset.univ, by
      rw [Finset.mem_powersetCard]
      constructor
      · exact Finset.subset_univ _
      · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
        exact z.2.injective⟩
    invFun := fun S => ⟨S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2,
      (S.1.orderEmbOfFin _).strictMono⟩
    left_inv := fun z => by
      obtain ⟨zval, hzval⟩ := z
      have hcard : (Finset.image zval Finset.univ).card = n := by
        rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
        exact hzval.injective
      have hmem : ∀ x : Fin n, zval x ∈ Finset.image zval Finset.univ := fun x =>
        Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
      have hu := Finset.orderEmbOfFin_unique hcard hmem hzval
      apply Subtype.ext
      funext i
      show (Finset.image zval Finset.univ).orderEmbOfFin hcard i = zval i
      exact (congrArg (fun f => f i) hu).symm
    right_inv := fun S => by
      obtain ⟨Sset, hcard⟩ := S
      have himage : Finset.image (Sset.orderEmbOfFin (Finset.mem_powersetCard.mp hcard).2) Finset.univ = Sset :=
        Finset.image_orderEmbOfFin_univ Sset (Finset.mem_powersetCard.mp hcard).2
      apply Subtype.ext
      show Finset.image (Sset.orderEmbOfFin (Finset.mem_powersetCard.mp hcard).2) Finset.univ = Sset
      rw [himage] }

/-- The z-shift bijection between admissible label sequences and `n`-element
subsets of `Fin (a + n - 1 - d)`. -/
noncomputable def admissibleZEquiv (n a : Nat) (e : Nat → Nat) (hn : 0 < n)
    (hd : totalIncreases n e < a) (he : ∀ j, e j ≤ 1) :
    AdmissibleSeq n a e ≃ Pick (a + n - 1 - totalIncreases n e) n :=
  (admissibleEquivStrictMono n a e hn hd he).trans (strictMonoEquivPick n (a + n - 1 - totalIncreases n e))

/-- The exact Bayer-Diaconis admissible label-sequence count. -/
theorem card_admissible_seq (n a : Nat) (hn : 0 < n) (ha : 0 < a) (e : Nat → Nat) (he : ∀ j, e j ≤ 1) :
    Fintype.card (AdmissibleSeq n a e) = Nat.choose (a + n - 1 - totalIncreases n e) n := by
  by_cases hd : totalIncreases n e < a
  · have hcard := Fintype.card_congr (admissibleZEquiv n a e hn hd he)
    rw [hcard, Pick.card]
  · have hempty : IsEmpty (AdmissibleSeq n a e) := by
      refine ⟨fun b => ?_⟩
      have hbound := admissible_ge_maskCum n a e b ⟨n - 1, by omega⟩
      have hlt : (b.val ⟨n - 1, by omega⟩).val < a := (b.val ⟨n - 1, by omega⟩).isLt
      push Not at hd
      have hM : prefixIncreases e (n - 1) = totalIncreases n e := rfl
      have hbound2 : (b.val ⟨n - 1, by omega⟩).val ≥ totalIncreases n e := hM ▸ hbound
      omega
    have hcard : Fintype.card (AdmissibleSeq n a e) = 0 := Fintype.card_eq_zero_iff.mpr hempty
    rw [hcard]
    have hM : a + n - 1 - totalIncreases n e < n := by
      push Not at hd
      omega
    exact (Nat.choose_eq_zero_of_lt hM).symm

end FiniteDeck
end Shufflemath
