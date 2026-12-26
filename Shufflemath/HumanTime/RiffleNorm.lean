module

public import Shufflemath.HumanTime.ShuffleNorm
public import Shufflemath.FiniteDeck.PositionKernel

@[expose] public section

/-!
# Riffles forget the sign of the order

`r` riffles sort the cards by random labels below `a = 2 ^ r`.  If two neighbours have different labels, exchanging the labels exchanges the
cards, and the sign turns.  So of any sum of orders with their signs only the labels are left in which all pairs of neighbours agree: a share `a ^ -k`
for `k` pairs (`sign_sum_le`).

With the one-card kernel of the riffles (`posMatrix`) and their mean square (`dens_sq`) this gives numbers to `push_sq_le`: `riffle_norm`.
-/

namespace Shufflemath.HumanTime

open Finset Equiv Function FiniteDeck

variable {n a : ℕ}

/-- Different labels of neighbours, exchanged, exchange the cards. -/
lemma rank_swap (hn : 0 < n) {i : ℕ} (hi : i + 1 < n) {ℓ : Fin n → Fin a} (ne : ℓ ⟨i, by omega⟩ ≠ ℓ ⟨i + 1, hi⟩) :
    rankEquiv n a hn (ℓ ∘ swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) = rankEquiv n a hn ℓ * swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  ext x
  set s : Perm (Fin n) := swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ with hs
  change rankVal n a (ℓ ∘ s) x = rankVal n a ℓ (s x)
  refine card_equiv s fun j => ?_
  have mem : ∀ (ℓ : Fin n → Fin a) (x j : Fin n), j ∈ keyBelow n a ℓ x ↔ (ℓ j : ℕ) * n + j < ℓ x * n + x := fun ℓ x j => by
    unfold keyBelow; rw [mem_filter]; simp only [mem_univ, true_and]; rfl
  rw [mem, mem]
  obtain ⟨t, rfl⟩ := s.surjective x
  obtain ⟨k, rfl⟩ := s.surjective j
  have ss : ∀ y, s (s y) = y := fun y => by simp [hs]
  simp only [comp_apply, ss]
  -- labels decide unless they agree; then the places do, and those of `t` and `k` are not exchanged
  have key : ∀ (b c : Fin a) (u v : Fin n), ((b : ℕ) * n + u < c * n + v ↔ b < c ∨ b = c ∧ u < v) := fun b c u v => by
    have := u.isLt; have := v.isLt
    rcases lt_trichotomy b c with h | h | h
    · have : ((b : ℕ) + 1) * n ≤ c * n := Nat.mul_le_mul_right n h
      rw [Nat.succ_mul] at this
      exact ⟨fun _ => .inl h, fun _ => by omega⟩
    · subst h; simp
    · have : ((c : ℕ) + 1) * n ≤ b * n := Nat.mul_le_mul_right n h
      rw [Nat.succ_mul] at this
      exact ⟨fun _ => by omega, fun o => by rcases o with o | o <;> [exact absurd o h.asymm; exact absurd o.1 h.ne']⟩
  rw [key, key]
  refine or_congr_right (and_congr_right fun e => ?_)
  have far : ¬(k = ⟨i, by omega⟩ ∧ t = ⟨i + 1, hi⟩) ∧ ¬(k = ⟨i + 1, hi⟩ ∧ t = ⟨i, by omega⟩) :=
    ⟨fun h => ne (by rw [← h.1, ← h.2]; exact e), fun h => ne (by rw [← h.1, ← h.2]; exact e.symm)⟩
  simp only [hs, swap_apply_def, Fin.ext_iff, Fin.lt_def] at far ⊢
  split_ifs <;> simp_all <;> omega

/-- `g` turns its sign when different labels of the neighbours `i` and `i + 1` are exchanged. -/
def Flips (g : (Fin n → Fin a) → ℝ) (i : ℕ) : Prop := ∀ hi : i + 1 < n, ∀ ℓ, ℓ ⟨i, by omega⟩ ≠ ℓ ⟨i + 1, hi⟩ →
  g (ℓ ∘ swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) = -g ℓ

/-- The labels of `i` and `i + 1` agree. -/
def Pair (ℓ : Fin n → Fin a) (i : ℕ) : Prop := ∀ hi : i + 1 < n, ℓ ⟨i, by omega⟩ = ℓ ⟨i + 1, hi⟩

/-- Pairs of neighbours that do not overlap, all in the deck. -/
def Loose (n : ℕ) (P : Finset ℕ) : Prop := (∀ i ∈ P, i + 1 < n) ∧ ∀ i ∈ P, i + 1 ∉ P

open Classical in
lemma sum_pairs {P : Finset ℕ} (apart : Loose n P) {g : (Fin n → Fin a) → ℝ} (flips : ∀ i ∈ P, Flips g i) :
    ∑ ℓ, g ℓ = ∑ ℓ with ∀ i ∈ P, Pair ℓ i, g ℓ := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert i P hi ih =>
    have lt := apart.1 i (mem_insert_self _ _)
    rw [ih ⟨fun j hj => apart.1 j (mem_insert_of_mem hj), fun j hj h => apart.2 j (mem_insert_of_mem hj) (mem_insert_of_mem h)⟩
      fun j hj => flips j (mem_insert_of_mem hj)]
    set s : Perm (Fin n) := swap ⟨i, by omega⟩ ⟨i + 1, lt⟩ with hs
    -- the labels where `i` and `i + 1` differ cancel
    have cancel : ∑ ℓ with (∀ j ∈ P, Pair ℓ j) ∧ ¬Pair ℓ i, g ℓ = 0 := by
      have keep : ∀ ℓ : Fin n → Fin a, (∀ j ∈ P, Pair ℓ j) → ∀ j ∈ P, Pair (ℓ ∘ s) j := fun ℓ h j hj hj' => by
        have ij : i ≠ j := fun e => hi (e ▸ hj)
        have a1 : i + 1 ≠ j := fun e => apart.2 i (mem_insert_self _ _) (mem_insert_of_mem (e ▸ hj))
        have a2 : j + 1 ≠ i := fun e => apart.2 j (mem_insert_of_mem hj) (e ▸ mem_insert_self _ _)
        rw [comp_apply, comp_apply, hs, swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),
          swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
        exact h j hj hj'
      have ss : ∀ ℓ : Fin n → Fin a, (ℓ ∘ s) ∘ s = ℓ := fun ℓ => by funext x; simp [hs]
      have flip : ∀ ℓ : Fin n → Fin a, Pair (ℓ ∘ s) i ↔ Pair ℓ i := fun ℓ => by
        simp only [Pair, lt, forall_true_left, comp_apply, hs, swap_apply_left, swap_apply_right]; exact eq_comm
      have : ∑ ℓ with (∀ j ∈ P, Pair ℓ j) ∧ ¬Pair ℓ i, g ℓ = ∑ ℓ with (∀ j ∈ P, Pair ℓ j) ∧ ¬Pair ℓ i, -g ℓ := by
        refine sum_bij' (fun ℓ _ => ℓ ∘ s) (fun ℓ _ => ℓ ∘ s) ?_ ?_ (fun ℓ _ => ss ℓ) (fun ℓ _ => ss ℓ) ?_
        · intro ℓ h; simp only [mem_filter, mem_univ, true_and] at h ⊢; exact ⟨keep ℓ h.1, by rw [flip]; exact h.2⟩
        · intro ℓ h; simp only [mem_filter, mem_univ, true_and] at h ⊢; exact ⟨keep ℓ h.1, by rw [flip]; exact h.2⟩
        · intro ℓ h
          simp only [mem_filter, mem_univ, true_and] at h
          rw [flips i (mem_insert_self _ _) lt ℓ fun e => h.2 fun _ => e, neg_neg]
      rw [sum_neg_distrib] at this; linarith
    rw [← sum_filter_add_sum_filter_not (univ.filter fun ℓ : Fin n → Fin a => ∀ j ∈ P, Pair ℓ j) (fun ℓ => Pair ℓ i), filter_filter, filter_filter,
      cancel, add_zero]
    exact sum_congr (by ext ℓ; simp [and_comm]) fun _ _ => rfl

open Classical in
/-- Labels that agree on `P` are given by the others. -/
lemma card_pairs {P : Finset ℕ} (apart : Loose n P) :
    #(univ.filter fun ℓ : Fin n → Fin a => ∀ i ∈ P, Pair ℓ i) ≤ a ^ (n - #P) := by
  let T : Finset (Fin n) := univ.filter fun x => ∀ i ∈ P, (x : ℕ) ≠ i + 1
  have cT : #T ≤ n - #P := by
    have inj : #P ≤ #(Tᶜ.map Fin.valEmbedding) := card_le_card_of_injOn (· + 1) (fun i hi => by
        simp only [coe_map, Set.mem_image, mem_coe, mem_compl]
        exact ⟨⟨i + 1, apart.1 i hi⟩, fun h => (mem_filter.mp h).2 i hi rfl, rfl⟩) fun i _ j _ e => Nat.succ_injective e
    rw [card_map] at inj
    rw [card_compl, Fintype.card_fin] at inj
    have := (card_le_univ T).trans (Fintype.card_fin n).le
    omega
  rcases Nat.eq_zero_or_pos a with rfl | apos
  · rcases Nat.eq_zero_or_pos n with rfl | npos
    · simpa using (card_le_univ _).trans (by simp)
    · have : IsEmpty (Fin n → Fin 0) := ⟨fun ℓ => (ℓ ⟨0, npos⟩).elim0⟩
      simp
  refine le_trans ?_ (Nat.pow_le_pow_right apos cT)
  have : a ^ #T = Fintype.card (T → Fin a) := by simp
  rw [this, ← card_univ]
  refine card_le_card_of_injOn (fun ℓ x => ℓ x) (fun _ _ => mem_univ _) fun ℓ hℓ ℓ' hℓ' e => ?_
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hℓ hℓ'
  have same : ∀ x ∈ T, ℓ x = ℓ' x := fun x hx => congrFun e ⟨x, hx⟩
  funext x
  by_cases hx : x ∈ T
  · exact same x hx
  · simp only [T, mem_filter, mem_univ, true_and, not_forall, not_not] at hx
    obtain ⟨i, hi, e⟩ := hx
    have lt := apart.1 i hi
    have x' : x = ⟨i + 1, lt⟩ := Fin.ext e
    rw [x', ← hℓ i hi lt, ← hℓ' i hi lt]
    exact same _ (mem_filter.mpr ⟨mem_univ _, fun j hj h => apart.2 j hj (by rw [← h]; exact hi)⟩)

/-- **Signs cancel**, but for a share `a ^ -#P`. -/
theorem sign_sum_le {P : Finset ℕ} (apart : Loose n P) {g : (Fin n → Fin a) → ℝ} (flips : ∀ i ∈ P, Flips g i) (small : ∀ ℓ, |g ℓ| ≤ 1) :
    |∑ ℓ, g ℓ| ≤ (a : ℝ) ^ (n - #P) := by
  classical
  rw [sum_pairs apart flips]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun ℓ _ => small ℓ).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_pairs apart

/-- The sign of the order where card `y` is at place `x`. -/
noncomputable def signAt (hn : 0 < n) (y x : Fin n) (ℓ : Fin n → Fin a) : ℝ :=
  if rankEquiv n a hn ℓ y = x then ((Perm.sign (rankEquiv n a hn ℓ) : ℤ) : ℝ) else 0

lemma signAt_flips (hn : 0 < n) (y x : Fin n) {i : ℕ} (h : (y : ℕ) ≠ i) (h' : (y : ℕ) ≠ i + 1) :
    Flips (a := a) (signAt hn y x) i := fun hi ℓ ne => by
  unfold signAt
  rw [rank_swap hn hi ne, Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => h (congrArg Fin.val e)) fun e => h' (congrArg Fin.val e),
    Perm.sign_mul, Perm.sign_swap (by simp [Fin.ext_iff])]
  split_ifs <;> simp

/-- Pairs of neighbours on both sides of `y`. -/
lemma exists_pairs (y : Fin n) : ∃ P : Finset ℕ, Loose n P ∧ (∀ i ∈ P, (y : ℕ) ≠ i ∧ (y : ℕ) ≠ i + 1) ∧ (n - 2) / 2 ≤ #P := by
  have hy := y.isLt
  let A := (range (y / 2)).image fun i => 2 * i
  let B := (range ((n - 1 - y) / 2)).image fun i => (y : ℕ) + 1 + 2 * i
  have mem : ∀ i, i ∈ A ∪ B ↔ (∃ k, k < (y : ℕ) / 2 ∧ 2 * k = i) ∨ ∃ k, k < (n - 1 - (y : ℕ)) / 2 ∧ (y : ℕ) + 1 + 2 * k = i := fun i => by simp [A, B]
  refine ⟨A ∪ B, ⟨fun i hi => ?_, fun i hi hi' => ?_⟩, fun i hi => ?_, ?_⟩
  · rcases (mem i).mp hi with ⟨k, h, e⟩ | ⟨k, h, e⟩ <;> omega
  · rcases (mem i).mp hi with ⟨k, h, e⟩ | ⟨k, h, e⟩ <;> rcases (mem _).mp hi' with ⟨k', h', e'⟩ | ⟨k', h', e'⟩ <;> omega
  · rcases (mem i).mp hi with ⟨k, h, e⟩ | ⟨k, h, e⟩ <;> omega
  · rw [card_union_of_disjoint, card_image_of_injective _ fun a b h => by simpa using h, card_image_of_injective _ fun a b h => by simpa using h,
      card_range, card_range]
    · omega
    · rw [disjoint_left]
      intro i hi hi'
      simp only [A, B, mem_image, mem_range] at hi hi'
      obtain ⟨k, h, e⟩ := hi; obtain ⟨k', h', e'⟩ := hi'; omega

section Riffles

variable {s : ℕ} (r : ℕ)

/-- Means under the riffles, by labels. -/
lemma avg_labels (hs : 0 < s) (g : Perm (Fin s) → ℝ) :
    (avg fun q => dens s r q * g q) = (∑ ℓ : Fin s → Fin (2 ^ r), g (rankEquiv s (2 ^ r) hs ℓ)) / ((2 : ℝ) ^ r) ^ s := by
  rw [← ex_dens, powConv_singleRiffleLaw_eq_gsrPermutationLaw s hs r, PermutationLaw.gsrPermutationLaw, ex_map]
  have : Nonempty (Fin (2 ^ r)) := ⟨⟨0, by positivity⟩⟩
  rw [GSR.uniformLabels, ex_uniform]
  simp

lemma dens_card (y x : Fin s) : (avg fun q => if q y = x then dens s r q else 0) =
    ((posMatrix (singleRiffleLaw s) ^ r) y x : ℚ) := by
  rw [← posMatrix_powConv_singleRiffleLaw, posMatrix, Dist.map_mass_eq_univ_fiber]
  have := ex_dens s r fun q => if q y = x then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [← this, ex]
  push_cast
  exact sum_congr rfl fun q _ => by split_ifs <;> simp_all

/-- Every place is as likely as any other. -/
lemma avg_place (y x : Fin s) : (avg fun q : Perm (Fin s) => if q y = x then (1 : ℝ) else 0) = 1 / s := by
  have := sum_place y fun z => if z = x then (1 : ℝ) else 0
  rw [sum_ite_eq' univ x, ite_eq_left (mem_univ x), mul_one] at this
  have s0 : (0 : ℝ) < s := by exact_mod_cast y.pos
  rw [avg, div_eq_div_iff (by positivity) s0.ne']; linarith

/-- The one-card kernel of the riffles. -/
lemma riffle_card (hs : 0 < s) : ∑ y : Fin s, ∑ x, cardKernel (fun q => dens s r q - 1) y x ^ 2 =
    ((∑ y : Fin s, ∑ x, (posMatrix (singleRiffleLaw s) ^ r) y x ^ 2 - 1 : ℚ) : ℝ) := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have row : ∀ y, ∑ x, (((posMatrix (singleRiffleLaw s) ^ r) y x : ℚ) : ℝ) = 1 := fun y => by
    rw [← posMatrix_powConv_singleRiffleLaw]; exact_mod_cast posMatrix_row_sum _ y
  have e : ∀ y x : Fin s, cardKernel (fun q => dens s r q - 1) y x = ((posMatrix (singleRiffleLaw s) ^ r) y x : ℚ) - 1 / s := fun y x => by
    rw [← dens_card, ← avg_place y x, ← avg_sub, cardKernel]
    exact congrArg avg (funext fun q => by split_ifs <;> simp)
  have each : ∀ y : Fin s, ∑ x, cardKernel (fun q => dens s r q - 1) y x ^ 2 =
      ∑ x, (((posMatrix (singleRiffleLaw s) ^ r) y x : ℚ) : ℝ) ^ 2 - 1 / s := fun y => by
    simp only [e, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  simp only [each, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

/-- The same with signs is very small. -/
lemma riffle_sign (h3 : 4 ≤ s) (y x : Fin s) :
    cardKernel (fun q => (Perm.sign q : ℤ) * (dens s r q - 1)) y x ^ 2 ≤ (1 / ((2 : ℝ) ^ r) ^ ((s - 2) / 2)) ^ 2 := by
  have hs : 0 < s := by omega
  have a1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  let g : Perm (Fin s) → ℝ := fun q => if q y = x then ((Perm.sign q : ℤ) : ℝ) else 0
  obtain ⟨P, loose, far, many⟩ := exists_pairs y
  -- uniform orders have no sign at all
  have none : avg g = 0 := by
    obtain ⟨i, hi⟩ : P.Nonempty := card_pos.mp (by omega)
    have lt := loose.1 i hi
    let w : Perm (Fin s) := swap ⟨i, by omega⟩ ⟨i + 1, lt⟩
    have flip : ∀ q, g (q * w) = -g q := fun q => by
      have wy : (q * w) y = q y := by
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => (far i hi).1 (congrArg Fin.val e)) fun e => (far i hi).2 (congrArg Fin.val e)]
      have sw : Perm.sign (q * w) = -Perm.sign q := by rw [Perm.sign_mul, Perm.sign_swap (by simp [Fin.ext_iff]), mul_neg_one]
      simp only [g, wy, sw]
      split_ifs <;> simp
    have := avg_mul_right w g
    simp only [flip, avg_neg] at this
    linarith
  have e : cardKernel (fun q => (Perm.sign q : ℤ) * (dens s r q - 1)) y x = avg fun q => dens s r q * g q := by
    rw [← sub_zero (avg fun q => dens s r q * g q), ← none, ← avg_sub, cardKernel]
    exact congrArg avg (funext fun q => by simp only [g]; split_ifs <;> ring)
  have bound := sign_sum_le (a := 2 ^ r) loose (g := signAt hs y x) (fun i hi => signAt_flips hs y x (far i hi).1 (far i hi).2) fun ℓ => by
    unfold signAt
    split_ifs
    · rcases Int.units_eq_one_or (Perm.sign (rankEquiv s (2 ^ r) hs ℓ)) with h | h <;> simp [h]
    · simp
  rw [e, avg_labels r hs, ← sq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ r) ^ s)]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have cP : #P ≤ s := by
    have := card_pairs (a := 1) loose
    by_contra c
    have : #P ≤ #(range s) := card_le_card fun i hi => mem_range.mpr (by have := loose.1 i hi; omega)
    rw [card_range] at this; omega
  calc _ ≤ ((2 : ℝ) ^ r) ^ (s - #P) * ((2 : ℝ) ^ r) ^ #P := by
        refine mul_le_mul ?_ (pow_le_pow_right₀ a1 many) (by positivity) (by positivity)
        push_cast at bound; exact bound
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel cP]

/-- **What `r` riffles of `s` cards leave of a statistic.**  All three conditions are about numbers. -/
theorem riffle_norm (h3 : 4 ≤ s) {a : ℕ} {D : ℝ} {ν : ℚ} (room : Roomy s a D) (many : a * a < s) (hD : 0 < D)
    (one : ∑ y : Fin s, ∑ x, (posMatrix (singleRiffleLaw s) ^ r) y x ^ 2 - 1 ≤ ν)
    (sign : (s ^ 2 / ((2 ^ r) ^ ((s - 2) / 2)) ^ 2 : ℚ) ≤ ν)
    (all : ((meanSq s (2 ^ r) (allOrders s (2 ^ r)) - (s - 1) * (∑ y : Fin s, ∑ x, (posMatrix (singleRiffleLaw s) ^ r) y x ^ 2 - 1) : ℚ) : ℝ) ≤ ν * D)
    (f : Perm (Fin s) → ℝ) :
    ∑ σ, push (fun q => dens s r q - 1) f σ ^ 2 ≤ ν * ∑ σ, f σ ^ 2 := by
  have hs : 0 < s := by omega
  refine push_sq_le (by omega) (by rw [avg_sub, dens_one, avg_same, sub_self]) room many hD ?_ ?_ (by
    rw [dens_sq hs, riffle_card r hs]; push_cast at all ⊢; exact all) f
  · rw [riffle_card r hs]; exact_mod_cast one
  · refine (sum_le_sum fun y _ => sum_le_sum fun x _ => riffle_sign r h3 y x).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := (Rat.cast_le (K := ℝ)).mpr sign
    push_cast at this
    refine (le_of_eq ?_).trans this
    rw [div_pow, one_pow]; ring

end Riffles

end Shufflemath.HumanTime
