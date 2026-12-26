module

public import Shufflemath.HumanTime.RiffleNorm

@[expose] public section

/-!
# What holds for a pile holds for a smaller one

Look at `s` of the `t` cards of a pile only.  When the pile is riffled, their order changes as in a riffle of `s` cards (`pat_rank`).
So riffles leave at most as much of a statistic of `s` cards as of one of `t` cards: `push_smaller`.
-/

namespace Shufflemath.HumanTime

open Finset Equiv Function FiniteDeck

/-! ### Orders -/

section Order

variable {s : ℕ}

/-- Orders that compare all cards alike are the same. -/
lemma order_ext {p q : Perm (Fin s)} (h : ∀ x y, p x < p y ↔ q x < q y) : p = q := by
  have mono : StrictMono (p * q⁻¹) := fun x y l => by
    rw [Perm.mul_apply, Perm.mul_apply, h]; simpa using l
  have one : p * q⁻¹ = 1 := Equiv.ext fun x => by
    have := congrFun (Subsingleton.elim (α := Fin s ≃o Fin s) (mono.orderIsoOfSurjective _ (p * q⁻¹).surjective) (OrderIso.refl _) ▸ rfl :
      (mono.orderIsoOfSurjective _ (p * q⁻¹).surjective : Fin s → Fin s) = (OrderIso.refl _ : Fin s → Fin s)) x
    exact this
  exact mul_inv_eq_one.mp one

/-- Some order compares the cards as the numbers `v` do. -/
lemma exists_order {β : Type*} [LinearOrder β] {v : Fin s → β} (hv : Injective v) : ∃ p : Perm (Fin s), ∀ x y, p x < p y ↔ v x < v y := by
  have mono : StrictMono (v ∘ Tuple.sort v) := (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
  refine ⟨(Tuple.sort v)⁻¹, fun x y => ?_⟩
  rw [← mono.lt_iff_lt]
  simp

end Order

variable {s t a : ℕ} (le : s ≤ t)

/-- The order of the first `s` cards. -/
noncomputable def pat (σ : Perm (Fin t)) : Perm (Fin s) :=
  (exists_order (v := fun c => σ (Fin.castLE le c)) (σ.injective.comp (Fin.castLE_injective le))).choose

lemma pat_lt (σ : Perm (Fin t)) (x y : Fin s) : pat le σ x < pat le σ y ↔ σ (Fin.castLE le x) < σ (Fin.castLE le y) :=
  (exists_order (v := fun c => σ (Fin.castLE le c)) (σ.injective.comp (Fin.castLE_injective le))).choose_spec x y

/-- Every order of the `s` cards is as likely as any other. -/
lemma avg_pat (F : Perm (Fin s) → ℝ) : avg (fun σ => F (pat le σ)) = avg F := by
  let ι : Perm (Fin s) → Perm (Fin t) := fun π => π.viaEmbedding (Fin.castLEEmb le)
  have turn : ∀ σ π, pat le (σ * ι π) = pat le σ * π := fun σ π => order_ext fun x y => by
    have e : ∀ x, ι π (Fin.castLE le x) = Fin.castLE le (π x) := fun x => Perm.viaEmbedding_apply π (Fin.castLEEmb le) x
    rw [pat_lt, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, e, e, pat_lt]
  have h : avg (fun σ => F (pat le σ)) = avg fun σ => avg fun π => F (pat le (σ * ι π)) := by
    rw [avg_comm]
    simp only [avg_mul_right (ι _) fun σ => F (pat le σ)]
    rw [avg_same]
  rw [h]
  simp only [turn, avg_mul_left _ F, avg_same]

/-! ### Labels -/

lemma rank_lt (hs : 0 < s) (ℓ : Fin s → Fin a) (x y : Fin s) :
    rankEquiv s a hs ℓ x < rankEquiv s a hs ℓ y ↔ ℓ x < ℓ y ∨ ℓ x = ℓ y ∧ x < y := by
  have mem : ∀ (x j : Fin s), j ∈ keyBelow s a ℓ x ↔ (ℓ j : ℕ) * s + j < ℓ x * s + x := fun x j => by
    unfold keyBelow; rw [mem_filter]; simp only [mem_univ, true_and]; rfl
  have up : ∀ x y : Fin s, (ℓ x : ℕ) * s + x < ℓ y * s + y → rankEquiv s a hs ℓ x < rankEquiv s a hs ℓ y := fun x y h => by
    change #(keyBelow s a ℓ x) < #(keyBelow s a ℓ y)
    refine card_lt_card ⟨fun j hj => (mem y j).mpr (((mem x j).mp hj).trans h), fun sub => ?_⟩
    exact lt_irrefl _ ((mem x x).mp (sub ((mem y x).mpr h)))
  have key : (ℓ x : ℕ) * s + x < ℓ y * s + y ↔ ℓ x < ℓ y ∨ ℓ x = ℓ y ∧ x < y := by
    have := x.isLt; have := y.isLt
    rcases lt_trichotomy (ℓ x) (ℓ y) with h | h | h
    · have : ((ℓ x : ℕ) + 1) * s ≤ ℓ y * s := Nat.mul_le_mul_right s h
      rw [Nat.succ_mul] at this
      exact ⟨fun _ => .inl h, fun _ => by omega⟩
    · rw [h]; simp
    · have : ((ℓ y : ℕ) + 1) * s ≤ ℓ x * s := Nat.mul_le_mul_right s h
      rw [Nat.succ_mul] at this
      exact ⟨fun _ => by omega, fun o => by rcases o with o | o <;> [exact absurd o h.asymm; exact absurd o.1 h.ne']⟩
  rw [← key]
  refine ⟨fun h => ?_, up x y⟩
  by_contra c
  rcases (not_lt.mp c).eq_or_lt with e | l
  · have : x = y := by
      by_contra ne
      have xy : ¬(ℓ x < ℓ y ∨ ℓ x = ℓ y ∧ x < y) := key.not.mp c
      have eq : (ℓ x : ℕ) = ℓ y := by
        rcases lt_trichotomy (ℓ x) (ℓ y) with h | h | h
        · exact absurd (.inl h) xy
        · rw [h]
        · have : ((ℓ y : ℕ) + 1) * s ≤ ℓ x * s := Nat.mul_le_mul_right s h
          rw [Nat.succ_mul] at this; have := y.isLt; omega
      exact ne (Fin.ext (by rw [eq] at e; omega))
    exact absurd h (by rw [this]; exact lt_irrefl _)
  · exact absurd h (up y x l).asymm

/-- **A riffle of the pile riffles the `s` cards**, by the labels at their places. -/
lemma pat_rank (hs : 0 < s) (ht : 0 < t) (σ : Perm (Fin t)) (ℓ : Fin t → Fin a) :
    pat le (rankEquiv t a ht ℓ * σ) = rankEquiv s a hs (fun x => ℓ (σ (Fin.castLE le ((pat le σ)⁻¹ x)))) * pat le σ := order_ext fun x y => by
  rw [pat_lt, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, rank_lt, rank_lt]
  have back : ∀ x, (pat le σ)⁻¹ (pat le σ x) = x := fun x => (pat le σ).symm_apply_apply x
  simp only [back, pat_lt]

/-- Labels at chosen places are as free as labels of a smaller pile. -/
lemma avg_part [NeZero a] {e : Fin s → Fin t} (he : Injective e) (G : (Fin s → Fin a) → ℝ) :
    avg (fun ℓ : Fin t → Fin a => G fun x => ℓ (e x)) = avg G := by
  let ext : (Fin s → Fin a) → Fin t → Fin a := fun m => extend e m 0
  have h : avg (fun ℓ : Fin t → Fin a => G fun x => ℓ (e x)) = avg fun ℓ : Fin t → Fin a => avg fun m => G fun x => (ℓ + ext m) (e x) := by
    rw [avg_comm]
    have : ∀ m, avg (fun ℓ : Fin t → Fin a => G fun x => (ℓ + ext m) (e x)) = avg fun ℓ : Fin t → Fin a => G fun x => ℓ (e x) := fun m =>
      avg_equiv (Equiv.addRight (ext m)) fun ℓ : Fin t → Fin a => G fun x => ℓ (e x)
    simp only [this, avg_same]
  rw [h]
  have shift : ∀ ℓ : Fin t → Fin a, (avg fun m => G fun x => (ℓ + ext m) (e x)) = avg G := fun ℓ => by
    refine Eq.trans (congrArg avg (funext fun m => congrArg G (funext fun x => ?_))) (avg_equiv (Equiv.addLeft fun x => ℓ (e x)) G)
    simp [ext, he.extend_apply]
  simp only [shift, avg_same]

lemma avg_ranks (r : ℕ) (hs : 0 < s) (g : Perm (Fin s) → ℝ) : (avg fun q => dens s r q * g q) = avg fun ℓ : Fin s → Fin (2 ^ r) => g (rankEquiv s (2 ^ r) hs ℓ) := by
  rw [avg_labels r hs, avg]; simp

/-- Riffling the pile, seen on the `s` cards. -/
lemma push_pat (r : ℕ) (hs : 0 < s) (F : Perm (Fin s) → ℝ) (σ : Perm (Fin t)) :
    push (fun q => dens t r q - 1) (fun σ => F (pat le σ)) σ = push (fun q => dens s r q - 1) F (pat le σ) := by
  have split : ∀ {n : ℕ} (G : Perm (Fin n) → ℝ) (σ : Perm (Fin n)), push (fun q => dens n r q - 1) G σ = (avg fun q => dens n r q * G (q * σ)) - avg G := fun G σ => by
    rw [push_apply, ← avg_mul_right σ G, ← avg_sub]; exact congrArg avg (funext fun q => by ring)
  have ht : 0 < t := by omega
  rw [split, split, avg_pat, avg_ranks r ht fun q => F (pat le (q * σ)), avg_ranks r hs fun q => F (q * pat le σ)]
  simp only [pat_rank le hs ht]
  rw [avg_part (e := fun x => σ (Fin.castLE le ((pat le σ)⁻¹ x))) (σ.injective.comp ((Fin.castLE_injective le).comp (pat le σ)⁻¹.injective))
    fun ℓ => F (rankEquiv s (2 ^ r) hs ℓ * pat le σ)]

include le in
/-- **Riffles leave at most as much of a statistic of a smaller pile.** -/
theorem push_smaller {r : ℕ} (hs : 0 < s) {ν : ℝ}
    (h : ∀ f : Perm (Fin t) → ℝ, ∑ σ, push (fun q => dens t r q - 1) f σ ^ 2 ≤ ν * ∑ σ, f σ ^ 2) (f : Perm (Fin s) → ℝ) :
    ∑ σ, push (fun q => dens s r q - 1) f σ ^ 2 ≤ ν * ∑ σ, f σ ^ 2 := by
  have h := h fun σ => f (pat le σ)
  simp only [push_pat le r hs] at h
  have c : ∀ {n : ℕ} (G : Perm (Fin n) → ℝ), ∑ σ, G σ = Fintype.card (Perm (Fin n)) * avg G := fun G => by
    rw [avg, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [c, c, avg_pat le fun σ => push (fun q => dens s r q - 1) f σ ^ 2, avg_pat le fun σ => f σ ^ 2] at h
  rw [c, c]
  have p : ∀ n, (0 : ℝ) < Fintype.card (Perm (Fin n)) := fun n => Nat.cast_pos.mpr Fintype.card_pos
  have h : (avg fun σ => push (fun q => dens s r q - 1) f σ ^ 2) ≤ ν * avg fun σ => f σ ^ 2 :=
    le_of_mul_le_mul_left (h.trans (le_of_eq (by ring))) (p t)
  exact (mul_le_mul_of_nonneg_left h (p s).le).trans (le_of_eq (by ring))

end Shufflemath.HumanTime
