module

public import Shufflemath.HumanTime.Slices
public import TauCeti.Data.Finset.Powerset

@[expose] public section

/-!
# Sampling without replacement in a uniform deck

A fixed set of places sees a uniform subset of the cards (`avg_places`).
The number from any marked set has the hypergeometric law (`avg_draw`).
This supplies the same reference law for exchanges, draws and missing cards.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

lemma avg_mul_left {s : ℕ} (p : Perm (Fin s)) (g : Perm (Fin s) → ℝ) :
    avg (fun q => g (p * q)) = avg g := by
  rw [avg, avg]; exact congrArg (· / _) (Equiv.sum_comp (Equiv.mulLeft p) g)

lemma avg_mul_right {s : ℕ} (p : Perm (Fin s)) (g : Perm (Fin s) → ℝ) :
    avg (fun q => g (q * p)) = avg g := by
  rw [avg, avg]; exact congrArg (· / _) (Equiv.sum_comp (Equiv.mulRight p) g)

/-! ### Draws without replacement -/

/-- In uniform order the places `B` hold a uniform set of cards. -/
lemma avg_places {s : ℕ} (B : Finset (Fin s)) (F : Finset (Fin s) → ℝ) :
    (avg fun q : Perm (Fin s) => F (B.map q.toEmbedding)) = (∑ T ∈ powersetCard #B univ, F T) / s.choose #B := by
  have turn : ∀ T ∈ powersetCard #B (univ : Finset (Fin s)), (avg fun q : Perm (Fin s) => F (T.map q.toEmbedding)) = avg fun q : Perm (Fin s) => F (B.map q.toEmbedding) := by
    intro T hT
    let e : {x // x ∈ B} ≃ {x // x ∈ T} := Fintype.equivOfCardEq (by simp [(mem_powersetCard.mp hT).2])
    have h : B.map (e.extendSubtype).toEmbedding = T := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map, (mem_powersetCard.mp hT).2])
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact e.extendSubtype_mem y hy
    rw [← h, ← avg_mul_right e.extendSubtype fun q : Perm (Fin s) => F (B.map q.toEmbedding)]
    exact congrArg avg (funext fun q => by rw [map_map]; rfl)
  have all : ∀ q : Perm (Fin s), ∑ T ∈ powersetCard #B univ, F (T.map q.toEmbedding) = ∑ T ∈ powersetCard #B univ, F T := fun q =>
    sum_bij' (fun T _ => T.map q.toEmbedding) (fun T _ => T.map q.symm.toEmbedding) (fun T h => by simpa [mem_powersetCard] using h)
      (fun T h => by simpa [mem_powersetCard] using h) (fun T _ => by ext; simp) (fun T _ => by ext; simp) fun _ _ => rfl
  have pos : (0 : ℝ) < s.choose #B := by exact_mod_cast Nat.choose_pos (by simpa using card_le_univ B)
  rw [eq_div_iff pos.ne']
  have := avg_same (α := Perm (Fin s)) (∑ T ∈ powersetCard #B univ, F T)
  rw [← this]
  have swap : (avg fun q : Perm (Fin s) => ∑ T ∈ powersetCard #B univ, F (T.map q.toEmbedding)) = ∑ T ∈ powersetCard #B univ, avg fun q : Perm (Fin s) => F (T.map q.toEmbedding) := by
    simp only [avg]; rw [sum_comm, sum_div]
  simp only [all] at swap
  rw [swap]
  rw [sum_congr rfl turn, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **A draw without replacement**: how many of the cards `A` lie in the places `B`. -/
lemma avg_draw {s : ℕ} (A B : Finset (Fin s)) (g : ℕ → ℝ) : (avg fun q : Perm (Fin s) => g #{i ∈ B | q i ∈ A}) =
    (∑ a ∈ range (#B + 1), ((#A).choose a * (s - #A).choose (#B - a) : ℕ) * g a) / s.choose #B := by
  have e : ∀ q : Perm (Fin s), #{i ∈ B | q i ∈ A} = #(B.map q.toEmbedding ∩ A) := fun q => by
    rw [← card_map q.toEmbedding]; congr 1; ext x
    simp only [mem_map_equiv, mem_filter, mem_inter, apply_symm_apply]
  simp only [e]
  rw [avg_places B fun T => g #(T ∩ A), ← sum_fiberwise_of_maps_to (g := fun T => #(T ∩ A)) (t := range (#B + 1)) fun T hT =>
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans (mem_powersetCard.mp hT).2.le))]
  refine congrArg (· / _) (sum_congr rfl fun a ha => ?_)
  rw [sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2], sum_const, nsmul_eq_mul,
    card_filter_powersetCard_card_inter _ _ (Nat.lt_succ_iff.mp (mem_range.mp ha)), univ_inter, card_univ_sdiff, Fintype.card_fin]

/-- Number of places in `B` occupied by cards in `A`. This also works on the list
representation used by physical scripts. -/
def drawCount {n : ℕ} (A B : Finset (Fin n)) (l : List ℕ) : ℕ :=
  #{i ∈ B | ∃ c ∈ A, l[i.val]? = some c.val}

lemma drawCount_mono {n : ℕ} {A B A' B' : Finset (Fin n)}
    (ha : A ⊆ A') (hb : B ⊆ B') (l : List ℕ) : drawCount A B l ≤ drawCount A' B' l := by
  refine card_le_card fun i hi => ?_
  obtain ⟨hi, c, hc, e⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hb hi, c, ha hc, e⟩

/-- Number of `b`-subsets whose count from an `a`-set satisfies `P`. -/
def drawWays (n a b : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ∑ j ∈ range (b + 1), if P j then a.choose j * (n - a).choose (b - j) else 0

/-- The uniform reference for any test on a marked-card count. -/
theorem avg_draw_event {n : ℕ} (A B : Finset (Fin n)) (P : ℕ → Prop) [DecidablePred P] :
    (avg fun q : Perm (Fin n) => if P (drawCount A B (deck q)) then 1 else 0) =
      drawWays n #A #B P / (n.choose #B : ℝ) := by
  have e (q : Perm (Fin n)) : drawCount A B (deck q) = #{i ∈ B | q i ∈ A} := by
    simp [drawCount, deck, ← Fin.ext_iff]
  simp only [e]
  rw [avg_draw A B (fun j => if P j then 1 else 0)]
  simp [drawWays, mul_ite]

/-- The probability that every card of `A` misses every place of `B` in a uniform deck. -/
theorem avg_avoid {s : ℕ} (A B : Finset (Fin s)) :
    (avg fun q : Perm (Fin s) => if ∃ i ∈ B, q i ∈ A then 0 else 1) =
      (s - #A).choose #B / (s.choose #B : ℝ) := by
  have h := avg_draw A B (fun k => if k = 0 then 1 else 0)
  have e (q : Perm (Fin s)) : (#{i ∈ B | q i ∈ A} = 0) ↔ ¬ ∃ i ∈ B, q i ∈ A := by
    simp [card_eq_zero, filter_eq_empty_iff]
  simp only [e, ite_not] at h
  simpa [mul_ite] using h

end Shufflemath.HumanTime
