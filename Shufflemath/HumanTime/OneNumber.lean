module

public import Shufflemath.HumanTime.Piles
public import Shufflemath.HumanTime.ColourEvents
public import Shufflemath.HumanTime.PackedChain
public import TauCeti.Data.Finset.Powerset

@[expose] public section

/-!
# Two mixed piles are one number

Mix two piles of `m` and `N - m` cards, exchange `k` cards, and repeat.  Only one thing about the deck matters: how many of the first `m` cards are in the
first pile (`marked`).  An exchange takes two independent swapDraws without replacement (`avg_draw`), so the number walks like balls between two urns, the
Bernoulli-Laplace chain (`urn`), and the distance of the deck from uniform is that of the number (`urns_near`).
-/

namespace Shufflemath.HumanTime

open Finset Function Equiv FiniteDeck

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

/-! ### The number -/

variable {N m k : ℕ}

/-- How many of the first `m` cards lie in the first `m` places. -/
def marked (m : ℕ) (ρ : Deck N) : ℕ := #{i : Fin N | (i : ℕ) < m ∧ (ρ i : ℕ) < m}

/-- Reordering the piles does not change it. -/
lemma marked_keeps {τ : Perm (Fin N)} (h : ∀ x : Fin N, m ≤ x → m ≤ (τ x : ℕ)) (ρ : Deck N) : marked m (ρ * τ) = marked m ρ := by
  have maps : (univ.filter fun x : Fin N => m ≤ (x : ℕ)).map τ.toEmbedding = univ.filter fun x : Fin N => m ≤ (x : ℕ) :=
    eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      simpa using h y (by simpa using hy)) (by rw [card_map])
  have iff : ∀ x : Fin N, m ≤ (τ x : ℕ) ↔ m ≤ (x : ℕ) := fun x => by
    have : τ x ∈ (univ.filter fun x : Fin N => m ≤ (x : ℕ)).map τ.toEmbedding ↔ x ∈ univ.filter fun x : Fin N => m ≤ (x : ℕ) := by
      rw [mem_map_equiv, symm_apply_apply]
    rw [maps] at this; simpa using this
  unfold marked
  refine card_equiv τ fun x => ?_
  have := iff x
  rw [mem_filter, mem_filter]
  simp only [ mem_univ, true_and, Perm.mul_apply]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩

lemma marked_top (hm : m ≤ N) (ρ : Deck N) : marked m ρ = #{i : Fin m | (ρ (Fin.castLE hm i) : ℕ) < m} := by
  symm
  refine card_bij (fun i _ => Fin.castLE hm i) (fun i hi => ?_) (fun i _ j _ h => by simpa using h) fun x hx => ?_
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact ⟨i.isLt, hi⟩
  · simp only [mem_filter, mem_univ, true_and] at hx
    exact ⟨⟨x, hx.1⟩, by simpa using hx.2, rfl⟩

/-- The others are in the second pile. -/
lemma marked_rest (hm : m ≤ N) (ρ : Deck N) : #{j : Fin (N - m) | (ρ ⟨m + j, by omega⟩ : ℕ) < m} = m - marked m ρ := by
  have all : #{i : Fin N | (ρ i : ℕ) < m} = m := by
    rw [card_equiv ρ (t := univ.filter fun i : Fin N => (i : ℕ) < m) fun i => by simp]
    exact card_first hm
  have split := card_filter_add_card_filter_not (s := univ.filter fun i : Fin N => (ρ i : ℕ) < m) fun i => (i : ℕ) < m
  rw [all, filter_filter, filter_filter] at split
  have a : marked m ρ = #{i : Fin N | (ρ i : ℕ) < m ∧ (i : ℕ) < m} := by unfold marked; congr 1; ext; simp [and_comm]
  have b : #{j : Fin (N - m) | (ρ ⟨m + j, by omega⟩ : ℕ) < m} = #{i : Fin N | (ρ i : ℕ) < m ∧ ¬(i : ℕ) < m} := by
    refine card_bij (fun j _ => ⟨m + j, by omega⟩) (fun j hj => ?_) (fun i _ j _ h => Fin.ext (by simpa using h)) fun x hx => ?_
    · simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact ⟨hj, by simp⟩
    · simp only [mem_filter, mem_univ, true_and] at hx
      have e : (⟨m + (x - m), by omega⟩ : Fin N) = x := Fin.ext (by simp; omega)
      exact ⟨⟨x - m, by omega⟩, by simp only [mem_filter, mem_univ, true_and, e]; exact hx.1, e⟩
  omega

/-- What a number `x` becomes on average: `a` marked cards leave, `b` come back. -/
noncomputable def moved (N m k x : ℕ) (g : ℕ → ℝ) : ℝ := (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
  (x.choose a * (m - x).choose (k - a) * ((m - x).choose b * (N - m - (m - x)).choose (k - b)) : ℕ) * g (x - a + b)) / (m.choose k * (N - m).choose k : ℕ)

/-- **An exchange after a perfect mix**, seen by the number. -/
lemma mix_marked (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (hs : ∑ i, caps N m i = N) (g : ℕ → ℝ) (ρ : Deck N) :
    mix hs 0 (mix hs 1 fun σ => g (marked m (fixedCutDeck hm hk0 hk1 σ))) ρ = moved N m k (marked m ρ) g := by
  let A₀ : Finset (Fin m) := {i | (ρ (Fin.castLE hm i) : ℕ) < m}
  let A₁ : Finset (Fin (N - m)) := {j | (ρ ⟨m + j, by omega⟩ : ℕ) < m}
  let B₀ : Finset (Fin m) := {i | m - k ≤ (i : ℕ)}
  let B₁ : Finset (Fin (N - m)) := {j | (j : ℕ) < k}
  have a₀ : #A₀ = marked m ρ := (marked_top hm ρ).symm
  have a₁ : #A₁ = m - marked m ρ := marked_rest hm ρ
  have b₁ : #B₁ = k := card_first hk1
  have b₀ : #B₀ = k := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) fun i => (i : ℕ) < m - k
    rw [card_first (Nat.sub_le m k), card_univ, Fintype.card_fin] at this
    simp only [not_lt] at this
    change #{i : Fin m | m - k ≤ (i : ℕ)} = k; omega
  have number : ∀ (q : Perm (Fin m)) (p : Perm (Fin (N - m))),
      marked m (fixedCutDeck hm hk0 hk1 (ρ * embedOneDeck N 2 (caps N m) hs 0 q * embedOneDeck N 2 (caps N m) hs 1 p)) =
        marked m ρ - #{i ∈ B₀ | q i ∈ A₀} + #{j ∈ B₁ | p j ∈ A₁} := fun q p => by
    rw [marked_top hm]
    have split := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)).filter fun i => (fixedCutDeck hm hk0 hk1
      (ρ * embedOneDeck N 2 (caps N m) hs 0 q * embedOneDeck N 2 (caps N m) hs 1 p) (Fin.castLE hm i) : ℕ) < m) fun i => (i : ℕ) < m - k
    rw [filter_filter, filter_filter] at split
    have app : ∀ σ x, fixedCutDeck hm hk0 hk1 σ x = σ (tpSwapCore N m k hm hk0 hk1 x) := fun _ _ => rfl
    have stay : #{i : Fin m | (fixedCutDeck hm hk0 hk1 (ρ * embedOneDeck N 2 (caps N m) hs 0 q * embedOneDeck N 2 (caps N m) hs 1 p) (Fin.castLE hm i) : ℕ) < m ∧
        (i : ℕ) < m - k} = #{i : Fin m | q i ∈ A₀ ∧ (i : ℕ) < m - k} := by
      congr 1; ext i
      simp only [mem_filter, mem_univ, true_and, and_congr_left_iff, A₀]
      intro hi
      rw [app, tpSwapCore_of_else _ _ _ _ _ _ (by simp; omega), Perm.mul_apply, Perm.mul_apply, embed_right_left hs p i hm]
      exact iff_of_eq (congrArg (fun x => (ρ x : ℕ) < m) (embed_left hs q i hm))
    have come : #{i : Fin m | (fixedCutDeck hm hk0 hk1 (ρ * embedOneDeck N 2 (caps N m) hs 0 q * embedOneDeck N 2 (caps N m) hs 1 p) (Fin.castLE hm i) : ℕ) < m ∧
        ¬(i : ℕ) < m - k} = #{j ∈ B₁ | p j ∈ A₁} := by
      symm
      refine card_bij (fun j hj => ⟨m - k + j, by have := (mem_filter.mp (mem_filter.mp hj).1).2; omega⟩) (fun j hj => ?_)
        (fun i _ j _ h => Fin.ext (by simpa using h)) fun i hi => ?_
      · simp only [mem_filter, mem_univ, true_and, B₁, A₁] at hj ⊢
        refine ⟨?_, by simp⟩
        rw [app, tpSwapCore_of_blockA _ _ _ _ _ _ (by simp; omega), Perm.mul_apply, Perm.mul_apply]
        have e : (⟨(Fin.castLE hm ⟨m - k + j, by omega⟩ : Fin N) + k, by simp; omega⟩ : Fin N) = ⟨m + j, by omega⟩ := Fin.ext (by simp; omega)
        rw [e, embed_right hs p j hm, embed_left_right hs q _ hm]; exact hj.2
      · simp only [mem_filter, mem_univ, true_and] at hi
        have lt := i.isLt
        refine ⟨⟨i - (m - k), by omega⟩, ?_, Fin.ext (by simp; omega)⟩
        have h := hi.1
        rw [app, tpSwapCore_of_blockA _ _ _ _ _ _ (by simp; omega), Perm.mul_apply, Perm.mul_apply] at h
        have e : (⟨(Fin.castLE hm i : Fin N) + k, by simp; omega⟩ : Fin N) = ⟨m + (⟨i - (m - k), by omega⟩ : Fin (N - m)), by simp; omega⟩ :=
          Fin.ext (by simp; omega)
        rw [e, embed_right hs p _ hm, embed_left_right hs q _ hm] at h
        simp only [mem_filter, mem_univ, true_and, B₁, A₁]
        exact ⟨by omega, h⟩
    have leave := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)).filter fun i => q i ∈ A₀) fun i => (i : ℕ) < m - k
    have full : #{i : Fin m | q i ∈ A₀} = #A₀ := card_equiv q fun i => by simp
    rw [filter_filter, filter_filter, full, a₀] at leave
    have same : #{i : Fin m | q i ∈ A₀ ∧ ¬(i : ℕ) < m - k} = #{i ∈ B₀ | q i ∈ A₀} := by
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and, B₀, not_lt]; exact and_comm
    rw [stay, come] at split
    rw [same] at leave
    omega
  have inner : ∀ q : Perm (Fin m), (avg fun p : Perm (Fin (N - m)) => g (marked m ρ - #{i ∈ B₀ | q i ∈ A₀} + #{j ∈ B₁ | p j ∈ A₁})) = _ := fun q =>
    avg_draw A₁ B₁ fun b => g (marked m ρ - #{i ∈ B₀ | q i ∈ A₀} + b)
  have outer := avg_draw A₀ B₀ fun a => (∑ b ∈ range (#B₁ + 1), ((#A₁).choose b * (N - m - #A₁).choose (#B₁ - b) : ℕ) * g (marked m ρ - a + b)) / (N - m).choose #B₁
  calc _ = avg fun q : Perm (Fin m) => avg fun p : Perm (Fin (N - m)) => g (marked m ρ - #{i ∈ B₀ | q i ∈ A₀} + #{j ∈ B₁ | p j ∈ A₁}) :=
        congrArg avg (funext fun q => congrArg avg (funext fun p => congrArg g (number q p)))
    _ = _ := (congrArg avg (funext inner)).trans outer
    _ = _ := by
      rw [a₀, a₁, b₀, b₁, moved, sum_div, sum_div]
      refine sum_congr rfl fun a _ => ?_
      push_cast
      rw [mul_div_assoc', div_div, mul_comm ((N - m).choose k : ℝ), mul_sum]
      refine congrArg (· / _) (sum_congr rfl fun b _ => by ring)

/-- Reordering a pile keeps the piles apart. -/
lemma embed_stays (hs : ∑ i, caps N m i = N) (hm : m ≤ N) (i : Fin 2) (q : Perm (Fin (caps N m i))) (x : Fin N) (hx : m ≤ (x : ℕ)) :
    m ≤ (embedOneDeck N 2 (caps N m) hs i q x : ℕ) := by
  have e : x = ⟨m + (⟨x - m, by omega⟩ : Fin (N - m)), by simp; omega⟩ := Fin.ext (by simp; omega)
  fin_cases i
  · change m ≤ (embedOneDeck N 2 (caps N m) hs 0 q x : ℕ); rw [e, embed_left_right hs q _ hm]; simp
  · change m ≤ (embedOneDeck N 2 (caps N m) hs 1 q x : ℕ); rw [e, embed_right hs q _ hm]; simp

/-! ### The chain -/

variable (hs : ∑ i, caps N m i = N)

lemma avg_mix (i : Fin 2) (f G : Deck N → ℝ) : (avg fun σ => f σ * mix hs i G σ) = avg fun σ => mix hs i f σ * G σ := by
  have inv : ∀ q, (embedOneDeck N 2 (caps N m) hs i q)⁻¹ = embedOneDeck N 2 (caps N m) hs i q⁻¹ := fun q => by
    rw [inv_eq_iff_mul_eq_one, ← embedOneDeck_mul, mul_inv_cancel, embedOneDeck_identity_one]
  have l : (avg fun σ => f σ * mix hs i G σ) = avg fun q => avg fun σ : Deck N => f σ * G (σ * embedOneDeck N 2 (caps N m) hs i q) := by
    rw [← avg_comm]; exact congrArg avg (funext fun σ => (avg_mul _ _).symm)
  have r : (avg fun σ => mix hs i f σ * G σ) = avg fun q => avg fun σ : Deck N => f (σ * embedOneDeck N 2 (caps N m) hs i q) * G σ := by
    rw [← avg_comm]
    refine congrArg avg (funext fun σ => ?_)
    rw [mul_comm]; refine (avg_mul _ _).symm.trans (congrArg avg (funext fun q => mul_comm _ _))
  rw [l, r, ← avg_equiv (Equiv.inv _) fun q => avg fun σ : Deck N => f (σ * embedOneDeck N 2 (caps N m) hs i q) * G σ]
  refine congrArg avg (funext fun q => ?_)
  change _ = avg fun σ : Deck N => f (σ * embedOneDeck N 2 (caps N m) hs i q⁻¹) * G σ
  rw [← avg_mul_right (embedOneDeck N 2 (caps N m) hs i q) fun σ : Deck N => f (σ * embedOneDeck N 2 (caps N m) hs i q⁻¹) * G σ]
  refine congrArg avg (funext fun σ => ?_)
  rw [← inv, mul_inv_cancel_right]

/-- How likely a deck is after `n` exchanges, as a multiple of uniform order, by its number. -/
noncomputable def odds (N m k : ℕ) : ℕ → ℕ → ℝ
  | 0, x => if x = m then N.choose m else 0
  | n + 1, x => moved N m k x (odds N m k n)

/-- The markedShare of uniform decks with number `x`. -/
noncomputable def markedShare (N m x : ℕ) : ℝ := (m.choose x * (N - m).choose (m - x) : ℕ) / N.choose m

lemma avg_marked (hm : m ≤ N) (g : ℕ → ℝ) : (avg fun σ : Deck N => g (marked m σ)) = ∑ x ∈ range (m + 1), markedShare N m x * g x := by
  have c : #{i : Fin N | (i : ℕ) < m} = m := card_first hm
  have := avg_draw {i : Fin N | (i : ℕ) < m} {i : Fin N | (i : ℕ) < m} g
  rw [c] at this
  refine Eq.trans (congrArg avg (funext fun σ => congrArg g ?_)) (this.trans ?_)
  · unfold marked; congr 1; ext i; simp
  · rw [sum_div]; exact sum_congr rfl fun x _ => by rw [markedShare]; ring

lemma marked_eq_all (hm : m ≤ N) (σ : Deck N) (h : marked m σ = m) (x : Fin N) (hx : m ≤ (x : ℕ)) : m ≤ (σ x : ℕ) := by
  have none := marked_rest hm σ
  rw [h, Nat.sub_self, card_eq_zero, filter_eq_empty_iff] at none
  have := none (mem_univ (⟨x - m, by omega⟩ : Fin (N - m)))
  have e : (⟨m + (x - m), by omega⟩ : Fin N) = x := Fin.ext (by simp; omega)
  simpa [e] using this

lemma marked_one (hm : m ≤ N) : marked m (1 : Deck N) = m := by
  unfold marked; simp only [Perm.one_apply, and_self]; exact card_first hm

/-- A mix from the sorted deck: all decks that keep the piles are alike. -/
lemma mix_start (hm : m ≤ N) (G : Deck N → ℝ) : mix hs 0 (mix hs 1 G) 1 = avg fun σ => odds N m k 0 (marked m σ) * G σ := by
  -- the mean of `1[number = m] · G` does not change if `G` is mixed, and the mixed `G` is constant there
  have const : ∀ σ : Deck N, marked m σ = m → mix hs 0 (mix hs 1 G) σ = mix hs 0 (mix hs 1 G) 1 := fun σ h => by
    obtain ⟨q, p, rfl⟩ := exists_both hs hm σ (marked_eq_all hm σ h)
    have second : ∀ τ : Deck N, mix hs 1 G (τ * embedOneDeck N 2 (caps N m) hs 1 p) = mix hs 1 G τ := fun τ =>
      (congrArg avg (funext fun b => congrArg G (by rw [embedOneDeck_mul]; rfl))).trans
        (avg_mul_left p fun b => G ((embedOneDeck N 2 (caps N m) hs 1 b).trans τ))
    refine Eq.trans (congrArg avg (funext fun a => ?_)) (avg_mul_left q fun a => mix hs 1 G ((embedOneDeck N 2 (caps N m) hs 0 a).trans 1))
    refine Eq.trans (congrArg (mix hs 1 G) ?_) (second ((embedOneDeck N 2 (caps N m) hs 0 (q * a)).trans 1))
    change embedOneDeck N 2 (caps N m) hs 0 q * embedOneDeck N 2 (caps N m) hs 1 p * embedOneDeck N 2 (caps N m) hs 0 a =
      1 * embedOneDeck N 2 (caps N m) hs 0 (q * a) * embedOneDeck N 2 (caps N m) hs 1 p
    rw [mul_assoc, ← embed_comm hs hm, embedOneDeck_mul, one_mul, mul_assoc]
  have move : (avg fun σ => odds N m k 0 (marked m σ) * mix hs 0 (mix hs 1 G) σ) = avg fun σ => odds N m k 0 (marked m σ) * G σ := by
    rw [avg_mix, avg_mix]
    refine congrArg avg (funext fun σ => congrArg (· * G σ) ?_)
    have still : ∀ i, mix hs i (fun σ => odds N m k 0 (marked m σ)) = fun σ => odds N m k 0 (marked m σ) := fun i => funext fun σ => by
      exact (congrArg avg (funext fun q => congrArg (odds N m k 0) (marked_keeps (fun x hx => embed_stays hs hm i q x hx) σ))).trans (avg_same _)
    rw [still 0, still 1]
  rw [← move]
  have pos : (0 : ℝ) < N.choose m := by exact_mod_cast Nat.choose_pos hm
  calc _ = (avg fun σ : Deck N => odds N m k 0 (marked m σ)) * mix hs 0 (mix hs 1 G) 1 := by
        rw [avg_marked hm, sum_eq_single_of_mem m (by simp) fun x _ hx => by simp [odds, hx]]
        simp [odds, markedShare, pos.ne']
    _ = _ := by
      rw [mul_comm, ← avg_mul]
      refine congrArg avg (funext fun σ => ?_)
      by_cases h : marked m σ = m
      · rw [const σ h, mul_comm]
      · simp [odds, h]

section Rounds

variable (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)

lemma avg_fixed (F : Deck N → ℝ) : avg (fun σ => F (fixedCutDeck hm hk0 hk1 σ)) = avg F := avg_mul_right (twoPileSwap N m k hm hk0 hk1) F

/-- **After `n` exchanges the number decides how likely a deck is.** -/
theorem rounds_odds (n : ℕ) (G : Deck N → ℝ) :
    (fun F => mix hs 0 (mix hs 1 fun σ => F (fixedCutDeck hm hk0 hk1 σ)))^[n] (mix hs 0 (mix hs 1 G)) 1 = avg fun σ => odds N m k n (marked m σ) * G σ := by
  induction n generalizing G with
  | zero => exact mix_start hs hm G
  | succ n ih =>
    rw [iterate_succ_apply, ih fun σ => mix hs 0 (mix hs 1 G) (fixedCutDeck hm hk0 hk1 σ),
      ← avg_fixed hm hk0 hk1 fun σ => odds N m k n (marked m σ) * mix hs 0 (mix hs 1 G) (fixedCutDeck hm hk0 hk1 σ)]
    simp only [fixedCutDeck_involutive hm hk0 hk1]
    rw [avg_mix, avg_mix, ← mix_comm hs hm]
    exact congrArg avg (funext fun σ => congrArg (· * G σ) (mix_marked hm hk0 hk1 hs _ σ))

include hm hk0 hk1 in
/-- An exchange takes `x` to `y` as often as `y` to `x`. -/
lemma markedShare_moved (f g : ℕ → ℝ) : ∑ x ∈ range (m + 1), markedShare N m x * (f x * moved N m k x g) = ∑ x ∈ range (m + 1), markedShare N m x * (moved N m k x f * g x) := by
  have hs : ∑ i, caps N m i = N := by simp [Fin.sum_univ_two, caps]; omega
  have half : ∀ f g : ℕ → ℝ, ∑ x ∈ range (m + 1), markedShare N m x * (f x * moved N m k x g) =
      avg fun σ : Deck N => f (marked m σ) * g (marked m (fixedCutDeck hm hk0 hk1 σ)) := fun f g => by
    rw [← avg_marked hm fun x => f x * moved N m k x g]
    simp only [← mix_marked hm hk0 hk1 hs]
    rw [avg_mix, avg_mix]
    refine congrArg avg (funext fun σ => congrArg (· * _) ?_)
    have still : ∀ i, mix hs i (fun σ => f (marked m σ)) = fun σ => f (marked m σ) := fun i => funext fun σ => by
      refine (congrArg avg (funext fun q => congrArg f (marked_keeps (fun x hx => embed_stays hs hm i q x hx) σ))).trans (avg_same _)
    rw [still 0, still 1]
  rw [half, ← avg_fixed hm hk0 hk1]
  simp only [fixedCutDeck_involutive hm hk0 hk1]
  simp only [mul_comm (moved N m k _ f), half g f]
  exact congrArg avg (funext fun σ => mul_comm _ _)

include hm hk0 hk1 in
/-- The chain on counts is the walk of the number. -/
lemma counts_odds (n : ℕ) (g : ℕ → ℝ) : ∑ y ∈ range (m + 1), ((countStep N m k)^[n] (countStart m) y : ℝ) * g y =
    (swapDraws N m k : ℝ) ^ n * ∑ x ∈ range (m + 1), markedShare N m x * (odds N m k n x * g x) := by
  have pos : (0 : ℝ) < N.choose m := by exact_mod_cast Nat.choose_pos hm
  have posD : (0 : ℝ) < swapDraws N m k := by exact_mod_cast Nat.mul_pos (Nat.choose_pos hk0) (Nat.choose_pos hk1)
  induction n generalizing g with
  | zero =>
    rw [sum_eq_single_of_mem m (by simp) fun x _ hx => by simp [countStart, hx],
      sum_eq_single_of_mem m (by simp) fun x _ hx => by simp [odds, hx]]
    simp [countStart, odds, markedShare, pos.ne']
  | succ n ih =>
    have step : ∀ v : ℕ → ℕ, ∑ y ∈ range (m + 1), (countStep N m k v y : ℝ) * g y = swapDraws N m k * ∑ x ∈ range (m + 1), (v x : ℝ) * moved N m k x g := fun v => by
      simp only [countStep, Nat.cast_sum, Nat.cast_mul, sum_mul]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun x hx => ?_
      simp only [mul_assoc]
      rw [← mul_sum, sum_swapWays (Nat.lt_succ_iff.mp (mem_range.mp hx)), moved]
      change _ = (swapDraws N m k : ℝ) * (_ * (_ / (swapDraws N m k : ℝ)))
      field_simp
    rw [iterate_succ_apply', step, ih, markedShare_moved hm hk0 hk1, pow_succ]
    simp only [odds]; ring

include hs hm hk0 hk1 in
lemma odds_mean (n : ℕ) : (avg fun σ : Deck N => odds N m k n (marked m σ)) = 1 := by
  have flat : ∀ i, mix hs i (fun _ : Deck N => (1 : ℝ)) = fun _ => 1 := fun i => funext fun _ => avg_same _
  have all : ∀ n, (fun F => mix hs 0 (mix hs 1 fun σ => F (fixedCutDeck hm hk0 hk1 σ)))^[n] (fun _ : Deck N => (1 : ℝ)) = fun _ => 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply, flat 1, flat 0, ih]
  have := rounds_odds hs hm hk0 hk1 n fun _ => 1
  rw [flat 1, flat 0, all] at this
  simpa using this.symm

/-- **The distance of the deck is that of the number.** -/
theorem urns_near (n : ℕ) {G : Deck N → ℝ} {w : ℝ} (hG : Within w G) (σ : Deck N) :
    |(fun F => mix hs 0 (mix hs 1 fun σ => F (fixedCutDeck hm hk0 hk1 σ)))^[n] (mix hs 0 (mix hs 1 G)) σ - avg G| ≤ w * (exchangeChainTV N m k n : ℚ) := by
  have posD : (0 : ℝ) < swapDraws N m k := by exact_mod_cast Nat.mul_pos (Nat.choose_pos hk0) (Nat.choose_pos hk1)
  -- start from `σ` instead of the sorted deck
  have shift : ∀ F : Deck N → ℝ, (fun F => mix hs 0 (mix hs 1 fun σ => F (fixedCutDeck hm hk0 hk1 σ)))^[n] (mix hs 0 (mix hs 1 F)) σ =
      (fun F => mix hs 0 (mix hs 1 fun σ => F (fixedCutDeck hm hk0 hk1 σ)))^[n] (mix hs 0 (mix hs 1 fun τ => F (σ * τ))) 1 := fun F => by
    have go : ∀ (n : ℕ) (H : Deck N → ℝ), (fun τ => (fun F => mix hs 0 (mix hs 1 fun σ => F (fixedCutDeck hm hk0 hk1 σ)))^[n] H (σ * τ)) =
        (fun F => mix hs 0 (mix hs 1 fun σ => F (fixedCutDeck hm hk0 hk1 σ)))^[n] fun τ => H (σ * τ) := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => intro H; rw [iterate_succ_apply, iterate_succ_apply, ih]; rfl
    exact (congrArg _ (mul_one σ)).symm.trans (congrFun (go n _) 1)
  have hG' : Within w fun τ => G (σ * τ) := hG.comp _
  rw [shift, ← avg_mul_left σ G]
  generalize (fun τ => G (σ * τ)) = H at hG' ⊢
  rw [rounds_odds]
  -- the likelihood ratio has mean 1
  have point : ∀ y ∈ range (m + 1), markedShare N m y * odds N m k n y = (countStep N m k)^[n] (countStart m) y / (swapDraws N m k : ℝ) ^ n := fun y hy => by
    have := counts_odds hm hk0 hk1 n fun x => if x = y then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', hy, ite_true] at this
    rw [this]; field_simp
  have one := odds_mean hs hm hk0 hk1 n
  obtain ⟨lo, h⟩ := hG'
  have e : (avg fun σ => odds N m k n (marked m σ) * H σ) - avg H = avg fun σ => (odds N m k n (marked m σ) - 1) * (H σ - (lo + w / 2)) := by
    have : (fun σ => (odds N m k n (marked m σ) - 1) * (H σ - (lo + w / 2))) =
        fun σ => (odds N m k n (marked m σ) * H σ - H σ) - (lo + w / 2) * (odds N m k n (marked m σ) - 1) := funext fun σ => by ring
    
    have sub : ∀ f g : Deck N → ℝ, avg (fun σ => f σ - g σ) = avg f - avg g := fun f g => by simp only [avg, sum_sub_distrib, sub_div]
    rw [this, sub, sub, avg_mul, sub, one, avg_same]; ring
  rw [e]
  refine (abs_avg_le _).trans ((avg_le_avg fun σ => ?_ : _ ≤ avg fun σ => w / 2 * |odds N m k n (marked m σ) - 1|).trans (le_of_eq ?_))
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(h σ).1], by linarith [(h σ).2]⟩) (abs_nonneg _)
  · rw [avg_mul, avg_marked hm fun x => |odds N m k n x - 1|, exchangeChainTV]
    push_cast
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine congrArg (fun z => w * (z / 2)) (sum_congr rfl fun y hy => ?_)
    have s0 : 0 ≤ markedShare N m y := by unfold markedShare; positivity
    
    have pull : markedShare N m y * |odds N m k n y - 1| = |markedShare N m y * (odds N m k n y - 1)| := by rw [abs_mul, abs_of_nonneg s0]
    rw [pull, mul_sub, point y hy, mul_one, markedShare]
    push_cast; rfl

end Rounds

end Shufflemath.HumanTime
