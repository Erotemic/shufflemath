module

public import Shufflemath.FiniteDeck.SingleRiffleLaw
public import Mathlib.Tactic

@[expose] public section

/-!
# Single-card position marginal of the single riffle law

The single riffle law `singleRiffleLaw s` — the pushforward of the uniform
word law on `Fin s → Bool` along the one-pass destination permutation — has
an exact single-card position marginal at every deck size:

`Dist.mass ((singleRiffleLaw s).map (fun d => d x)) y
  = (Nat.choose (x : Nat) (y : Nat) : Rat) / 2 ^ ((x : Nat) + 1)
    + (Nat.choose (s - 1 - (x : Nat)) (s - 1 - (y : Nat)) : Rat) / 2 ^ (s - (x : Nat))`.

The statement is guard-free: `Nat.choose`'s zero semantics absorb the
out-of-range branches (`Nat.choose x y = 0` for `y > x`, and
`Nat.choose (s - 1 - x) (s - 1 - y) = 0` for `y < x`).

The proof is a structural induction on the deck size driven by the snoc
decomposition of words (`Fin.snoc`): the counting backbone is
`card_words_cutOf` (fibers of the cut count are binomial),
`card_words_lCount` (fibers of the left count are binomial), and
`card_words_destR` (joint destination-count fibers, via the suffix-zero
recursion `suffixZeros_snoc_castSucc`), assembled with the last-symbol
split `card_split_bool` and the bridge `cutOf_add_rCount_eq` between
destination counts and cut counts.

This is the foundational exact-projection fact for the marginal-exclusion
strategy (the F2 "cheap exact projections" toolkit in the human-time
planner roadmap): it scales to arbitrary deck size `s`, unlike
finite-exhaustive TV certificates.
-/

open Finset
open scoped BigOperators

namespace Shufflemath.FiniteDeck

/-! ### Unfolding equations for the repo counting functions -/

lemma cutOf_eq (n : Nat) (w : Fin n → Bool) :
    cutOf n w = (univ.filter (fun a : Fin n => ¬ w a = true)).card := rfl

lemma rCount_eq (n : Nat) (w : Fin n → Bool) (i : Fin n) :
    rCount n w i = (univ.filter (fun j : Fin n => w j = true ∧ (j : Nat) < (i : Nat))).card := rfl

lemma lCount_eq (n : Nat) (w : Fin n → Bool) (i : Fin n) :
    lCount n w i = (univ.filter (fun j : Fin n => ¬ w j = true ∧ (j : Nat) < (i : Nat))).card := rfl

/-! ### Filter-as-sum infrastructure -/

lemma card_filter_sum (n : Nat) (q : Fin n → Prop) [DecidablePred q] :
    (univ.filter q).card = ∑ k : Fin n, if q k then (1 : Nat) else 0 :=
  (Finset.sum_boole q (univ : Finset (Fin n))).symm

/-! ### cutOf: the zero count, and its snoc behaviour -/

lemma cutOf_zero (u : Fin 0 → Bool) : cutOf 0 u = 0 := by
  rw [cutOf_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun k _ => k.elim0

lemma cutOf_snoc (n : Nat) (u : Fin n → Bool) (b : Bool) :
    cutOf (n + 1) (Fin.snoc u b) = cutOf n u + if b = true then 0 else 1 := by
  rw [cutOf_eq, cutOf_eq, card_filter_sum, card_filter_sum, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  cases b <;> simp

/-! ### The snoc split infrastructure -/

lemma snoc_comp_castSucc_eq (w : Fin (n + 1) → Bool) (b : Bool) (h : w (Fin.last n) = b) :
    Fin.snoc (w ∘ Fin.castSucc) b = w := by
  funext i
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with h' | h'
  · have hi : i = Fin.castSucc ⟨i.val, h'⟩ := by
      apply Fin.ext
      simp
    rw [hi]
    simp only [Fin.snoc_castSucc, Function.comp_apply]
  · have hi : i = Fin.last n := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    rw [hi, Fin.snoc_last, h]

lemma card_congr_snoc_last (n : Nat) (P : (Fin (n + 1) → Bool) → Prop) [DecidablePred P] (b : Bool) :
    Fintype.card {w : Fin (n + 1) → Bool // P w ∧ w (Fin.last n) = b}
      = Fintype.card {u : Fin n → Bool // P (Fin.snoc u b)} := by
  apply Fintype.card_congr
  refine
    { toFun := fun w => ⟨w.val ∘ Fin.castSucc, ?_⟩
      invFun := fun u => ⟨Fin.snoc u.val b, ⟨u.prop, by simp⟩⟩
      left_inv := fun w => Subtype.ext (snoc_comp_castSucc_eq w.val b w.2.2)
      right_inv := fun u => Subtype.ext ?_ }
  · have hseq : Fin.snoc (w.val ∘ Fin.castSucc) b = w.val :=
      snoc_comp_castSucc_eq w.val b w.2.2
    rw [hseq]
    exact w.2.1
  · exact Fin.snoc_comp_castSucc

lemma card_split_bool (α : Type*) [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (f : α → Bool) :
    Fintype.card {x : α // P x}
      = Fintype.card {x // P x ∧ f x = true} + Fintype.card {x // P x ∧ f x = false} := by
  rw [Fintype.card_subtype P, Fintype.card_subtype (fun x => P x ∧ f x = true),
    Fintype.card_subtype (fun x => P x ∧ f x = false)]
  have hunion : (univ : Finset α).filter P
      = (univ.filter (fun x => P x ∧ f x = true))
        ∪ (univ.filter (fun x => P x ∧ f x = false)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases h : f x = true
    · simp [h]
    · simp [h]
  have hdisj : Disjoint ((univ : Finset α).filter (fun x => P x ∧ f x = true))
      ((univ : Finset α).filter (fun x => P x ∧ f x = false)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : f x = true := (Finset.mem_filter.mp hx1).2.2
    have h2 : f x = false := (Finset.mem_filter.mp hx2).2.2
    rw [h1] at h2
    simp at h2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

lemma card_congr_subtype {α : Type*} [Fintype α] {Q Q' : α → Prop}
    [DecidablePred Q] [DecidablePred Q'] (h : ∀ a, Q a ↔ Q' a) :
    Fintype.card {a : α // Q a} = Fintype.card {a : α // Q' a} :=
  Fintype.card_congr
    { toFun := fun a => ⟨a.val, (h a).mp a.prop⟩
      invFun := fun a => ⟨a.val, (h a).mpr a.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### The binomial count for cutOf -/

lemma card_words_cutOf : ∀ (n y : Nat),
    Fintype.card {u : Fin n → Bool // cutOf n u = y} = Nat.choose n y := by
  intro n
  induction n with
  | zero =>
    intro y
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have hcard : Fintype.card {u : Fin 0 → Bool // cutOf 0 u = 0} = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨fun i => i.elim0, cutOf_zero _⟩, ?_⟩
        intro b
        exact Subtype.ext (funext fun i => i.elim0)
      rw [hcard]
      simp
    · have hempty : Fintype.card {u : Fin 0 → Bool // cutOf 0 u = y} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun u => by
          have h := u.prop
          rw [cutOf_zero u] at h
          omega⟩
      rw [hempty, Nat.choose_eq_zero_of_lt hy]
  | succ n ih =>
    intro y
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have hsplit := card_split_bool (Fin (n + 1) → Bool)
        (fun u => cutOf (n + 1) u = 0) (fun u => u (Fin.last n))
      rw [hsplit]
      have h1 : Fintype.card
          {u : Fin (n + 1) → Bool // cutOf (n + 1) u = 0 ∧ u (Fin.last n) = true}
          = Fintype.card {v : Fin n → Bool // cutOf n v = 0} := by
        rw [card_congr_snoc_last n _ true]
        apply card_congr_subtype
        intro v
        simp [cutOf_snoc]
      have h2 : Fintype.card
          {u : Fin (n + 1) → Bool // cutOf (n + 1) u = 0 ∧ u (Fin.last n) = false}
          = 0 := by
        rw [card_congr_snoc_last n _ false, Fintype.card_eq_zero_iff]
        exact ⟨fun v => by
          have h := v.prop
          simp [cutOf_snoc] at h⟩
      rw [h1, h2, ih 0]
      simp
    · obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have hsplit := card_split_bool (Fin (n + 1) → Bool)
        (fun u => cutOf (n + 1) u = y' + 1) (fun u => u (Fin.last n))
      rw [hsplit]
      have h1 : Fintype.card
          {u : Fin (n + 1) → Bool // cutOf (n + 1) u = y' + 1 ∧ u (Fin.last n) = true}
          = Fintype.card {v : Fin n → Bool // cutOf n v = y' + 1} := by
        rw [card_congr_snoc_last n _ true]
        apply card_congr_subtype
        intro v
        simp [cutOf_snoc]
      have h2 : Fintype.card
          {u : Fin (n + 1) → Bool // cutOf (n + 1) u = y' + 1 ∧ u (Fin.last n) = false}
          = Fintype.card {v : Fin n → Bool // cutOf n v = y'} := by
        rw [card_congr_snoc_last n _ false]
        apply card_congr_subtype
        intro v
        constructor
        · rintro h1
          rw [cutOf_snoc] at h1
          simp at h1
          omega
        · intro h1
          rw [cutOf_snoc, h1]
          simp
      rw [h1, h2, ih (y' + 1), ih y', Nat.choose_succ_succ']
      omega

/-! ### lCount transport and the L count -/

lemma lCount_snoc_castSucc (n : Nat) (u : Fin n → Bool) (b : Bool) (j : Fin n) :
    lCount (n + 1) (Fin.snoc u b) (Fin.castSucc j) = lCount n u j := by
  rw [lCount_eq, lCount_eq, card_filter_sum, card_filter_sum, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last]
  simp

lemma lCount_snoc_last (n : Nat) (u : Fin n → Bool) (b : Bool) :
    lCount (n + 1) (Fin.snoc u b) (Fin.last n) = cutOf n u := by
  rw [lCount_eq, cutOf_eq, card_filter_sum, card_filter_sum, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last]
  have hlt : ∀ i : Fin n, (i : Nat) < (Fin.last n : Nat) := by
    intro i
    simp only [Fin.val_last]
    exact i.isLt
  have hnot : ¬ ((Fin.last n : Nat) < (Fin.last n : Nat)) := Nat.lt_irrefl _
  simp only [hlt, and_true, hnot, and_false, ite_false, add_zero]

lemma card_words_lCount : ∀ (n : Nat) (j : Fin n) (y : Nat),
    Fintype.card {w : Fin n → Bool // w j = false ∧ lCount n w j = y}
      = Nat.choose (j : Nat) y * 2 ^ (n - 1 - (j : Nat)) := by
  intro n
  induction n with
  | zero => intro j y; exact j.elim0
  | succ n ih =>
    intro j y
    have hcases : (j : Nat) < n ∨ (j : Nat) = n := by
      have := j.isLt
      omega
    rcases hcases with hj | hj
    · obtain ⟨j', hj'⟩ : ∃ j' : Fin n, Fin.castSucc j' = j := ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
      subst hj'
      have hsplit := card_split_bool (Fin (n + 1) → Bool)
        (fun w => w (Fin.castSucc j') = false ∧ lCount (n + 1) w (Fin.castSucc j') = y)
        (fun w => w (Fin.last n))
      rw [hsplit]
      have h1 : Fintype.card
          {w : Fin (n + 1) → Bool // (w (Fin.castSucc j') = false
            ∧ lCount (n + 1) w (Fin.castSucc j') = y) ∧ w (Fin.last n) = true}
          = Fintype.card {v : Fin n → Bool // v j' = false ∧ lCount n v j' = y} := by
        rw [card_congr_snoc_last n _ true]
        apply card_congr_subtype
        intro v
        simp [Fin.snoc_castSucc, lCount_snoc_castSucc]
      have h2 : Fintype.card
          {w : Fin (n + 1) → Bool // (w (Fin.castSucc j') = false
            ∧ lCount (n + 1) w (Fin.castSucc j') = y) ∧ w (Fin.last n) = false}
          = Fintype.card {v : Fin n → Bool // v j' = false ∧ lCount n v j' = y} := by
        rw [card_congr_snoc_last n _ false]
        apply card_congr_subtype
        intro v
        simp [Fin.snoc_castSucc, lCount_snoc_castSucc]
      rw [h1, h2, ih j' y]
      simp only [Fin.val_castSucc]
      have hp : n + 1 - 1 - (j' : Nat) = (n - 1 - (j' : Nat)) + 1 := by
        have := j'.isLt
        omega
      rw [hp, pow_succ]
      ring
    · have hj2 : j = Fin.last n := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      subst hj2
      have hcomm : Fintype.card {w : Fin (n + 1) → Bool // w (Fin.last n) = false
          ∧ lCount (n + 1) w (Fin.last n) = y}
          = Fintype.card {w : Fin (n + 1) → Bool // lCount (n + 1) w (Fin.last n) = y
              ∧ w (Fin.last n) = false} := by
        apply card_congr_subtype
        intro w
        exact and_comm
      rw [hcomm, card_congr_snoc_last n _ false]
      have hprop : ∀ v : Fin n → Bool,
          lCount (n + 1) (Fin.snoc v false) (Fin.last n) = y ↔ cutOf n v = y := by
        intro v
        rw [lCount_snoc_last]
      rw [card_congr_subtype hprop, card_words_cutOf n y]
      simp [Fin.val_last]

/-! ### Suffix zeros -/

def suffixZeros (n : Nat) (w : Fin n → Bool) (x : Fin n) : Nat :=
  (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat) ∧ ¬ w k = true)).card

lemma suffixZeros_eq (n : Nat) (w : Fin n → Bool) (x : Fin n) :
    suffixZeros n w x
      = (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat) ∧ ¬ w k = true)).card := rfl

lemma suffixZeros_last (n : Nat) (w : Fin (n + 1) → Bool) :
    suffixZeros (n + 1) w (Fin.last n) = 0 := by
  rw [suffixZeros_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ h
  have h1 := h.1
  have h2 : (Fin.last n : Nat) = n := rfl
  have hk : (k : Nat) < n + 1 := k.isLt
  omega

lemma suffixZeros_snoc_castSucc (n : Nat) (u : Fin n → Bool) (b : Bool) (x : Fin n) :
    suffixZeros (n + 1) (Fin.snoc u b) (Fin.castSucc x)
      = suffixZeros n u x + if b = true then 0 else 1 := by
  rw [suffixZeros_eq, suffixZeros_eq, card_filter_sum, card_filter_sum, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last]
  have hlt : ∀ i : Fin n, (i : Nat) < (Fin.last n : Nat) := by
    intro i
    simp only [Fin.val_last]
    exact i.isLt
  simp only [hlt]
  cases b <;> simp

lemma card_filter_lt_Fin (n : Nat) (x : Fin n) :
    ((univ : Finset (Fin n)).filter (fun k : Fin n => (k : Nat) < (x : Nat))).card = (x : Nat) := by
  classical
  let ibij : (k : Fin n) → k ∈ (univ : Finset (Fin n)).filter (fun k : Fin n => (k : Nat) < (x : Nat))
      → Fin (x : Nat) :=
    fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩
  have hbij : ((univ : Finset (Fin n)).filter (fun k : Fin n => (k : Nat) < (x : Nat))).card
      = (Finset.univ : Finset (Fin (x : Nat))).card := by
    apply Finset.card_bij ibij
    · intro k _
      exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ h
      have hv : (ibij a₁ ha₁).val = (ibij a₂ ha₂).val := congrArg Fin.val h
      exact Fin.ext hv
    · intro b _
      refine ⟨⟨b.val, by
        have hb := b.isLt
        have hx := x.isLt
        omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact b.isLt
      · apply Fin.ext
        rfl
  rw [hbij]
  simp

lemma suffixZeros_le (n : Nat) (v : Fin n → Bool) (x : Fin n) :
    suffixZeros n v x ≤ n - 1 - (x : Nat) := by
  rw [suffixZeros_eq]
  have hA : ((univ : Finset (Fin n)).filter (fun k : Fin n => (k : Nat) < (x : Nat))).card = (x : Nat) :=
    card_filter_lt_Fin n x
  have hB : ({x} : Finset (Fin n)).card = 1 := Finset.card_singleton x
  have hpart : (univ : Finset (Fin n))
      = (univ.filter (fun k : Fin n => (k : Nat) < (x : Nat)))
        ∪ ({x} : Finset (Fin n)) ∪ (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat))) := by
    ext k
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_filter, true_and]
    by_cases h1 : (k : Nat) < (x : Nat)
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : (k : Nat) = (x : Nat)
      · exact Or.inl (Or.inr (Fin.ext h2))
      · have h3 : (x : Nat) < (k : Nat) := by omega
        exact Or.inr h3
  have hdisj1 : Disjoint (univ.filter (fun k : Fin n => (k : Nat) < (x : Nat))) ({x} : Finset (Fin n)) :=
    Finset.disjoint_left.mpr (fun k hk1 hk2 => by
      have h1 := (Finset.mem_filter.mp hk1).2
      have h2 : k = x := Finset.mem_singleton.mp hk2
      subst h2
      omega)
  have hdisj2 : Disjoint (univ.filter (fun k : Fin n => (k : Nat) < (x : Nat)) ∪ ({x} : Finset (Fin n)))
      (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat))) :=
    Finset.disjoint_left.mpr (fun k hk1 hk2 => by
      have h2 := (Finset.mem_filter.mp hk2).2
      rcases Finset.mem_union.mp hk1 with h1 | h1
      · have h1' := (Finset.mem_filter.mp h1).2
        omega
      · have h2' : k = x := Finset.mem_singleton.mp h1
        subst h2'
        omega)
  have hsum : ((univ.filter (fun k : Fin n => (k : Nat) < (x : Nat))).card
      + ({x} : Finset (Fin n)).card
      + (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat))).card)
      = n := by
    have h1 : ((univ.filter (fun k : Fin n => (k : Nat) < (x : Nat))).card
        + ({x} : Finset (Fin n)).card
        + (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat))).card)
        = ((univ.filter (fun k : Fin n => (k : Nat) < (x : Nat))) ∪ ({x} : Finset (Fin n))).card
          + (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat))).card := by
      rw [← Finset.card_union_of_disjoint hdisj1]
    have h2 : ((univ.filter (fun k : Fin n => (k : Nat) < (x : Nat))) ∪ ({x} : Finset (Fin n))).card
        + (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat))).card
        = ((univ.filter (fun k : Fin n => (k : Nat) < (x : Nat)))
            ∪ ({x} : Finset (Fin n))
            ∪ (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat)))).card := by
      rw [← Finset.card_union_of_disjoint hdisj2]
    rw [h1, h2, ← hpart]
    simp
  have hsub : (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat) ∧ ¬ v k = true))
      ⊆ (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat))) := by
    intro k hk
    have h1 := (Finset.mem_filter.mp hk).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩
  have hle := Finset.card_le_card hsub
  omega

/-! ### The R count -/

lemma card_words_destR : ∀ (n : Nat) (x : Fin n) (y : Nat), y < n →
    Fintype.card {w : Fin n → Bool // w x = true ∧ (x : Nat) + suffixZeros n w x = y}
      = Nat.choose (n - 1 - (x : Nat)) (n - 1 - y) * 2 ^ (x : Nat) := by
  intro n
  induction n with
  | zero => intro x y hy; exact x.elim0
  | succ n ih =>
    intro x y hy
    have hcases : (x : Nat) < n ∨ (x : Nat) = n := by
      have := x.isLt
      omega
    rcases hcases with hx | hx
    · obtain ⟨x', hx'⟩ : ∃ x' : Fin n, Fin.castSucc x' = x := ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
      subst hx'
      simp only [Fin.val_castSucc]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        exact x'.elim0
      · have hsplit := card_split_bool (Fin (n + 1) → Bool)
          (fun w => w (Fin.castSucc x') = true
            ∧ (x' : Nat) + suffixZeros (n + 1) w (Fin.castSucc x') = y)
          (fun w => w (Fin.last n))
        rw [hsplit]
        rcases Nat.eq_zero_or_pos y with rfl | hy1
        · -- y = 0
          have h1 : Fintype.card
              {w : Fin (n + 1) → Bool // (w (Fin.castSucc x') = true
                ∧ (x' : Nat) + suffixZeros (n + 1) w (Fin.castSucc x') = 0)
                ∧ w (Fin.last n) = true}
              = Fintype.card {v : Fin n → Bool // v x' = true
                  ∧ (x' : Nat) + suffixZeros n v x' = 0} := by
            rw [card_congr_snoc_last n _ true]
            apply card_congr_subtype
            intro v
            simp [Fin.snoc_castSucc, suffixZeros_snoc_castSucc]
          have h2 : Fintype.card
              {w : Fin (n + 1) → Bool // (w (Fin.castSucc x') = true
                ∧ (x' : Nat) + suffixZeros (n + 1) w (Fin.castSucc x') = 0)
                ∧ w (Fin.last n) = false}
              = 0 := by
            rw [card_congr_snoc_last n _ false, Fintype.card_eq_zero_iff]
            exact ⟨fun v => by
              have hB := v.prop.2
              simp [suffixZeros_snoc_castSucc] at hB⟩
          rw [h1, h2, ih x' 0 (by omega)]
          have hC : Nat.choose (n - 1 - (x' : Nat)) (n - 1 - 0)
              = Nat.choose (n - (x' : Nat)) n := by
            rcases Nat.eq_zero_or_pos (x' : Nat) with h0 | h0
            · simp only [h0, Nat.sub_zero, Nat.choose_self]
            · rw [Nat.choose_eq_zero_of_lt (show n - 1 - (x' : Nat) < n - 1 - 0 by omega),
                  Nat.choose_eq_zero_of_lt (show n - (x' : Nat) < n by omega)]
          rw [hC]
          have e1 : n + 1 - 1 - (x' : Nat) = n - (x' : Nat) := by omega
          have e2 : n + 1 - 1 - 0 = n := by omega
          rw [e1, e2]
          simp
        · rcases Nat.eq_or_lt_of_le (by omega : y ≤ n) with hy2 | hy2
          · -- y = n
            rw [hy2]
            have h1 : Fintype.card
                {w : Fin (n + 1) → Bool // (w (Fin.castSucc x') = true
                  ∧ (x' : Nat) + suffixZeros (n + 1) w (Fin.castSucc x') = n)
                  ∧ w (Fin.last n) = true}
                = 0 := by
              rw [card_congr_snoc_last n _ true, Fintype.card_eq_zero_iff]
              exact ⟨fun v => by
                have hsz : suffixZeros (n + 1) (Fin.snoc v true) (Fin.castSucc x')
                    = suffixZeros n v x' := by
                  rw [suffixZeros_snoc_castSucc]
                  simp
                have hle := suffixZeros_le n v x'
                have hx'lt : (x' : Nat) < n := x'.isLt
                have hB : (x' : Nat)
                    + suffixZeros (n + 1) (Fin.snoc v true) (Fin.castSucc x') = n := v.prop.2
                rw [hsz] at hB
                omega⟩
            have h2 : Fintype.card
                {w : Fin (n + 1) → Bool // (w (Fin.castSucc x') = true
                  ∧ (x' : Nat) + suffixZeros (n + 1) w (Fin.castSucc x') = n)
                  ∧ w (Fin.last n) = false}
                = Fintype.card {v : Fin n → Bool // v x' = true
                    ∧ (x' : Nat) + suffixZeros n v x' = n - 1} := by
              rw [card_congr_snoc_last n _ false]
              apply card_congr_subtype
              intro v
              simp [Fin.snoc_castSucc, suffixZeros_snoc_castSucc]
              intro _
              constructor <;> intro h2 <;> omega
            rw [h1, h2, ih x' (n - 1) (by omega)]
            have e1 : n - 1 - (n - 1) = 0 := by omega
            have e2 : n + 1 - 1 - (x' : Nat) = n - (x' : Nat) := by omega
            have e3 : n + 1 - 1 - n = 0 := by omega
            rw [e1, e2, e3]
            simp
          · -- 1 ≤ y < n
            have h1 : Fintype.card
                {w : Fin (n + 1) → Bool // (w (Fin.castSucc x') = true
                  ∧ (x' : Nat) + suffixZeros (n + 1) w (Fin.castSucc x') = y)
                  ∧ w (Fin.last n) = true}
                = Fintype.card {v : Fin n → Bool // v x' = true
                    ∧ (x' : Nat) + suffixZeros n v x' = y} := by
              rw [card_congr_snoc_last n _ true]
              apply card_congr_subtype
              intro v
              simp [Fin.snoc_castSucc, suffixZeros_snoc_castSucc]
            have h2 : Fintype.card
                {w : Fin (n + 1) → Bool // (w (Fin.castSucc x') = true
                  ∧ (x' : Nat) + suffixZeros (n + 1) w (Fin.castSucc x') = y)
                  ∧ w (Fin.last n) = false}
                = Fintype.card {v : Fin n → Bool // v x' = true
                    ∧ (x' : Nat) + suffixZeros n v x' = y - 1} := by
              rw [card_congr_snoc_last n _ false]
              apply card_congr_subtype
              intro v
              simp [Fin.snoc_castSucc, suffixZeros_snoc_castSucc]
              intro _
              constructor <;> intro h2 <;> omega
            rw [h1, h2, ih x' y hy2, ih x' (y - 1) (by omega)]
            have e : n + 1 - 1 - (x' : Nat) = n - (x' : Nat) := by omega
            have e' : n + 1 - 1 - y = n - y := by omega
            rw [e, e']
            have e2 : n - 1 - (y - 1) = (n - 1 - y) + 1 := by omega
            rw [e2, ← Nat.add_mul,
              ← Nat.choose_succ_succ' (n - 1 - (x' : Nat)) (n - 1 - y)]
            rw [show (n - 1 - (x' : Nat)) + 1 = n - (x' : Nat) from by omega,
              show (n - 1 - y) + 1 = n - y from by omega]
    · -- x = Fin.last n
      have hx2 : x = Fin.last n := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      subst hx2
      rcases Nat.eq_or_lt_of_le (by omega : y ≤ n) with hy2 | hy2
      · -- y = n
        rw [hy2]
        have hprop : ∀ w : Fin (n + 1) → Bool,
            ((w (Fin.last n) = true
              ∧ (Fin.last n : Nat) + suffixZeros (n + 1) w (Fin.last n) = n)
              ↔ w (Fin.last n) = true) := by
          intro w
          constructor
          · intro h; exact h.1
          · intro h
            refine ⟨h, ?_⟩
            rw [suffixZeros_last]
            have hlast : (Fin.last n : Nat) = n := rfl
            omega
        rw [card_congr_subtype hprop]
        have hcard : Fintype.card {w : Fin (n + 1) → Bool // w (Fin.last n) = true} = 2 ^ n := by
          have hbij : Fintype.card {w : Fin (n + 1) → Bool // w (Fin.last n) = true}
              = Fintype.card (Fin n → Bool) := by
            apply Fintype.card_congr
            refine
              { toFun := fun w => w.val ∘ Fin.castSucc
                invFun := fun v => ⟨Fin.snoc v true, by simp⟩
                left_inv := fun w => Subtype.ext (snoc_comp_castSucc_eq w.val true w.2)
                right_inv := fun v => Fin.snoc_comp_castSucc }
          rw [hbij]
          simp [Fintype.card_pi]
        rw [hcard]
        simp only [Fin.val_last]
        have e : n + 1 - 1 - n = 0 := by omega
        rw [e]
        simp
      · -- y < n
        have hempty : Fintype.card
            {w : Fin (n + 1) → Bool // w (Fin.last n) = true
              ∧ (Fin.last n : Nat) + suffixZeros (n + 1) w (Fin.last n) = y} = 0 := by
          rw [Fintype.card_eq_zero_iff]
          exact ⟨fun w => by
            have h2 := w.prop.2
            rw [suffixZeros_last] at h2
            have hlast : (Fin.last n : Nat) = n := rfl
            omega⟩
        rw [hempty]
        simp only [Fin.val_last]
        have e1 : n + 1 - 1 - n = 0 := by omega
        rw [e1]
        have e2 : 0 < n + 1 - 1 - y := by omega
        rw [Nat.choose_eq_zero_of_lt e2]
        simp

/-! ### Bridge: cutOf + rCount = position + suffixZeros (for w x = true) -/

lemma cutOf_add_rCount_eq (n : Nat) (w : Fin n → Bool) (x : Fin n) (hx : w x = true) :
    cutOf n w + rCount n w x = (x : Nat) + suffixZeros n w x := by
  have hunion : (univ.filter (fun k : Fin n => ¬ w k = true))
      = (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat) ∧ ¬ w k = true))
        ∪ (univ.filter (fun k : Fin n => ¬ w k = true ∧ (k : Nat) < (x : Nat))) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro hk
      by_cases h1 : (x : Nat) < (k : Nat)
      · exact Or.inl ⟨h1, hk⟩
      · by_cases h3 : (k : Nat) = (x : Nat)
        · exact absurd hx (by rw [← Fin.ext h3]; exact hk)
        · exact Or.inr ⟨hk, by omega⟩
    · intro hk
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h1
  have hdisj : Disjoint (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat) ∧ ¬ w k = true))
      (univ.filter (fun k : Fin n => ¬ w k = true ∧ (k : Nat) < (x : Nat))) := by
    rw [Finset.disjoint_left]
    intro k ha hb
    have h1 := (Finset.mem_filter.mp ha).2.1
    have h2 := (Finset.mem_filter.mp hb).2.2
    omega
  have hcut : cutOf n w = suffixZeros n w x + lCount n w x := by
    calc cutOf n w
        = (univ.filter (fun k : Fin n => ¬ w k = true)).card := rfl
      _ = ((univ.filter (fun k : Fin n => (x : Nat) < (k : Nat) ∧ ¬ w k = true))
            ∪ (univ.filter (fun k : Fin n => ¬ w k = true ∧ (k : Nat) < (x : Nat)))).card := by
          rw [hunion]
      _ = (univ.filter (fun k : Fin n => (x : Nat) < (k : Nat) ∧ ¬ w k = true)).card
          + (univ.filter (fun k : Fin n => ¬ w k = true ∧ (k : Nat) < (x : Nat))).card :=
          Finset.card_union_of_disjoint hdisj
      _ = suffixZeros n w x + lCount n w x := by
          simp only [suffixZeros_eq, lCount_eq]
  have hunion2 : (univ.filter (fun k : Fin n => (k : Nat) < (x : Nat)))
      = (univ.filter (fun k : Fin n => w k = true ∧ (k : Nat) < (x : Nat)))
        ∪ (univ.filter (fun k : Fin n => ¬ w k = true ∧ (k : Nat) < (x : Nat))) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro hk
      rcases Classical.em (w k = true) with h | h
      · exact Or.inl ⟨h, hk⟩
      · exact Or.inr ⟨h, hk⟩
    · intro hk
      rcases hk with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact h2
  have hdisj2 : Disjoint (univ.filter (fun k : Fin n => w k = true ∧ (k : Nat) < (x : Nat)))
      (univ.filter (fun k : Fin n => ¬ w k = true ∧ (k : Nat) < (x : Nat))) :=
    Finset.disjoint_left.mpr (fun k ha hb =>
      (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp ha).2.1)
  have hrc : rCount n w x + lCount n w x = (x : Nat) := by
    calc rCount n w x + lCount n w x
        = (univ.filter (fun k : Fin n => w k = true ∧ (k : Nat) < (x : Nat))).card
          + (univ.filter (fun k : Fin n => ¬ w k = true ∧ (k : Nat) < (x : Nat))).card := by
          simp only [rCount_eq, lCount_eq]
      _ = ((univ.filter (fun k : Fin n => w k = true ∧ (k : Nat) < (x : Nat)))
            ∪ (univ.filter (fun k : Fin n => ¬ w k = true ∧ (k : Nat) < (x : Nat)))).card :=
          (Finset.card_union_of_disjoint hdisj2).symm
      _ = (univ.filter (fun k : Fin n => (k : Nat) < (x : Nat))).card := by rw [hunion2]
      _ = (x : Nat) := card_filter_lt_Fin n x
  omega

/-! ### The main marginal theorem -/

variable (s : Nat)

theorem singleRiffleLaw_singleCard_position_marginal (x y : Fin s) :
    Dist.mass ((singleRiffleLaw s).map (fun d => d x)) y
      = (Nat.choose x.val y.val : Rat) / 2 ^ (x.val + 1)
        + (Nat.choose (s - 1 - x.val) (s - 1 - y.val) : Rat) / 2 ^ (s - x.val) := by
  have hsl : singleRiffleLaw s
      = (GSR.uniformDist (Fin s → Bool)).map
        (fun w => (wordDestEquiv s w : Equiv.Perm (Fin s))) := rfl
  have hmap : (singleRiffleLaw s).map (fun d => d x)
      = (GSR.uniformDist (Fin s → Bool)).map
        (fun w => (wordDestEquiv s w : Equiv.Perm (Fin s)) x) := by
    rw [hsl, Convexity.StdSimplex.map_map]
  rw [hmap, Dist.map_mass_eq_univ_fiber]
  have hcard : Fintype.card (Fin s → Bool) = 2 ^ s := by
    simp [Fintype.card_pi]
  have hmass : ∀ w : Fin s → Bool,
      Dist.mass (GSR.uniformDist (Fin s → Bool)) w = (2 ^ s : Rat)⁻¹ := by
    intro w
    simp [GSR.mass_uniformDist, hcard]
  have hcoe : ∀ w : Fin s → Bool,
      (wordDestEquiv s w : Equiv.Perm (Fin s)) x = wordDestFn s w x := by
    intro w
    rw [wordDestEquiv_coe]
  simp only [hcoe, hmass]
  have hsum : (∑ w : Fin s → Bool,
      if wordDestFn s w x = y then (2 ^ s : Rat)⁻¹ else 0)
      = (2 ^ s : Rat)⁻¹ * (Fintype.card {w : Fin s → Bool // wordDestFn s w x = y} : Rat) := by
    have hterm : ∀ w : Fin s → Bool,
        (if wordDestFn s w x = y then (2 ^ s : Rat)⁻¹ else 0)
          = (2 ^ s : Rat)⁻¹ * (if wordDestFn s w x = y then (1 : Rat) else 0) := by
      intro w
      by_cases h : wordDestFn s w x = y
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl (fun w _ => hterm w), ← Finset.mul_sum]
    have hcardsum : (∑ w : Fin s → Bool,
        if wordDestFn s w x = y then (1 : Rat) else 0)
        = (Fintype.card {w : Fin s → Bool // wordDestFn s w x = y} : Rat) := by
      rw [Finset.sum_boole]
      congr 1
      exact (Fintype.card_subtype _).symm
    rw [hcardsum]
  rw [hsum]
  have hsplit := card_split_bool (Fin s → Bool) (fun w => wordDestFn s w x = y) (fun w => w x)
  rw [hsplit]
  have hL : ∀ w : Fin s → Bool,
      ((wordDestFn s w x = y ∧ w x = false)
        ↔ (w x = false ∧ lCount s w x = y.val)) := by
    intro w
    constructor
    · intro h
      have hv : (wordDestFn s w x).val = y.val := congrArg Fin.val h.1
      rw [wordDestFn_val] at hv
      simp [h.2] at hv
      exact ⟨h.2, hv⟩
    · intro h
      refine ⟨?_, h.1⟩
      apply Fin.eq_of_val_eq
      rw [wordDestFn_val]
      simp [h.1]
      exact h.2
  have hR : ∀ w : Fin s → Bool,
      ((wordDestFn s w x = y ∧ w x = true)
        ↔ (w x = true ∧ (x : Nat) + suffixZeros s w x = y.val)) := by
    intro w
    constructor
    · intro h
      have hv : (wordDestFn s w x).val = y.val := congrArg Fin.val h.1
      rw [wordDestFn_val] at hv
      simp [h.2] at hv
      have hbridge := cutOf_add_rCount_eq s w x h.2
      exact ⟨h.2, by omega⟩
    · intro h
      refine ⟨?_, h.1⟩
      apply Fin.eq_of_val_eq
      rw [wordDestFn_val]
      simp [h.1]
      have hbridge := cutOf_add_rCount_eq s w x h.1
      omega
  rw [card_congr_subtype hR, card_congr_subtype hL,
    card_words_destR s x y.val y.isLt, card_words_lCount s x y.val]
  push_cast
  have hxlt : (x : Nat) < s := x.isLt
  have e1 : (2 : Rat) ^ (x : Nat) * (2 : Rat) ^ (s - (x : Nat)) = (2 : Rat) ^ s := by
    rw [← pow_add]
    congr 1
    omega
  have e2 : (2 : Rat) ^ ((x : Nat) + 1) * (2 : Rat) ^ (s - 1 - (x : Nat)) = (2 : Rat) ^ s := by
    rw [← pow_add]
    congr 1
    omega
  have t1 : (2 ^ s : Rat)⁻¹ * ((Nat.choose (s - 1 - (x : Nat)) (s - 1 - (y : Nat)) : Rat)
        * (2 : Rat) ^ (x : Nat))
      = (Nat.choose (s - 1 - (x : Nat)) (s - 1 - (y : Nat)) : Rat) / (2 : Rat) ^ (s - (x : Nat)) := by
    rw [eq_div_iff (ne_of_gt (by positivity : (0 : Rat) < (2 : Rat) ^ (s - (x : Nat))))]
    have hrw : (2 ^ s : Rat)⁻¹ * ((Nat.choose (s - 1 - (x : Nat)) (s - 1 - (y : Nat)) : Rat)
          * (2 : Rat) ^ (x : Nat)) * (2 : Rat) ^ (s - (x : Nat))
        = (Nat.choose (s - 1 - (x : Nat)) (s - 1 - (y : Nat)) : Rat)
          * ((2 : Rat) ^ (x : Nat) * (2 : Rat) ^ (s - (x : Nat)) * (2 ^ s : Rat)⁻¹) := by ring
    rw [hrw, e1, mul_inv_cancel₀ (ne_of_gt (by positivity : (0 : Rat) < (2 : Rat) ^ s)), mul_one]
  have t2 : (2 ^ s : Rat)⁻¹ * ((Nat.choose (x : Nat) (y : Nat) : Rat)
        * (2 : Rat) ^ (s - 1 - (x : Nat)))
      = (Nat.choose (x : Nat) (y : Nat) : Rat) / (2 : Rat) ^ ((x : Nat) + 1) := by
    rw [eq_div_iff (ne_of_gt (by positivity : (0 : Rat) < (2 : Rat) ^ ((x : Nat) + 1)))]
    have hrw : (2 ^ s : Rat)⁻¹ * ((Nat.choose (x : Nat) (y : Nat) : Rat)
          * (2 : Rat) ^ (s - 1 - (x : Nat))) * (2 : Rat) ^ ((x : Nat) + 1)
        = (Nat.choose (x : Nat) (y : Nat) : Rat)
          * ((2 : Rat) ^ ((x : Nat) + 1) * (2 : Rat) ^ (s - 1 - (x : Nat)) * (2 ^ s : Rat)⁻¹) := by
      ring
    rw [hrw, e2, mul_inv_cancel₀ (ne_of_gt (by positivity : (0 : Rat) < (2 : Rat) ^ s)), mul_one]
  rw [mul_add, t1, t2]
  exact add_comm _ _

end Shufflemath.FiniteDeck
