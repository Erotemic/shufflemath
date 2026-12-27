module

public import Shufflemath.Laws
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# A deck in piles

`p` piles of `n 0, n 1, …` cards lie one after the other in the deck: pile `i` has the places from `prefixCap i` on (`blockCap`).  `embedOneDeck i σ`
reorders pile `i` by `σ` and leaves the others alone.  `twoPileSwap` exchanges the last `k` places of the first pile with the first `k` of the second.
-/

namespace Shufflemath.FiniteDeck

open Finset Equiv

/-- Where pile `i` begins. -/
def prefixCap (p : ℕ) (n : Fin p → ℕ) (i : Fin p) : ℕ := ∑ k, if k.val < i.val then n k else 0

/-- The places of pile `i`. -/
def blockCap (N p : ℕ) (n : Fin p → ℕ) (i : Fin p) : Finset (Fin N) := {x | prefixCap p n i ≤ x.val ∧ x.val < prefixCap p n i + n i}

variable {N p : ℕ} {n : Fin p → ℕ}

theorem memBlockCap_iff (N p : ℕ) (n : Fin p → ℕ) (i : Fin p) (x : Fin N) :
    x ∈ blockCap N p n i ↔ prefixCap p n i ≤ x.val ∧ x.val < prefixCap p n i + n i := by simp [blockCap]

lemma prefixCap_add (i : Fin p) : prefixCap p n i + n i = ∑ k, if k.val ≤ i.val then n k else 0 := by
  rw [prefixCap, ← sum_ite_eq' univ i n |>.trans (ite_eq_left (mem_univ i)), ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have : k = i ↔ (k : ℕ) = i := Fin.ext_iff
  split_ifs <;> simp_all <;> omega

lemma prefixCap_le_total (hsum : ∑ i, n i = N) (i : Fin p) : prefixCap p n i + n i ≤ N := by
  rw [prefixCap_add, ← hsum]; exact sum_le_sum fun k _ => by split_ifs <;> simp

lemma prefixCap_add_le {i j : Fin p} (h : i.val < j.val) : prefixCap p n i + n i ≤ prefixCap p n j := by
  rw [prefixCap_add]; exact sum_le_sum fun k _ => by split_ifs <;> first | omega | simp

theorem blockUnique {i j : Fin p} {x : Fin N} (hi : x ∈ blockCap N p n i) (hj : x ∈ blockCap N p n j) : i = j := by
  rw [memBlockCap_iff] at hi hj
  rcases lt_trichotomy i.val j.val with h | h | h
  · have := prefixCap_add_le (n := n) h; omega
  · exact Fin.ext h
  · have := prefixCap_add_le (n := n) h; omega

theorem blockCover (hsum : ∑ i, n i = N) (x : Fin N) : ∃ i, x ∈ blockCap N p n i := by
  have ex : ∃ j : ℕ, x.val < ∑ k : Fin p, if k.val < j then n k else 0 := ⟨p, by simp [hsum]⟩
  have pos : Nat.find ex ≠ 0 := fun h => by have := Nat.find_spec ex; rw [h] at this; simp at this
  have low := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
  have high := Nat.find_spec ex
  have lt : Nat.find ex - 1 < p := by
    by_contra c
    refine low (by rw [sum_congr rfl fun k _ => ite_eq_left (by have := k.isLt; omega), hsum]; exact x.isLt)
  refine ⟨⟨Nat.find ex - 1, lt⟩, (memBlockCap_iff ..).2 ⟨not_lt.mp low, ?_⟩⟩
  rw [prefixCap_add]
  exact high.trans_eq (sum_congr rfl fun k _ => by congr 1; exact propext (by simp only; omega))

/-- The cards of pile `i`, in order. -/
def blockEnumeration (N p : ℕ) (n : Fin p → ℕ) (hsum : ∑ k, n k = N) (i : Fin p) : Fin (n i) ≃ {x : Fin N // x ∈ blockCap N p n i} where
  toFun j := ⟨⟨prefixCap p n i + j, by have := prefixCap_le_total hsum i; omega⟩, by rw [memBlockCap_iff]; simp⟩
  invFun x := ⟨x.1 - prefixCap p n i, by have := (memBlockCap_iff ..).1 x.2; omega⟩
  left_inv j := by simp
  right_inv x := by have := (memBlockCap_iff ..).1 x.2; ext; simp; omega

/-- Reorder pile `i` by `σ`. -/
def embedOneDeck (N p : ℕ) (n : Fin p → ℕ) (hsum : ∑ k, n k = N) (i : Fin p) (σ : Perm (Fin (n i))) : Deck N :=
  σ.extendDomain (blockEnumeration N p n hsum i)

section

variable (N p) (n) (hsum : ∑ k, n k = N) (i : Fin p)

theorem embedOneDeck_eval_subtype (σ : Perm (Fin (n i))) (y : Fin (n i)) :
    embedOneDeck N p n hsum i σ (blockEnumeration N p n hsum i y).val = (blockEnumeration N p n hsum i (σ y)).val := Perm.extendDomain_apply_image _ _ _

theorem embedOneDeck_not_block (σ : Perm (Fin (n i))) (x : Fin N) (k : Fin p) (hk : k ≠ i) (hx : x ∈ blockCap N p n k) :
    embedOneDeck N p n hsum i σ x = x := Perm.extendDomain_apply_not_subtype _ _ fun h => hk (blockUnique hx h)

theorem embedOneDeck_mul (a b : Perm (Fin (n i))) :
    embedOneDeck N p n hsum i (a * b) = embedOneDeck N p n hsum i a * embedOneDeck N p n hsum i b := (Perm.extendDomain_mul _ a b).symm

theorem embedOneDeck_identity_one : embedOneDeck N p n hsum i 1 = 1 := Perm.extendDomain_one _

/-- Pile `i` in uniform order. -/
noncomputable def pileIdealKernel : FiniteKernel (Deck N) (Deck N) := fun σ =>
  (GSR.uniformDist (Perm (Fin (n i)))).map fun q => (embedOneDeck N p n hsum i q).trans σ

/-- All piles in uniform order, one after the other. -/
noncomputable def pileIdealProtocol : FiniteKernel (Deck N) (Deck N) :=
  ((List.finRange p).map fun i => pileIdealKernel N p n hsum i).foldr FiniteKernel.comp FiniteKernel.identity

end

/-! ### The exchange -/

theorem twoPilePartition_sum (N m : ℕ) (hm : m ≤ N) : ∑ i : Fin 2, (fun i => if i = 0 then m else N - m) i = N := by
  rw [Fin.sum_univ_two]; simp; omega

section

variable (N m k : ℕ) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)

/-- `[m - k, m)` and `[m, m + k)` change places. -/
def tpSwapCore (i : Fin N) : Fin N :=
  if h : m - k ≤ i.val ∧ i.val < m then ⟨i.val + k, by omega⟩ else if h : m ≤ i.val ∧ i.val < m + k then ⟨i.val - k, by omega⟩ else i

theorem tpSwapCore_of_blockA {i : Fin N} (h : m - k ≤ i.val ∧ i.val < m) : tpSwapCore N m k hm hk0 hk1 i = ⟨i.val + k, by omega⟩ := by simp [tpSwapCore, h]

theorem tpSwapCore_of_blockB {i : Fin N} (h : m ≤ i.val ∧ i.val < m + k) : tpSwapCore N m k hm hk0 hk1 i = ⟨i.val - k, by omega⟩ := by simp [tpSwapCore, h]

theorem tpSwapCore_of_else {i : Fin N} (h : ¬(m - k ≤ i.val ∧ i.val < m) ∧ ¬(m ≤ i.val ∧ i.val < m + k)) : tpSwapCore N m k hm hk0 hk1 i = i := by
  rw [tpSwapCore, dite_eq_right h.1, dite_eq_right h.2]

theorem tpSwapCore_involutive : Function.Involutive (tpSwapCore N m k hm hk0 hk1) := fun i => by
  by_cases a : m - k ≤ i.val ∧ i.val < m
  · rw [tpSwapCore_of_blockA _ _ _ _ _ _ a, tpSwapCore_of_blockB _ _ _ _ _ _ (by simp only; omega)]; simp
  by_cases b : m ≤ i.val ∧ i.val < m + k
  · rw [tpSwapCore_of_blockB _ _ _ _ _ _ b, tpSwapCore_of_blockA _ _ _ _ _ _ (by simp only; omega)]; ext; simp; omega
  · rw [tpSwapCore_of_else _ _ _ _ _ _ ⟨a, b⟩, tpSwapCore_of_else _ _ _ _ _ _ ⟨a, b⟩]

def twoPileSwap : Perm (Fin N) := (tpSwapCore_involutive N m k hm hk0 hk1).toPerm

theorem twoPileSwap_involutive (i : Fin N) : twoPileSwap N m k hm hk0 hk1 (twoPileSwap N m k hm hk0 hk1 i) = i := tpSwapCore_involutive N m k hm hk0 hk1 i

end

/-- The deck after the exchange. -/
def fixedCutDeck {N m k : ℕ} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) : Deck N → Deck N := fun d => (twoPileSwap N m k hm hk0 hk1).trans d

theorem fixedCutDeck_involutive {N m k : ℕ} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (d : Deck N) :
    fixedCutDeck hm hk0 hk1 (fixedCutDeck hm hk0 hk1 d) = d := Equiv.ext fun x => congrArg d (twoPileSwap_involutive N m k hm hk0 hk1 x)

end Shufflemath.FiniteDeck
