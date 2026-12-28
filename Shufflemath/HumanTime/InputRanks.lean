module

public import Mathlib.GroupTheory.Perm.Fin
public import Shufflemath.RiffleLaw

@[expose] public section

/-!
# Descent weights after revealing the positions of the first names

Choose positions from left to right in the list of input names. At each
step rank the next position among the unused slots. A descent occurs
exactly when this rank is below the preceding rank. Two orders agreeing
on a prefix of names choose the same ranks there, then complete freely.
-/

namespace Shufflemath.HumanTime.InputRanks

open Equiv Finset FiniteDeck

variable {n : ℕ}

/-- Remove the first position and standardize the rest, in reverse. -/
noncomputable def pick : (n : ℕ) → Fin (n+1) × Perm (Fin n) ≃ Perm (Fin (n+1))
  | 0 => Perm.decomposeFin.symm
  | _+1 => Perm.decomposeFin'.symm

lemma pick_zero (h : Fin (n+1)) (p : Perm (Fin n)) :
    pick n (h,p) 0 = h := by
  cases n
  · exact Perm.decomposeFin_symm_apply_zero _ _
  · rfl

lemma pick_succ (h : Fin (n+1)) (p : Perm (Fin n)) (i : Fin n) :
    pick n (h,p) i.succ = h.succAbove (p i) := by
  cases n
  · exact i.elim0
  · rfl

/-- Start with d descents and a preceding rank a. Zero starts a fresh order. -/
def score : {n : ℕ} → Perm (Fin n) → ℕ → ℕ → ℕ
  | 0, _, _, d => d
  | _+1, p, a, d => d + (if (p 0).val < a then 1 else 0) + p.descentCount

lemma score_zero (p : Perm (Fin n)) : score p 0 0 = descentCount n p := by
  cases n
  · rfl
  · simp [score,descentCount_eq_perm]

lemma score_pick (h : Fin (n+1)) (p : Perm (Fin n)) (a d : ℕ) :
    score (pick n (h,p)) a d = score p h (d + if h.val < a then 1 else 0) := by
  cases n with
  | zero => simp [score,pick_zero,Perm.descentCount_succ]
  | succ n =>
    simp only [score,pick_zero,Perm.descentCount_succ,card_filter]
    rw [Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero,pick_zero,← Fin.succ_castSucc,pick_succ,
      Fin.succAbove_lt_succAbove_iff,Fin.succAbove_lt_iff_castSucc_lt,add_assoc]
    rfl

/-- The first t input names occupy the same slots. -/
abbrev Agree (t : ℕ) (p q : Perm (Fin n)) : Prop :=
  ∀ i : Fin n, i.val < t → p i = q i

lemma agree_pick (h k : Fin (n+1)) (p q : Perm (Fin n)) (t : ℕ) :
    Agree (t+1) (pick n (h,p)) (pick n (k,q)) ↔ h = k ∧ Agree t p q := by
  simp only [Agree,Fin.forall_fin_succ,Fin.val_zero,Nat.zero_lt_succ,true_implies,
    pick_zero,pick_succ,Fin.val_succ,Nat.succ_lt_succ_iff]
  exact and_congr_right fun e => by subst k; simp


abbrev Table := ℕ → ℕ → ℕ

def prefixSum (prev : Table) (d m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => acc + prev k d) m

private lemma prefixSum_eq (prev : Table) (d m : ℕ) :
    prefixSum prev d m = ∑ k ∈ range m, prev k d := by
  induction m with
  | zero => simp [prefixSum]
  | succ m ih => rw [sum_range_succ,← ih]; rfl

/-- Sum the next rank over all n+1 available slots. Prefix sums share
the work over preceding ranks. Each table entry takes constant extra
arithmetic once its two shorter prefix sums are known. -/
def step (n : ℕ) (prev : Table) (a d : ℕ) : ℕ :=
  evalFirst (min a (n+1)) fun b =>
    prefixSum prev d (n+1) - prefixSum prev d b +
      evalFirst (d+1) fun e => prefixSum prev e b

lemma step_eq (n : ℕ) (prev : Table) (a d : ℕ) :
    step n prev a d = ∑ h ∈ range (n+1), prev h (d + if h < a then 1 else 0) := by
  have cut : (range (n+1)).filter (· < a) = range (min a (n+1)) := by
    ext i
    simp [lt_min_iff,and_comm]
  have split := sum_filter_add_sum_filter_not (range (n+1)) (· < a) (fun i => prev i d)
  rw [cut] at split
  simp only [step,evalFirst_eq,prefixSum_eq,← split,Nat.add_sub_cancel_left]
  rw [← sum_filter_add_sum_filter_not (range (n+1)) (· < a)
    (fun i => prev i (d + if i < a then 1 else 0)),add_comm]
  congr 1
  · rw [← cut]
    exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_filter.mp hi).2]
  · exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_filter.mp hi).2,Nat.add_zero]

/-- Reveal t more ranks, from u+t slots down to u. -/
def walk (u : ℕ) (base : Table) (t : ℕ) : Table :=
  Nat.rec (motive := fun _ => Table) base (fun j prev => step (u+j) prev) t

lemma walk_succ (u : ℕ) (base : Table) (t a d : ℕ) :
    walk u base (t+1) a d =
      ∑ h : Fin (u+t+1), walk u base t h (d + if h.val < a then 1 else 0) := by
  change step (u+t) (walk u base t) a d = _
  rw [step_eq]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

/-- Sum arbitrary descent weights over all completions. -/
def complete (w : ℕ → ℕ) := walk 0 (fun _ => w)

theorem sum_score (w : ℕ → ℕ) (n a d : ℕ) :
    ∑ p : Perm (Fin n), w (score p a d) = complete w n a d := by
  induction n generalizing a d with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ n ih =>
    rw [← Equiv.sum_comp (pick n),Fintype.sum_prod_type]
    simp only [score_pick,ih]
    have h := walk_succ 0 (fun _ => w) n a d
    rw [Nat.zero_add] at h
    exact h.symm

/-- Apply any natural-valued statistic to the total weight of each
possible observation of the first t names. Summing over full orders on
the left counts each observation u! times. -/
theorem sum_observation (w φ : ℕ → ℕ) (u t a d : ℕ) :
    (∑ p : Perm (Fin (u+t)), φ (∑ q, if Agree t p q then w (score q a d) else 0)) =
      u.factorial * walk u (fun h i => φ (complete w u h i)) t a d := by
  induction t generalizing a d with
  | zero =>
    simp [Agree,sum_score,Fintype.card_perm]
    exact Or.inl rfl
  | succ t ih =>
    rw [← Nat.add_assoc,← Equiv.sum_comp (pick (u+t)),Fintype.sum_prod_type,walk_succ,mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [← ih]
    refine sum_congr rfl fun p _ => congrArg φ ?_
    rw [← Equiv.sum_comp (pick (u+t)),Fintype.sum_prod_type]
    simp only [agree_pick,ite_and,score_pick,← ite_sum_zero,sum_ite_eq,mem_univ,ite_true]

end Shufflemath.HumanTime.InputRanks
