module

public import Shufflemath.HumanTime.PacketDigits

@[expose] public section

/-!
# Evaluating the paired descent polynomial

In state (i, j, a), i positions have the first label a and j the other
label. After a run of length k+1, look back k more levels in the table
of smaller sizes. The kernel can share repeated evaluations of a state.
-/

namespace Shufflemath.HumanTime.PacketMoment

open Finset FiniteDeck

/-- Look back by the first index. The other three arguments are the
two remaining sizes and the first label. -/
abbrev Layers := ℕ → ℕ → ℕ → Fin 2 → ℕ

def column (x y i k : ℕ) : ℕ :=
  (i.descFactorial k / k.factorial)^2 * eulerEval k x * eulerEval k y

abbrev RunColumn := Fin 2 → ℕ → ℕ → ℕ

def runLayer (z : ℕ) (col : RunColumn) (prev : Layers) (i j : ℕ) (a : Fin 2) : ℕ :=
  ∑ k ∈ range i, col a i (k+1) * z^boundary a (i+j-(k+1)) *
    evalFirst k fun l => evalFirst (i-(l+1)) fun r =>
      if a = 0 then prev l j r 1 else prev l j r 0

def runLayers (z : ℕ) (col : RunColumn) (n : ℕ) : Layers :=
  Nat.rec (motive := fun _ => Layers) (fun _ _ _ _ => 1)
    (fun _ prev lag => Nat.casesOn lag (runLayer z col prev) (fun k => prev k)) n

def layer (x y : ℕ) := runLayer (x*y) (fun _ => column x y)

def layers (x y : ℕ) := runLayers (x*y) (fun _ => column x y)

def polynomial (x y t u : ℕ) : ℕ :=
  layers x y (t+u) 0 t u 0 + layers x y (t+u) 0 u t 1

def compute (W s t r : ℕ) : ℚ :=
  readMoment W s t r (polynomial (W^s) W t (s-t))


variable {i j n : ℕ}

def sizes (i j : ℕ) (a b : Fin 2) : ℕ := if b = a then i else j

lemma sizes_update (i j k : ℕ) (a : Fin 2) :
    Function.update (sizes i j a) a (i - k) = sizes j (i-k) (other a) := by
  funext b
  by_cases e : b = a
  · subst b
    simp [sizes,other_iff]
  · rw [Function.update_of_ne e]
    simp [sizes,e,other_iff,Ne.symm e]

lemma sum_feasible (i j : ℕ) (g : ℕ → ℕ) (hzero : ∀ k, i < k → g k = 0) :
    ∑ k ∈ Icc 1 (i+j), g k = ∑ k ∈ range i, g (k+1) := by
  have sub : Icc 1 i ⊆ Icc 1 (i+j) :=
    fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans (Nat.le_add_right _ _)⟩
  rw [← sum_subset sub (fun k h hn => by
    have lt : i < k := lt_of_not_ge fun l => hn (mem_Icc.mpr ⟨(mem_Icc.mp h).1,l⟩)
    exact hzero k lt)]
  symm
  exact sum_bij (fun k _ => k+1)
    (fun k h => mem_Icc.mpr ⟨by omega,mem_range.mp h⟩)
    (fun _ _ _ _ h => Nat.succ.inj h)
    (fun k h => by obtain ⟨lo,hi⟩ := mem_Icc.mp h
                   exact ⟨k-1,mem_range.mpr (by omega),by omega⟩) (fun _ _ => rfl)

lemma sum_first (i j : ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ Icc 1 (i+j), i.choose k ^ 2 * g k =
      ∑ k ∈ range i, i.choose (k+1) ^ 2 * g (k+1) := by
  exact sum_feasible i j _ fun k lt => by simp [Nat.choose_eq_zero_of_lt lt]

lemma runLag_eq (z : ℕ) (col : RunColumn) (n k : ℕ) :
    runLayers z col n k = runLayers z col (n-k) 0 := by
  induction n generalizing k with
  | zero => rw [Nat.zero_sub]; rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.succ_sub_succ]
      exact ih k

lemma lag_eq (x y n k : ℕ) :
    layers x y n k = layers x y (n-k) 0 := runLag_eq _ _ _ _

/-- The same table layout works for any run factors that vanish
when a run requests more positions than are available. -/
theorem runLayers_eq (z : ℕ) (col : RunColumn)
    (F : (Fin 2 → ℕ) → Fin 2 → ℕ → ℕ)
    (empty : ∀ c a, F c a 0 = 1)
    (zero : ∀ a i k, i < k → col a i k = 0)
    (step : ∀ c a n, 0 < n → F c a n =
      ∑ k ∈ Icc 1 n, col a (c a) k * z^(boundary a (n-k)) *
        F (Function.update c a (c a - k)) (other a) (n-k))
    (n i j : ℕ) (a : Fin 2) (e : i+j = n) :
    runLayers z col n 0 i j a = F (sizes i j a) a n := by
  induction n using Nat.strong_induction_on generalizing i j a with
  | ind n ih =>
    cases n with
    | zero => rw [empty]; rfl
    | succ n =>
      change runLayer z col (runLayers z col n) i j a = _
      rw [← e,step _ _ _ (show 0 < i+j by omega)]
      simp only [sizes_update,show sizes i j a a = i by simp [sizes]]
      rw [sum_feasible i j _ (fun k h => by simp [zero a i k h])]
      unfold runLayer
      refine sum_congr rfl fun k hk => ?_
      have lt := mem_range.mp hk
      have changeLabel : (if a = 0 then runLayers z col n k j (i-(k+1)) 1
          else runLayers z col n k j (i-(k+1)) 0) = runLayers z col n k j (i-(k+1)) (other a) := by
        unfold other
        split_ifs <;> rfl
      rw [evalFirst_eq,evalFirst_eq,changeLabel,runLag_eq,ih _ (by omega) j (i-(k+1)) (other a) (by omega),
        show i+j-(k+1) = n-k by omega]


theorem layers_eq (x y n : ℕ) (i j : ℕ) (a : Fin 2) (e : i+j = n) :
    layers x y n 0 i j a = batch x y (sizes i j a) a n := by
  refine runLayers_eq (x*y) (fun _ => column x y) (batch x y)
    (batch_zero x y) ?_ ?_ n i j a e
  · intro a i k lt
    simp [column,← Nat.choose_eq_descFactorial_div_factorial,Nat.choose_eq_zero_of_lt lt]
  · intro c a n hn
    rw [batch_step x y c a hn]
    simp only [factor,column,← Nat.choose_eq_descFactorial_div_factorial,Nat.cast_id]

theorem polynomial_eq (x y t u : ℕ) :
    polynomial x y t u =
      batch x y (sizes t u 0) 0 (t+u) + batch x y (sizes t u 0) 1 (t+u) := by
  have e : sizes u t 1 = sizes t u 0 := by
    funext i
    fin_cases i <;> simp [sizes]
  rw [polynomial,layers_eq x y _ _ _ _ rfl,layers_eq x y _ _ _ _ (Nat.add_comm u t),e]

theorem compute_eq {s t W : ℕ} (ht : t ≤ s) (hw : s.factorial^2 < W) (r : ℕ) :
    compute W s t r = moment s t r := by
  rw [compute,polynomial_eq,Nat.add_sub_of_le ht,moment_table ht hw]
  rfl

end Shufflemath.HumanTime.PacketMoment
