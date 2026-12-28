module

public import Shufflemath.HumanTime.SharedRuns
public import Shufflemath.HumanTime.PacketTable

@[expose] public section

/-!
# Evaluating the second moment of ordered draws

When the first packet is shared, its runs use the product variable.
The digit widths and the evaluation order are the same as for sets.
-/

namespace Shufflemath.HumanTime.PacketMoment

open Equiv Finset FiniteDeck

variable {s t W : ℕ}

def sharedColumn (x y : ℕ) : RunColumn := fun a i k =>
  if a = 0 then i.descFactorial k / k.factorial * eulerEval k (x*y)
  else column x y i k

theorem shared_layers (x y n i j : ℕ) (a : Fin 2) (e : i+j = n) :
    runLayers (x*y) (sharedColumn x y) n 0 i j a = sharedBatch x y (sizes i j a) a n := by
  have col : sharedColumn x y = sharedFactor x y := by
    funext a i k
    simp only [sharedColumn,column,sharedFactor,Nat.cast_id,Nat.choose_eq_descFactorial_div_factorial]
  rw [col]
  refine runLayers_eq (x*y) (sharedFactor x y) _ (sharedBatch_zero x y) ?_
    (fun c a _ => sharedBatch_step x y c a) n i j a e
  intro a i k lt
  simp [sharedFactor,Nat.choose_eq_zero_of_lt lt]

def sharedPolynomial (x y t u : ℕ) : ℕ :=
  let rows := runLayers (x*y) (sharedColumn x y) (t+u)
  rows 0 t u 0 + rows 0 u t 1

theorem shared_polynomial (hs : 0 < s) (ht : t ≤ s) (x y : ℕ) :
    sharedPolynomial x y t (s-t) =
      ∑ pq ∈ matching (prefixLabels s t), x ^ descentCount s pq.1 * y ^ descentCount s pq.2 := by
  have mon : Monotone (half s t) := by
    intro a b h
    unfold half
    split_ifs <;> omega
  have vis : prefixLabels s t = visible (half s t) := by
    funext i
    simp [prefixLabels,visible,half]
  have e : sizes (s-t) t 1 = sizes t (s-t) 0 := by
    funext i
    fin_cases i <;> simp [sizes]
  have st : stock (half s t) univ = sizes t (s-t) 0 := funext (room_half ht)
  rw [vis,shared_by_word _ mon,st]
  unfold sharedPolynomial
  dsimp only
  rw [shared_layers _ _ _ _ _ _ rfl,shared_layers _ _ _ _ _ _ (Nat.add_comm _ _),e,
    Nat.add_sub_of_le ht]
  symm
  simpa only [sharedBatch,falls,List.descentSet_get_ofFn] using
    sum_words hs (fun w => (x*y)^falls w * runWith (sharedFactor x y) (sizes t (s-t) 0) w)

theorem shared_entry (ht : t ≤ s) (hw : s.factorial^2 < W) {i j : ℕ}
    (hi : i < s) (hj : j < s) :
    entry W s (sharedPolynomial (W^s) W t (s-t)) i j = countsFor (prefixLabels s t) i j := by
  let v := countsFor (prefixLabels s t)
  have digit (i j : ℕ) : v i j < W := by
    refine lt_of_le_of_lt ?_ hw
    apply (card_filter_le _ _).trans
    apply card_le_univ _ |>.trans
    simp [Fintype.card_perm,sq]
  have hs : 0 < s := by omega
  have packed : sharedPolynomial (W^s) W t (s-t) =
      pack (W^s) (fun i => pack W (v i) s) s := by
    rw [shared_polynomial hs ht,by_descents_for hs (prefixLabels s t)
      (fun a b => (W^s)^a * W^b)]
    simp only [pack,Nat.cast_id,sum_mul,v]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [entry,packed,pack_digit _ (fun i => pack_lt_pow (digit i) s) s i hi,
    pack_digit _ (digit i) s j hj]

/-- Evaluate the ordered likelihood moment by the same table reader
as for a set. There are t! times as many possible observations. -/
def computeOrdered (W s t r : ℕ) : ℚ :=
  t.factorial * readMoment W s t r (sharedPolynomial (W^s) W t (s-t))

theorem computeOrdered_eq (hs : 0 < s) (ht : t ≤ s) (hw : s.factorial^2 < W) (r : ℕ) :
    (avg fun p => mean (prefixLabels s t) (fun q => dens s r q⁻¹) p ^ 2) =
      (computeOrdered W s t r : ℝ) := by
  rw [ordered_moment ht]
  rw [by_descents_for hs (prefixLabels s t) (fun i j =>
    (labelFiberNum s (2^r) i : ℝ) * labelFiberNum s (2^r) j)]
  have table : (∑ i ∈ range s, ∑ j ∈ range s,
      entry W s (sharedPolynomial (W^s) W t (s-t)) i j *
        (labelFiberNum s (2^r) i * labelFiberNum s (2^r) j)) =
      ∑ i ∈ range s, ∑ j ∈ range s, countsFor (prefixLabels s t) i j *
        (labelFiberNum s (2^r) i * labelFiberNum s (2^r) j) :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [shared_entry ht hw (mem_range.mp hi) (mem_range.mp hj)]
  unfold computeOrdered readMoment
  dsimp only
  rw [table]
  push_cast
  ring

end Shufflemath.HumanTime.PacketMoment
