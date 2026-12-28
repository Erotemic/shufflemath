module

public import Shufflemath.HumanTime.PacketRecurrence
public import Shufflemath.HumanTime.PackedChain

@[expose] public section

/-!
# Recover a packet moment from one integer evaluation

Each row is one base-`W^s` digit. Its base-`W` digits are the counts
indexed by the second descent number. The bound on each count comes
from the size of the set of all pairs of permutations.
-/

namespace Shufflemath.HumanTime.PacketMoment

open Equiv Finset FiniteDeck

variable {W s t : ℕ}

lemma pack_lt_pow {v : ℕ → ℕ} (hv : ∀ i, v i < W) (n : ℕ) : pack W v n < W^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ,← pack,pow_succ,mul_comm (W^n)]
    have h := Nat.mul_le_mul_right (W^n) (Nat.succ_le_of_lt (hv n))
    rw [Nat.succ_mul] at h
    omega

lemma counts_le (s t i j : ℕ) : counts s t i j ≤ s.factorial^2 := by
  apply (card_filter_le _ _).trans
  apply card_le_univ _ |>.trans
  simp [Fintype.card_perm,sq]

def table (W s t : ℕ) : ℕ :=
  let c := fun i : Fin 2 => if i = 0 then t else s - t
  batch (W^s) W c 0 s + batch (W^s) W c 1 s

theorem table_eq (hs : 0 < s) (ht : t ≤ s) (W : ℕ) :
    table W s t = pack (W^s) (fun i => pack W (counts s t i) s) s := by
  unfold table
  rw [← total_batch hs t ht]
  simp only [pack,Nat.cast_id,sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Extract a value by its two indices. -/
def entry (W s z i j : ℕ) : ℕ := z / (W^s)^i % (W^s) / W^j % W

theorem table_entry (ht : t ≤ s) (hw : s.factorial^2 < W) {i j : ℕ}
    (hi : i < s) (hj : j < s) : entry W s (table W s t) i j = counts s t i j := by
  have digit (i j : ℕ) : counts s t i j < W := (counts_le _ _ _ _).trans_lt hw
  rw [entry,table_eq (by omega) ht,
    pack_digit _ (fun i => pack_lt_pow (digit i) s) s i hi,
    pack_digit _ (digit i) s j hj]

def readMoment (W s t r z : ℕ) : ℚ :=
  let f := labelFiberNum s (2^r)
  let v := ∑ i ∈ range s, ∑ j ∈ range s, entry W s z i j * (f i * f j)
  ((s.choose t * v : ℕ) : ℚ) / ((2^r : ℚ)^s)^2

theorem moment_table (ht : t ≤ s) (hw : s.factorial^2 < W) (r : ℕ) :
    moment s t r = readMoment W s t r (table W s t) := by
  have e : numerator s t (2^r) =
      ∑ i ∈ range s, ∑ j ∈ range s, entry W s (table W s t) i j *
        (labelFiberNum s (2^r) i * labelFiberNum s (2^r) j) := by
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [table_entry ht hw (mem_range.mp hi) (mem_range.mp hj)]
  unfold moment readMoment
  rw [e]

end Shufflemath.HumanTime.PacketMoment
