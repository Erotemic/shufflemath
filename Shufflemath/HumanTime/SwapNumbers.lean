module

public import Shufflemath.HumanTime.ThreePhases
public import Shufflemath.HumanTime.SmallerPile
public import Shufflemath.HumanTime.FiftyNorm
public import Shufflemath.HumanTime.TwoHands
public import Shufflemath.RiffleLaw

@[expose] public section

/-!
# The numbers for three phases

`Swap` lists what the kernel has to check for piles of `m` and `N - m` cards that exchange `k`.  `swap_small`: then an exchange leaves at most the share `l` of the
mean square of a statistic.  Statistics of one or two cards lose nearly everything (`clean_shrinks`), and those of more cards come in so many copies
that the trace leaves little for each.
-/

namespace Shufflemath.HumanTime

open Finset Equiv Function FiniteDeck

variable {N m k : ℕ}

/-- One over the chance that the exchange undoes itself: how much likelier than in uniform order a deck can be behind it. -/
def focus (N m k : ℕ) : ℚ := N.choose m / (m.choose k * (N - m).choose k)

/-- The cards that go from pile to pile. -/
def cells (N m k : ℕ) (i j : Fin 2) : ℕ := if i = j then if i = 0 then m - k else N - m - k else k

/-- What makes `l` a bound for the exchange. -/
def Swap (N m k : ℕ) (l : ℚ) : Prop := 3 ≤ m ∧ 3 ≤ N - m ∧ k ≤ m ∧ k ≤ N - m ∧ m ≤ N ∧
  (∀ j : Fin 2, ∑ i : Fin 2, |(cells N m k i j : ℚ) - 1 / 2 * (if i = 0 then m else N - m : ℕ)| ≤ 1) ∧
  1 ≤ l * (min m (N - m) : ℕ) ^ 2 ∧ (2 / ((min m (N - m) : ℕ) - 1) + 1) ^ 2 ≤ l * ((min m (N - m) : ℕ) - 1) ^ 2 ∧
  4 * (focus N m k - 1) ≤ l * N.choose 3

instance (N m k : ℕ) (l : ℚ) : Decidable (Swap N m k l) := by unfold Swap; infer_instance

section Rooms

variable (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
include hm

lemma room_half (i : Fin 2) : room (half N m) i = if i = 0 then m else N - m := by
  fin_cases i
  · exact (room_places 0 (b := m) hm fun x => by simp [half]).trans (by simp)
  · exact (room_places m (b := N) le_rfl fun x => by simp [half]).trans (by simp)

lemma room_cells (i j : Fin 2) : room (fun x => (half N m (twoPileSwap N m k hm hk0 hk1 x), half N m x)) (i, j) = cells N m k i j := by
  have v := swap_val (N := N) (m := m) (k := k) hm hk0 hk1
  fin_cases i <;> fin_cases j
  · refine (room_places 0 (b := m - k) (by omega) fun x => ?_).trans (by simp [cells])
    simp only [half, v, Prod.mk.injEq]; split_ifs <;> simp <;> omega
  · refine (room_places m (b := m + k) (by omega) fun x => ?_).trans (by simp [cells])
    simp only [half, v, Prod.mk.injEq]; split_ifs <;> simp <;> omega
  · refine (room_places (m - k) (b := m) (by omega) fun x => ?_).trans (by simp [cells]; omega)
    simp only [half, v, Prod.mk.injEq]; split_ifs <;> simp <;> omega
  · refine (room_places (m + k) (b := N) le_rfl fun x => ?_).trans (by simp [cells]; omega)
    have := x.isLt
    simp only [half, v, Prod.mk.injEq]; split_ifs <;> simp <;> omega

lemma focus_eq (hk0 : k ≤ m) (hk1 : k ≤ N - m) : (N.factorial * ((∏ i, ∏ j, (cells N m k i j).factorial : ℕ) / (∏ i : Fin 2, (if i = 0 then m else N - m).factorial : ℕ) ^ 2) : ℝ) =
    (focus N m k : ℚ) := by
  have a := Nat.choose_mul_factorial_mul_factorial hm
  have b := Nat.choose_mul_factorial_mul_factorial hk0
  have c := Nat.choose_mul_factorial_mul_factorial hk1
  have a' : ((N.choose m : ℝ) * m.factorial * (N - m).factorial) = N.factorial := by exact_mod_cast a
  have b' : ((m.choose k : ℝ) * k.factorial * (m - k).factorial) = m.factorial := by exact_mod_cast b
  have c' : (((N - m).choose k : ℝ) * k.factorial * (N - m - k).factorial) = (N - m).factorial := by exact_mod_cast c
  have p : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n => by positivity
  have q0 : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk0).ne'
  have q1 : ((N - m).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk1).ne'
  simp only [Fin.prod_univ_two, cells, focus]
  simp only [ite_true, one_ne_zero, zero_ne_one, ite_false]
  push_cast
  rw [mul_div_assoc', div_eq_div_iff (by simp [p]) (mul_ne_zero q0 q1), ← a', ← b', ← c']
  ring

end Rooms

lemma choose_grows_three {j : ℕ} (h3 : 3 ≤ j) (hj : 2 * j ≤ N) : (j + 1) * N.choose 3 ≤ 4 * N.choose j := by
  induction j, h3 using Nat.le_induction with
  | base => norm_num
  | succ j h3 ih =>
    have ih := ih (by omega)
    have step := Nat.choose_succ_right_eq N j
    have : j + 2 ≤ N - j := by omega
    refine Nat.le_of_mul_le_mul_left (c := j + 1) ?_ (by omega)
    calc (j + 1) * ((j + 1 + 1) * N.choose 3) = (j + 2) * ((j + 1) * N.choose 3) := by ring
      _ ≤ (N - j) * (4 * N.choose j) := Nat.mul_le_mul this ih
      _ = 4 * (N.choose (j + 1) * (j + 1)) := by rw [step]; ring
      _ = _ := by ring

/-- **What an exchange leaves.** -/
theorem swap_small {l : ℚ} (h : Swap N m k l) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (f : Perm (Fin N) → ℝ) :
    size (round (half N m) (twoPileSwap N m k hm hk0 hk1) f) ^ 2 ≤ (l : ℝ) * size f ^ 2 := by
  obtain ⟨m3, n3, -, -, -, table, one, two, many⟩ := h
  set T := twoPileSwap N m k hm hk0 hk1
  have TT : T * T = 1 := swap_mul_self _ _ _
  set n := min m (N - m) with hn
  have n3 : 3 ≤ n := by omega
  have nr : ∀ i, n ≤ room (half N m) i := fun i => by rw [room_half hm]; split_ifs <;> omega
  have n0 : (3 : ℝ) ≤ n := by exact_mod_cast n3
  have one := (Rat.cast_le (K := ℝ)).mpr one
  have two := (Rat.cast_le (K := ℝ)).mpr two
  have many := (Rat.cast_le (K := ℝ)).mpr many
  push_cast at one two many
  have l0 : (0 : ℝ) ≤ l := by
    by_contra c
    nlinarith [sq_nonneg (n : ℝ)]
  have table : ∀ j : Fin 2, ∑ i, |(room (fun x => (half N m (T x), half N m x)) (i, j) : ℝ) - 1 / 2 * room (half N m) i| ≤ 1 := fun j => by
    simp only [T, room_cells hm hk0 hk1, room_half hm]
    have := (Rat.cast_le (K := ℝ)).mpr (table j)
    push_cast at this ⊢
    exact this
  refine round_size TT (fun a S S0 ne => ?_) l0 f
  by_cases a0 : a = 0
  · rw [a0]; simpa using l0
  rcases Nat.lt_or_ge #S 3 with small | big
  · rcases (by omega : #S = 1 ∨ #S = 2) with c | c
    · have := clean_shrinks (K := 0) (α := fun _ => 1 / 2) (g := 1) (m := n) (β := fun b => if b = 0 then 1 else 1 / n) (by omega) S0 (by norm_num) (by norm_num)
        (by linarith) table (fun j => by simpa using (Nat.cast_le (α := ℝ)).mpr (nr j)) (by simp) (fun b => by split_ifs <;> positivity)
        (fun b b' hb => by
          have : (1 / n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          dsimp only; split_ifs <;> first | exact le_rfl | exact this | omega)
        (fun b b0 hb => by
          have : b = 1 := by omega
          subst this; simp; rw [mul_inv_cancel₀ (by linarith)]) a0 ne
      rw [c] at this
      simp only [one_ne_zero, ite_false] at this
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg a) this 2).trans ?_
      rw [div_pow, one_pow, div_le_iff₀ (by positivity)]; exact one
    · have p : (0 : ℝ) < n - 1 := by linarith
      set x : ℝ := 2 / (n - 1) with hx
      have x1 : x ≤ 1 := by rw [hx, div_le_one p]; linarith
      have x0 : 0 ≤ x := by positivity
      have yx : (x + 1) / (n - 1) ≤ x := by rw [hx, div_le_div_iff_of_pos_right p]; linarith
      have := clean_shrinks (K := 1) (α := fun _ => 1 / 2) (g := 1) (m := n - 1) (β := fun b => if b = 0 then 1 else if b = 1 then x else (x + 1) / (n - 1)) (by omega) S0
        (by norm_num) (by norm_num) p table (fun j => by simpa using (Nat.cast_le (α := ℝ)).mpr (nr j)) (by simp)
        (fun b => by split_ifs <;> positivity)
        (fun b b' hb => by
          dsimp only; split_ifs <;> first | exact le_rfl | exact x1 | exact yx | exact yx.trans x1 | omega)
        (fun b b0 hb => by
          rcases (by omega : b = 1 ∨ b = 2) with e | e
          · subst e; simp [hx]; rw [mul_div_cancel₀ _ p.ne']; norm_num
          · subst e; simp; rw [mul_div_cancel₀ _ p.ne']) a0 ne
      rw [c] at this
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false] at this
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg a) this 2).trans ?_
      rw [div_pow, div_le_iff₀ (by positivity)]; exact two
  · -- three cards or more
    have col : ∀ g ∈ Module.End.eigenspace (round (half N m) T) a, Coloured (half N m) g := fun g hg π hπ σ => by
      have ev := Module.End.mem_eigenspace_iff.mp hg
      have : g = a⁻¹ • round (half N m) T g := by rw [ev, smul_smul, inv_mul_cancel₀ a0, one_smul]
      rw [this, Pi.smul_apply, Pi.smul_apply, round_coloured T g π hπ]
    have few : #S ≤ n := by
      by_contra c
      obtain ⟨g, ⟨hg, cl⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
      have r0 := room_half (N := N) (m := m) hm 0
      have r1 := room_half (N := N) (m := m) hm 1
      simp only [ite_true, one_ne_zero, ite_false] at r0 r1
      rcases le_total m (N - m) with h | h
      · exact g0 (many_cards (u := half N m) 1 (col g hg) cl (by rw [r1]; omega))
      · exact g0 (many_cards (u := half N m) 0 (col g hg) cl (by rw [r0]; omega))
    have tr := full_trace TT (v := half N m) (0 : Fin 2) (n := fun i => if i = 0 then m else N - m) (T := cells N m k) (room_half hm) (room_cells hm hk0 hk1)
    rw [focus_eq hm hk0 hk1] at tr
    set B : ℝ := ((focus N m k : ℚ) : ℝ)
    have t0 : 0 ≤ B - 1 := by
      have := tr ∅; simpa using this
    have low := (round_fair (u := half N m) TT).eigen_low (card_le_univ S |>.trans (by simp)) tr ne
    rw [card_univ, Fintype.card_fin] at low
    have low := low.trans (mul_le_mul_of_nonneg_left (overlap_self (N := N) (k := #S) (by omega)) t0)
    have grow : ((#S + 1) * N.choose 3 : ℝ) ≤ 4 * N.choose #S := by exact_mod_cast choose_grows_three (N := N) big (by omega)
    have cT : (0 : ℝ) < N.choose #S := by exact_mod_cast Nat.choose_pos (by omega)
    have c3 : (0 : ℝ) < N.choose 3 := by exact_mod_cast Nat.choose_pos (by omega)
    refine le_of_mul_le_mul_right (le_trans ?_ many) c3
    refine le_of_mul_le_mul_right ?_ cT
    calc a ^ 2 * N.choose 3 * N.choose #S = a ^ 2 * N.choose #S * N.choose 3 := by ring
      _ ≤ (B - 1) * (#S + 1) * N.choose 3 := mul_le_mul_of_nonneg_right low c3.le
      _ = (B - 1) * ((#S + 1) * N.choose 3) := by ring
      _ ≤ (B - 1) * (4 * N.choose #S) := mul_le_mul_of_nonneg_left grow t0
      _ = _ := by ring

/-- What `c` riffles of a pile of `t` cards keep, for any smaller pile inside a deck. -/
lemma keeps_of_norm {s t c : ℕ} (hs : 0 < s) (le : s ≤ t) {ν : ℝ} (ν0 : 0 ≤ ν)
    (norm : ∀ f : Perm (Fin t) → ℝ, ∑ σ, push (fun q => dens t c q - 1) f σ ^ 2 ≤ ν * ∑ σ, f σ ^ 2) (ι : Perm (Fin s) →* Perm (Fin N)) :
    Keeps ι (dens s c) ν := by
  refine ⟨dens_one s c, fun f => ?_⟩
  have := size_reorder (ι := ι) (Real.sqrt_nonneg _) (fun f => by
    rw [Real.sq_sqrt ν0]; exact push_smaller le hs norm f) f
  refine (pow_le_pow_left₀ (size_nonneg _) this 2).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt ν0]

/-- What `c` riffles keep of a statistic of a pile of up to 50 cards. -/
lemma riffle_keeps {s : ℕ} (hs : 0 < s) (h50 : s ≤ 50) {c : ℕ} (hc : c ∈ Icc 6 12) (ι : Perm (Fin s) →* Perm (Fin N)) :
    Keeps ι (dens s c) ((normFifty c / 10 ^ 10 : ℚ) : ℝ) :=
  keeps_of_norm hs h50 (by exact_mod_cast (by positivity : (0 : ℚ) ≤ normFifty c / 10 ^ 10)) (riffle_fifty hc) ι

end Shufflemath.HumanTime
