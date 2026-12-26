module

public import Shufflemath.HumanTime.EvenRate
public import Shufflemath.HumanTime.AllPrices
public import Shufflemath.HumanTime.ManyHands
public import Shufflemath.HumanTime.Mixing

@[expose] public section

/-!
# Three and more hands: a factor for decks of real size

`hands_factor` compares one plan with every legal script, for any number `p` of piles, any deck, hand and threshold
`2 ^ -k`, and all constant prices at which carrying a packet costs no more than a cut and a stack.  Its hypotheses are two checks on
numbers: the rate of the table (`Rated`), and a count of cuts by entropy (`FewerCuts`).
-/

namespace Shufflemath.HumanTime

open FiniteDeck

variable {N cap p q b k l K R s : ℕ}

/-- `N` cards dealt into `p` piles as evenly as possible. -/
def evenPiles (N p : ℕ) (u : Fin p) : ℕ := (N + u) / p

/-- A regular table leaves room above and below the blocks. -/
lemma Regular.hasRoom {n : Fin p → ℕ} (h : Regular q b n) (q0 : 0 < q) : HasRoom (mixBlock p q b) n where
  sym u v := if_congr Partners.symm rfl rfl
  pos u v := by unfold mixBlock; split_ifs <;> omega
  room u := by
    have row := h.sum_row u
    have e : ∑ v, mixTable q b n u v = stays p q b (n u) + ∑ v : Fin p, across (mixBlock p q b) u v := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ (fun v : Fin p => across (mixBlock p q b) u v) (Finset.mem_univ u)]
      simp only [mixTable, across, ite_true, zero_add]
      refine congrArg _ (Finset.sum_congr rfl fun v hv => ?_)
      have := (Finset.ne_of_mem_erase hv).symm
      rw [ite_eq_right this, ite_eq_right fun c => this (Fin.ext c)]
    rw [above, ← Fin.sum_univ_eq_sum_range fun v => across (mixBlock p q b) u v]
    have := (h u).2
    unfold stays at e; omega

/-- Riffles of each pile in each phase, for `R + 1` routes. -/
def phaseRiffles (N p k R : ℕ) : ℕ := riffles (Nat.log 2 (N - 1)) (k + 2 + Nat.clog 2 ((R + 2) * p))

/-- **A plan for `p` piles**, if the rate of the table is good enough. -/
theorem hands_reach (p2 : 2 ≤ p) (hcap : N ≤ p * cap) (q0 : 0 < q) {α g c T : ℚ} {L : List (ℕ × ℕ × ℕ × ℚ)}
    {L' : List (ℕ × ℕ × ℚ)} {free : ℕ} {w : ℕ → ℕ → ℕ} {D : ℕ → ℕ → ℝ} (grow : Grows N p free D) (need : Needs N free w D)
    (h : Rated N p q b (evenPiles N p) (N / p) K R α g c (1 / 2 ^ (k + 1)) T L L' free w) :
    ∃ M ≤ 2 * routeCuts p (R + 1), Reaches cap N (1 / 2 ^ k)
      ((R + 2) * p * phaseRiffles N p k R, routeCuts p (R + 1), routeCuts p (R + 1), M) := by
  have p0 : 0 < p := by omega
  have least : ∀ v, N / p ≤ (N + v) / p := fun v => Nat.div_le_div_right (Nat.le_add_right N v)
  have two : 2 ≤ N / p := by
    have := (h.reg ⟨0, p0⟩).2
    unfold evenPiles at this; simp only [add_zero] at this; omega
  have some : ∀ v, 0 < (N + v) / p := fun v => by have := least v; omega
  obtain ⟨M, hM, t, as, h1, h2, h3⟩ := transpose_reaches (N := N) (m := fun v => (N + v) / p) (T := mixTable q b (evenPiles N p)) (cap := cap) p2
    (before_even p0 N) (h.reg.hasRoom q0) (fun i j ij => ite_eq_right ij) h.reg.sum_row some
    (fun u => Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by have := u.isLt; rw [Nat.mul_succ]; omega))) (Nat.succ_pos R)
    (phaseRiffles N p k R) (by positivity) (h.powers_le grow need p0)
  refine ⟨M, hM, t, as, h1, h2.trans (Rat.cast_le.mpr ?_), by simpa [add_assoc] using h3⟩
  set j := Nat.clog 2 ((R + 2) * p) with hj
  have each : ∀ u : Fin p, rifflePassTV ((N + u) / p) (phaseRiffles N p k R) ≤ 2 * (1 / 2 ^ (k + 2 + j)) := fun u =>
    few_left (by have := least u; omega) ((Nat.div_le_iff_le_mul_add_pred p0).mpr (by
      have := u.isLt; have := Nat.le_mul_of_pos_left N p0; omega)) (by omega)
  have phases := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset (Fin p))) => each u
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at phases
  have big : ((R + 2) * p : ℚ) ≤ 2 ^ j := by exact_mod_cast Nat.le_pow_clog (by norm_num) ((R + 2) * p)
  have part : ((R + 2) * p : ℚ) * (1 / 2 ^ j) ≤ 1 := by rw [mul_one_div]; exact (div_le_one (by positivity)).mpr big
  have R2 : (((R + 1 : ℕ) : ℚ) + 1) = R + 2 := by push_cast; ring
  rw [R2]
  calc _ ≤ 1 / 2 ^ (k + 1) + (R + 2 : ℚ) * (p * (2 * (1 / 2 ^ (k + 2 + j)))) := by gcongr
    _ = 1 / 2 ^ (k + 1) + (R + 2) * p * (1 / 2 ^ j) * (1 / 2 ^ (k + 1)) := by
        rw [pow_add _ (k + 2), pow_add _ k 2, pow_add _ k 1]; field_simp
    _ ≤ 1 / 2 ^ (k + 1) + 1 * (1 / 2 ^ (k + 1)) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp; norm_num

/-- By entropy, fewer than `s` cuts do not spread the cards. -/
def FewerCuts (N cap k s : ℕ) : Prop :=
  let a := N / 2 ^ k + 2
  cap ^ N * 2 ^ (cap * s) * (2 ^ k + N) ^ a < N ^ N * 2 ^ N * (2 ^ k) ^ a

instance : Decidable (FewerCuts N cap k s) := inferInstanceAs (Decidable (_ < _))

lemma FewerCuts.needs (few : FewerCuts N cap k s) (hN : 0 < N) (hM : 0 < cap) (small : 1 / (N : ℚ) + 1 / 2 ^ k < 1) :
    NeedsCuts cap N (1 / 2 ^ k) s := by
  intro ι _ _ bs r r' h hε
  rcases s.eq_zero_or_pos with rfl | s0
  · exact Nat.zero_le _
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero s0.ne'
  rw [← h.stacks_eq hN]
  refine h.stacks_gt hN hM (ε := 1 / 2 ^ k) (by push_cast; exact hε) (by positivity) small s (N / 2 ^ k + 2) ?_ ?_
  · have : N < 2 ^ k * (N / 2 ^ k + 1) := Nat.lt_mul_div_succ N (by positivity)
    have : (N : ℚ) ≤ 2 ^ k * (N / 2 ^ k + 1 : ℕ) := by exact_mod_cast this.le
    rw [mul_one_div]
    have e : (N : ℚ) / 2 ^ k ≤ (N / 2 ^ k + 1 : ℕ) := (div_le_iff₀' (by positivity)).mpr this
    push_cast at e ⊢; linarith
  · have f : ((cap ^ N * 2 ^ (cap * (s + 1)) * (2 ^ k + N) ^ (N / 2 ^ k + 2) : ℕ) : ℚ) <
        (N ^ N * 2 ^ N * (2 ^ k) ^ (N / 2 ^ k + 2) : ℕ) := Nat.cast_lt.mpr few
    push_cast at f
    have e : (1 + N * (1 / 2 ^ k) : ℚ) = (2 ^ k + N) / 2 ^ k := by field_simp
    rw [e, div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
    exact f

/-- **How far the plan can be from the fastest script**: by riffles, of which the number of orders asks for `log₂ N! / cap` or so,
or by cuts, stacks and carries, if every script needs `s` cuts. -/
def handsFactor (N cap p k R s : ℕ) : ℕ :=
  max (((R + 2) * p * phaseRiffles N p k R * cap + orderBits N - 1) / orderBits N) ((3 * routeCuts p (R + 1) + s - 1) / s)

lemma le_ceil_mul {a b : ℕ} (hb : 0 < b) : a ≤ (a + b - 1) / b * b := by
  have := Nat.lt_div_mul_add (a := a + b - 1) hb
  omega

/-- **Any number of hands**: one script within `handsFactor` of the fastest at all constant prices at which a carried packet costs at
most a cut and a stack, for all thresholds from `2 ^ -k` to `2 ^ -l`. -/
theorem hands_factor (p2 : 2 ≤ p) (hN : 4 ≤ N) (hcap : N ≤ p * cap) (q0 : 0 < q) (l0 : 0 < l) {α g c T : ℚ} {L : List (ℕ × ℕ × ℕ × ℚ)}
    {L' : List (ℕ × ℕ × ℚ)} {free : ℕ} {w : ℕ → ℕ → ℕ} {D : ℕ → ℕ → ℝ} (grow : Grows N p free D) (need : Needs N free w D)
    (h : Rated N p q b (evenPiles N p) (N / p) K R α g c (1 / 2 ^ (k + 1)) T L L' free w) (s0 : 0 < s) (few : FewerCuts N cap l s) :
    WithinFactor cap N (1 / 2 ^ k) (1 / 2 ^ l) (handsFactor N cap p k R s) := by
  obtain ⟨M, hM, plan⟩ := hands_reach p2 hcap q0 grow need h
  have M0 : 0 < cap := Nat.pos_of_ne_zero fun z => by rw [z] at hcap; omega
  have small : 1 / (N : ℚ) + 1 / 2 ^ l < 1 := by
    have a : 1 / (N : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
    have b : 1 / (2 : ℚ) ^ l ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by simpa using pow_le_pow_right₀ (one_le_two : (1 : ℚ) ≤ 2) l0)
    linarith
  have three : routeCuts p (R + 1) + M ≤ 3 * routeCuts p (R + 1) := by omega
  have := plan.within (F := handsFactor N cap p k R s) (δ := 1 / 2 ^ l) (by omega) M0
    (by have := (Rat.cast_lt (K := ℝ)).mpr small; push_cast at this; exact this) (few.needs (by omega) M0 small) (Nat.cast_nonneg _)
    (by exact_mod_cast (le_ceil_mul (orderBits_pos hN)).trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
    (by exact_mod_cast three.trans ((le_ceil_mul s0).trans (Nat.mul_le_mul_right _ (le_max_right _ _))))
  exact this.mono (by omega) (by push_cast; exact le_rfl) le_rfl le_rfl

end Shufflemath.HumanTime
