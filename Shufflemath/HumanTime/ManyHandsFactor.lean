module

public import Shufflemath.HumanTime.EvenRate
public import Shufflemath.HumanTime.EveryDeckFactor
public import Shufflemath.HumanTime.ManyHands
public import Shufflemath.HumanTime.Mixing

@[expose] public section

/-!
# Three and more hands: a factor for decks of real size

`hands_factor` compares one plan with every legal script, for any number `p` of piles, any deck, hand and threshold
`2 ^ -k`, and all constant prices at which carrying a packet costs no more than a cut and a stack.  Its hypotheses are two checks on
numbers: the rate of the even table (`Rated`), and a count of cuts by entropy (`FewerCuts`).
-/

namespace Shufflemath.HumanTime

open FiniteDeck

variable {N cap p q k l K R s : ℕ}

/-- Cards of pile `u` beyond `p` blocks of `q`, if `N` cards are dealt into `p` piles as evenly as possible. -/
def beyond (N p q : ℕ) (u : Fin p) : ℕ := (N + u) / p - p * q

/-- Riffles of each pile in each phase, for `R + 1` routes. -/
def phaseRiffles (N p k R : ℕ) : ℕ := riffles (Nat.log 2 (N - 1)) (k + 2 + Nat.clog 2 ((R + 2) * p))

/-- **A plan for `p` piles**, if the rate of the table is good enough. -/
theorem hands_reach (p2 : 2 ≤ p) (hcap : N ≤ p * cap) (q0 : 0 < q) (two : p * q + 2 ≤ N / p) {g c : ℚ}
    (h : Rated N p q (beyond N p q) (N / p) K R g c (1 / 2 ^ (k + 1))) :
    ∃ M ≤ 2 * routeCuts p (R + 1), Reaches cap N (1 / 2 ^ k)
      ((R + 2) * p * phaseRiffles N p k R, routeCuts p (R + 1), routeCuts p (R + 1), M) := by
  have p0 : 0 < p := by omega
  have least : ∀ v, N / p ≤ (N + v) / p := fun v => Nat.div_le_div_right (Nat.le_add_right N v)
  have size : ∀ u : Fin p, (N + u) / p = p * q + beyond N p q u := fun u => by have := least u; unfold beyond; omega
  obtain ⟨M, hM, t, as, h1, h2, h3⟩ := transpose_reaches (N := N) (m := fun v => (N + v) / p) (r := beyond N p q) (cap := cap) p2
    (before_even p0 N) size (fun u => by have := least u; unfold beyond; omega) (fun v => by have := least v; omega)
    (fun u => Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by have := u.isLt; rw [Nat.mul_succ]; omega))) q0 (Nat.succ_pos R)
    (phaseRiffles N p k R) (by positivity) (h.powers_le p0)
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

lemma FewerCuts.cuts {ι : Type} [LinearOrder ι] [Fintype ι] {bs : Script ι} {r r' : ι} (few : FewerCuts N cap k s) (hN : 0 < N)
    (hM : 0 < cap) (h : bs.Plays cap N r r') (hε : bs.tv N r r' ≤ 1 / 2 ^ k) (small : 1 / (N : ℚ) + 1 / 2 ^ k < 1) :
    s ≤ bs.total Action.cutCount (newView N r) := by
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
  let orders := Nat.log 2 N.factorial - Nat.log 2 (N - 1) - 1
  max (((R + 2) * p * phaseRiffles N p k R * cap + orders - 1) / orders) ((3 * routeCuts p (R + 1) + s - 1) / s)

lemma le_ceil_mul {a b : ℕ} (hb : 0 < b) : a ≤ (a + b - 1) / b * b := by
  have := Nat.lt_div_mul_add (a := a + b - 1) hb
  omega

/-- **Any number of hands**: one script within `handsFactor` of the fastest at all constant prices at which a carried packet costs at
most a cut and a stack, for all thresholds from `2 ^ -k` to `2 ^ -l`. -/
theorem hands_factor (p2 : 2 ≤ p) (hN : 4 ≤ N) (hcap : N ≤ p * cap) (q0 : 0 < q) (two : p * q + 2 ≤ N / p) (l0 : 0 < l) {g c : ℚ}
    (h : Rated N p q (beyond N p q) (N / p) K R g c (1 / 2 ^ (k + 1))) (s0 : 0 < s) (few : FewerCuts N cap l s) :
    ∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays cap N 0 0 ∧ as.tv N 0 0 ≤ 1 / 2 ^ k ∧
      ∀ ρ x y c : ℚ, 0 ≤ ρ → 0 ≤ c → c ≤ x + y →
        ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' → bs.tv N r r' ≤ 1 / 2 ^ l →
          as.time (constant ρ x y c) N 0 ≤ handsFactor N cap p k R s * bs.time (constant ρ x y c) N r := by
  obtain ⟨M, hM, plan⟩ := hands_reach p2 hcap q0 two h
  obtain ⟨t, as, h1, h2, h3⟩ := plan.time
  refine ⟨t, as, h1, h2.trans (by push_cast; exact le_rfl), fun ρ x y c hρ hc hcx ι _ _ bs r r' play hε => ?_⟩
  have M0 : 0 < cap := Nat.pos_of_ne_zero fun z => by rw [z] at hcap; omega
  have small : 1 / (N : ℚ) + 1 / 2 ^ l < 1 := by
    have a : 1 / (N : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
    have b : 1 / (2 : ℚ) ^ l ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by simpa using pow_le_pow_right₀ (one_le_two : (1 : ℚ) ≤ 2) l0)
    linarith
  have small' : 1 / (N : ℝ) + 1 / 2 ^ l < 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr small
    push_cast at this; exact this
  obtain ⟨-, PD⟩ := passes_general play (by omega) hε small'
  have C := few.cuts (by omega) M0 play hε small
  have large := orders_large hN
  set F := handsFactor N cap p k R s with hF
  set P := bs.total Action.passCount (newView N r)
  set D := bs.total Action.cutCount (newView N r)
  set A := (R + 2) * p * phaseRiffles N p k R with hA
  set E := Nat.log 2 N.factorial - Nat.log 2 (N - 1) - 1 with hE
  have forCuts : 3 * routeCuts p (R + 1) ≤ F * D :=
    (le_ceil_mul s0).trans (Nat.mul_le_mul (le_max_right _ _) C)
  have forPasses : A ≤ F * P := by
    have a : A * cap ≤ F * E := (le_ceil_mul (by omega)).trans (Nat.mul_le_mul_right E (le_max_left _ _))
    have b : F * E ≤ F * (cap * P) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right ((a.trans b).trans (le_of_eq (by ring))) M0
  have hxy : 0 ≤ x + y := hc.trans hcx
  have low := play.time_constant_ge (ρ := ρ) (x := x) (y := y) (c := c) (by omega) hc le_rfl
  have f := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℚ) F)
  have p' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ).mpr forPasses) hρ
  have q' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ).mpr forCuts) hxy
  have m := mul_le_mul hcx (Nat.cast_le (α := ℚ).mpr hM) (Nat.cast_nonneg _) hxy
  rw [h3]
  push_cast at p' q' f m ⊢
  linarith

end Shufflemath.HumanTime
