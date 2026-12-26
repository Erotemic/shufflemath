module

public import Shufflemath.HumanTime.EveryDeckFactor

@[expose] public section

/-!
# Imperfect riffles: every deck, every hand, every threshold

`every_riffle`: let every riffle follow the same law `Q`, which is only asked to be the ideal riffle with some probability `θ > 0`, on the
sizes of piles that are riffled.  Then for every deck, hand, threshold and all constant prices there is a plan, and an explicit factor
by which it can be slower than the fastest legal script that is riffled by `Q` too.

* `every_faulty`: riffles that fail with probability `δ`;
* `every_clumpy`: riffles where the next card comes from the same packet as the last with probability `ρ`;
* `every_clumpy_faulty`: both.

A deck that fits in one hand is only riffled.  A larger one is laid out card by card, and neighbours are riffled two by two: with two cards
`θ` is largest.  Like `every_deck` this is a guarantee; the factor is far too large to be of practical use.
-/

namespace Shufflemath.HumanTime

open Function Finset FiniteDeck

variable {N cap k : ℕ} {θ δ ρ : ℝ} {Q : WordLaw}

/-! ### What any script needs -/

section any
variable {ι : Type*} [LinearOrder ι] [Fintype ι] {as : Script ι} {r r' : ι}

omit [Fintype ι] in
/-- Without a riffle every card stays known. -/
lemma all_known (as : Script ι) (h : as.total Action.passCount (newView N r) = 0) : ∀ i, ∀ o ∈ as.view (newView N r) i, o.isSome := by
  induction as using List.reverseRecOn with
  | nil =>
    intro i o ho
    by_cases hi : i = r
    · subst hi
      change o ∈ onePile i _ i at ho
      rw [onePile_same] at ho
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp ho; rfl
    · change o ∈ onePile r _ i at ho
      rw [onePile_other hi] at ho; simp at ho
  | append_singleton as a ih =>
    rw [Script.total_snoc] at h
    have ih := ih (by omega)
    rw [Script.view_snoc]
    intro x o ho
    cases a with
    | riffle i => simp [Action.passCount] at h
    | cut i j k =>
      simp only [Action.view, doCut, update_apply] at ho
      split_ifs at ho
      · exact ih i o (List.mem_of_mem_take ho)
      · exact ih i o (List.mem_of_mem_drop ho)
      · exact ih x o ho
    | stack i j =>
      simp only [Action.view, doStack, update_apply] at ho
      split_ifs at ho
      · simp at ho
      · rcases List.mem_append.mp ho with ho | ho
        exacts [ih i o ho, ih j o ho]
      · exact ih x o ho

/-- However piles are riffled: one pass at least, and `(N - 1) / cap` cuts. -/
lemma Script.Plays.needs_any (h : as.Plays cap N r r') {T : ((ι → List ℕ) → ℝ) → ℝ} (H : Handled N r as T) (hN : 0 < N) (hc : 0 < cap)
    (small : 1 / N + lawTV N T r' < 1) :
    1 ≤ as.total Action.passCount (newView N r) ∧ (N - 1) / cap ≤ as.total Action.cutCount (newView N r) := by
  have none := h.none_known_by H small
  constructor
  · by_contra z
    have all := all_known as (N := N) (r := r) (by omega) r'
    have := List.countP_eq_length.mpr all
    rw [known] at none
    rw [none, h.length] at this; omega
  · have := needed_total hc h.legal
    have zero : needed cap (as.view (newView N r)) = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases hi : i = r'
      · subst hi; simp [none]
      · simp [h.ends i hi, known]
    omega

end any

/-! ### Plans -/

/-- Windows of two cards played, over all sweeps. -/
def pairCount (N k : ℕ) : ℕ := slowness (N - 1) * (Nat.log 2 N.factorial + 1 + 2 * (k + 1)) * (N - 1)

/-- Riffles of each window. -/
noncomputable def pairTurns (θ : ℝ) (N k : ℕ) : ℕ := turnCount θ 1 (k + 1 + Nat.clog 2 (pairCount N k))

lemma two_cards : rifflePassTV 2 1 ≤ 1 / 4 := by decide +kernel

/-- **A deck in one hand**: riffle it. -/
theorem one_hand_by (hN : 2 ≤ N) (hcap : N ≤ cap) (h : Q.Has θ N) (h1 : θ ≤ 1) (k : ℕ) :
    let r := turnCount θ (riffles (Nat.log 2 (N - 1)) 3) k
    ∃ as : Script (Fin 1), as.Plays cap N 0 0 ∧ as.tvBy Q N 0 0 ≤ 1 / 2 ^ k ∧ as.total Action.tally (newView N 0) = (r, 0, 0, 0) := by
  intro r
  have legal := riffles_legal (cap := cap) (0 : Fin 1) hN hcap r (l := (List.range N).map some) (by simp)
  have plays : Script.Plays cap N (List.replicate r (.riffle (0 : Fin 1))) 0 0 := ⟨legal.1, legal.2⟩
  refine ⟨_, plays, ((handled_run Q 0 _).isLaw plays.legal).tv_le plays.ends fun E _ => ?_, one_hand_tally r⟩
  have start : newDeck N (0 : Fin 1) 0 = List.ofFn fun i : Fin N => (i : ℕ) := by
    rw [newDeck, onePile_same]; exact List.ext_getElem (by simp) (by simp)
  rw [run_passes Q 0 r _ _ _ start]
  simp only [update_self]
  have near := turns_few h h1 (by omega) (R := riffles (Nat.log 2 (N - 1)) 3)
    ((few_left (by omega) le_rfl (by norm_num)).trans (by norm_num)) k (within_event E) 1
  rw [avg_event, one_mul] at near
  change _ ≤ (onePassBy Q N)^[r] (fun σ => if E (deck σ) then (1 : ℝ) else 0) 1
  linarith [(abs_le.mp near).1]

/-- **A deck of more than one hand**: riffle neighbours two by two. -/
theorem pairs_by (hN : 2 ≤ N) (hcap : 2 ≤ cap) (h : Q.Has θ 2) (h1 : θ ≤ 1) (k : ℕ) :
    ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays cap N 0 0 ∧ as.tvBy Q N 0 0 ≤ 1 / 2 ^ k ∧ as.total Action.tally (newView N 0) =
      (pairCount N k * pairTurns θ N k, pairCount N k + (N - 1), pairCount N k + (N - 1), 0) := by
  set J := k + 1 + Nat.clog 2 (pairCount N k)
  obtain ⟨p, as, a, b, c⟩ := row_reaches_by (Q := Q) (cap := cap) (N := N) (m := N - 1) (b := 1) (r := pairTurns θ N k)
    (D := Nat.log 2 N.factorial + 1) (k := k + 1) (e := 1 / 2 ^ J) (by omega) one_pos (by omega) (by omega) (by omega)
    (Nat.lt_pow_succ_log_self (by norm_num) _).le fun i hi g hg => by
      have w : wide N 1 i = 2 := by change min (2 * 1) (N - i * 1) = 2; omega
      revert g
      rw [w]
      intro g hg
      have := turns_few h h1 (by norm_num) two_cards J hg 1
      rwa [one_mul] at this
  refine ⟨p, as, a, b.trans ?_, c⟩
  have big : (pairCount N k : ℝ) ≤ 2 ^ Nat.clog 2 (pairCount N k) := by exact_mod_cast Nat.le_pow_clog (by norm_num) _
  have e : (2 : ℝ) ^ J = 2 ^ (k + 1) * 2 ^ Nat.clog 2 (pairCount N k) := pow_add _ _ _
  have c0 : (0 : ℝ) < 2 ^ Nat.clog 2 (pairCount N k) := by positivity
  have same : ((slowness (N - 1) * (Nat.log 2 N.factorial + 1 + 2 * (k + 1)) : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) = pairCount N k := by
    rw [pairCount]; push_cast; ring
  rw [same, e]
  have : (pairCount N k : ℝ) * (1 / (2 ^ (k + 1) * 2 ^ Nat.clog 2 (pairCount N k))) ≤ 1 / 2 ^ (k + 1) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left big (by positivity)
  have half : (1 : ℝ) / 2 ^ k = 1 / 2 ^ (k + 1) + 1 / 2 ^ (k + 1) := by rw [pow_succ]; field_simp; norm_num
  linarith

/-! ### Both directions -/

/-- **How far the plan can be from the fastest script.** -/
noncomputable def factorBy (θ : ℝ) (N cap k : ℕ) : ℕ :=
  if N ≤ cap then turnCount θ (riffles (Nat.log 2 (N - 1)) 3) k else pairCount N k * pairTurns θ N k + pairCount N k + (N - 1)

/-- **Every riffle that is sometimes ideal**, every deck, hand and threshold, all constant prices. -/
theorem every_riffle (hN : 2 ≤ N) (hcap : 2 ≤ cap) (h : Q.Has θ (if N ≤ cap then N else 2)) (h1 : θ ≤ 1) {ε : ℝ} (small : 1 / N + ε < 1)
    (hk : 1 / 2 ^ k ≤ ε) :
    ∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays cap N 0 0 ∧ as.tvBy Q N 0 0 ≤ ε ∧
      ∀ ρ x y c : ℚ, 0 ≤ ρ → 0 ≤ x + y → 0 ≤ c →
        ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' → bs.tvBy Q N r r' ≤ ε →
          as.time (constant ρ x y c) N 0 ≤ factorBy θ N cap k * bs.time (constant ρ x y c) N r := by
  have n0 : 0 < N := by omega
  have price : ∀ {t : ℕ} {as : Script (Fin (t + 1))} {R C : ℕ}, as.total Action.tally (newView N 0) = (R, C, C, 0) →
      ∀ ρ x y c : ℚ, as.time (constant ρ x y c) N 0 = ρ * R + (x + y) * C := fun h ρ x y c => by
    rw [total_tally] at h
    simp only [Prod.mk.injEq] at h
    rw [Script.time, time_constant, h.1, h.2.1, h.2.2.1, h.2.2.2]; push_cast; ring
  have low : ∀ {ι : Type} [LinearOrder ι] [Fintype ι] {bs : Script ι} {r r' : ι}, bs.Plays cap N r r' → bs.tvBy Q N r r' ≤ ε →
      1 ≤ bs.total Action.passCount (newView N r) ∧ (N - 1) / cap ≤ bs.total Action.cutCount (newView N r) := fun h hε =>
    h.needs_any (handled_run Q _ _) n0 (by omega) (by change 1 / (N : ℝ) + Script.tvBy Q N _ _ _ < 1; linarith)
  have main : ∀ {t : ℕ} {as : Script (Fin (t + 1))} {R C X : ℕ}, as.total Action.tally (newView N 0) = (R, C, C, 0) → R ≤ X →
      (C ≤ X ∧ cap < N ∨ C = 0) → ∀ ρ x y c : ℚ, 0 ≤ ρ → 0 ≤ x + y → 0 ≤ c →
        ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' → bs.tvBy Q N r r' ≤ ε →
          as.time (constant ρ x y c) N 0 ≤ X * bs.time (constant ρ x y c) N r := by
    intro t as R C X count RX CX ρ x y c hρ hxy hc ι _ _ bs r r' hb hε
    obtain ⟨P1, C1⟩ := low hb hε
    set P := bs.total Action.passCount (newView N r)
    set C' := bs.total Action.cutCount (newView N r)
    have p : (R : ℚ) ≤ X * P := by exact_mod_cast RX.trans (Nat.le_mul_of_pos_right _ P1)
    have q : (C : ℚ) ≤ X * C' := by
      rcases CX with ⟨CX, big⟩ | z
      · have : 1 ≤ C' := le_trans ((Nat.one_le_div_iff (by omega)).mpr (by omega)) C1
        exact_mod_cast CX.trans (Nat.le_mul_of_pos_right _ this)
      · rw [z]; push_cast; positivity
    have f := mul_le_mul_of_nonneg_left (hb.time_constant_ge n0 (ρ := ρ) (x := x) (y := y) (c := c) hc le_rfl) (Nat.cast_nonneg (α := ℚ) X)
    rw [price count]
    have p := mul_le_mul_of_nonneg_left p hρ
    have q := mul_le_mul_of_nonneg_left q hxy
    linarith
  by_cases one : N ≤ cap
  · rw [ite_eq_left one] at h
    obtain ⟨as, a, b, c⟩ := one_hand_by hN one h h1 k
    exact ⟨0, as, a, b.trans hk, main c (by rw [factorBy, ite_eq_left one]) (.inr rfl)⟩
  · rw [ite_eq_right one] at h
    obtain ⟨t, as, a, b, c⟩ := pairs_by hN hcap h h1 k
    refine ⟨t, as, a, b.trans hk, main c ?_ (.inl ⟨?_, by omega⟩)⟩ <;> rw [factorBy, ite_eq_right one] <;> omega

/-- **Riffles that fail** with probability `δ`. -/
theorem every_faulty (hN : 2 ≤ N) (hcap : 2 ≤ cap) (h0 : 0 ≤ δ) (h1 : δ < 1) {ε : ℝ} (small : 1 / N + ε < 1) (hk : 1 / 2 ^ k ≤ ε) :
    ∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays cap N 0 0 ∧ as.tvBy (.faulty h0 h1.le) N 0 0 ≤ ε ∧
      ∀ ρ x y c : ℚ, 0 ≤ ρ → 0 ≤ x + y → 0 ≤ c →
        ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' → bs.tvBy (.faulty h0 h1.le) N r r' ≤ ε →
          as.time (constant ρ x y c) N 0 ≤ factorBy (1 - δ) N cap k * bs.time (constant ρ x y c) N r :=
  every_riffle hN hcap (has_faulty h0 h1 _) (by linarith) small hk

lemma clump_le_one (h0 : 0 < ρ) (h1 : ρ < 1) (s : ℕ) : (2 * min ρ (1 - ρ)) ^ s ≤ 1 :=
  pow_le_one₀ (by have : 0 < min ρ (1 - ρ) := lt_min h0 (by linarith)
                  positivity) (by
    rcases le_total ρ (1 - ρ) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith)

/-- **Clumpy riffles**, with clumps of mean length `1 / (1 - ρ)`. -/
theorem every_clumpy (hN : 2 ≤ N) (hcap : 2 ≤ cap) (h0 : 0 < ρ) (h1 : ρ < 1) {ε : ℝ} (small : 1 / N + ε < 1) (hk : 1 / 2 ^ k ≤ ε) :
    ∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays cap N 0 0 ∧ as.tvBy (.clumpy h0.le h1.le) N 0 0 ≤ ε ∧
      ∀ q x y c : ℚ, 0 ≤ q → 0 ≤ x + y → 0 ≤ c →
        ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' → bs.tvBy (.clumpy h0.le h1.le) N r r' ≤ ε →
          as.time (constant q x y c) N 0 ≤
            factorBy ((2 * min ρ (1 - ρ)) ^ (if N ≤ cap then N else 2)) N cap k * bs.time (constant q x y c) N r :=
  every_riffle hN hcap (has_clumpy h0 h1 _) (clump_le_one h0 h1 _) small hk

/-- **Clumpy riffles that also fail.** -/
theorem every_clumpy_faulty (hN : 2 ≤ N) (hcap : 2 ≤ cap) (h0 : 0 < ρ) (h1 : ρ < 1) (d0 : 0 ≤ δ) (d1 : δ < 1) {ε : ℝ} (small : 1 / N + ε < 1)
    (hk : 1 / 2 ^ k ≤ ε) :
    ∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays cap N 0 0 ∧ as.tvBy (.mix d0 d1.le .still (.clumpy h0.le h1.le)) N 0 0 ≤ ε ∧
      ∀ q x y c : ℚ, 0 ≤ q → 0 ≤ x + y → 0 ≤ c →
        ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' →
          bs.tvBy (.mix d0 d1.le .still (.clumpy h0.le h1.le)) N r r' ≤ ε → as.time (constant q x y c) N 0 ≤
            factorBy ((1 - δ) * (2 * min ρ (1 - ρ)) ^ (if N ≤ cap then N else 2)) N cap k * bs.time (constant q x y c) N r :=
  every_riffle hN hcap ((has_clumpy h0 h1 _).fail d0 d1)
    (by nlinarith [(has_clumpy h0 h1 (if N ≤ cap then N else 2)).pos, clump_le_one h0 h1 (if N ≤ cap then N else 2)]) small hk

end Shufflemath.HumanTime
