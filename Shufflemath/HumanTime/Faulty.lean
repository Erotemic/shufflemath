module

public import Shufflemath.HumanTime.FourCuts
public import Shufflemath.HumanTime.Mixing
public import Shufflemath.HumanTime.Keeping

@[expose] public section

/-!
# Riffles that sometimes fail

Each riffle does nothing with probability `δ`, independently, but takes its time all the same.
`Script.thin δ as F` averages `F` over the scripts that are left when each riffle of `as` is dropped with probability `δ`,
so `thin 0 as F = F as` (`thin_zero`), and `faultyTV` is the distance from uniform of the averaged law.

One pass keeps two neighbours together with probability `ρ = (1 + δ) / 2` instead of `1 / 2`, and that is all
that changes:

* `faulty_riffles_tv`: `m` riffles of one pile come within `n (n - 1) / 2 · ρ ^ m` of uniform;
* `Script.Plays.faulty_gaps_ge`: with `ρ ^ -L ≤ n - 1`, every legal script has
  `(cap - 1) passes + L cuts ≥ (n - 1) (L - (1 + δ) / (1 - δ) · (1 + (n - 1) ε))`;
* `faulty_hand`: both, priced, for a deck that fits in one hand.  A failure rate `δ` stretches the
  leading term of either bound by the factor `1 / (1 - log₂ (1 + δ))`;
* `Script.Plays.faulty_three_cuts`, `Script.Plays.faulty_four_cuts`, `Script.Plays.faulty_mixing`: as many cuts as with perfect riffles.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Function Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ} {δ : ℝ}

/-! ### Dropping riffles -/

/-- Mean of `F` over the scripts left when each riffle is dropped with probability `δ`. -/
noncomputable def Script.thin (δ : ℝ) : Script ι → (Script ι → ℝ) → ℝ
  | [], F => F []
  | .riffle i :: as, F => δ * thin δ as F + (1 - δ) * thin δ as fun bs => F (.riffle i :: bs)
  | .cut i j k :: as, F => thin δ as fun bs => F (.cut i j k :: bs)
  | .stack i j :: as, F => thin δ as fun bs => F (.stack i j :: bs)

/-- Distance from uniform when each riffle fails with probability `δ`. -/
noncomputable def Script.faultyTV (δ : ℝ) (n : ℕ) (as : Script ι) (r r' : ι) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), |as.thin δ (fun bs => bs.prob r r' σ) - 1 / n.factorial|) / 2

omit [DecidableEq ι] [Fintype ι] in
theorem Script.thin_zero (as : Script ι) (F : Script ι → ℝ) : as.thin 0 F = F as := by
  induction as generalizing F with
  | nil => rfl
  | cons a as ih => cases a <;> simp [thin, ih]

omit [Fintype ι] in
/-- Without failures nothing changes. -/
theorem Script.faultyTV_zero (as : Script ι) (r r' : ι) : as.faultyTV 0 n r r' = as.tv n r r' := by
  simp only [faultyTV, thin_zero, tv]

omit [DecidableEq ι] [Fintype ι] in
lemma Script.thin_mean (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (as : Script ι) : Mean (fun _ => True) (as.thin δ) := by
  induction as with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun f g h => h _ trivial⟩
  | cons a as ih =>
    cases a with
    | riffle i =>
      refine ⟨fun f g => ?_, fun c f => ?_, ?_, fun f g h => ?_⟩
      · simp only [thin, ih.add]; ring
      · simp only [thin, ih.mul]; ring
      · simp only [thin, ih.one]; ring
      · exact add_le_add (mul_le_mul_of_nonneg_left (ih.mono _ _ h) h0)
          (mul_le_mul_of_nonneg_left (ih.mono _ _ fun _ _ => h _ trivial) (by linarith))
    | cut i j k => exact ⟨fun _ _ => ih.add _ _, fun _ _ => ih.mul _ _, ih.one, fun _ _ h =>
        ih.mono _ _ fun _ _ => h _ trivial⟩
    | stack i j => exact ⟨fun _ _ => ih.add _ _, fun _ _ => ih.mul _ _, ih.one, fun _ _ h =>
        ih.mono _ _ fun _ _ => h _ trivial⟩

lemma Mean.abs_le {α : Type*} {P : α → Prop} {T : (α → ℝ) → ℝ} (h : Mean P T) (f : α → ℝ) :
    |T f| ≤ T fun x => |f x| := by
  refine _root_.abs_le.mpr ⟨?_, h.mono _ _ fun x _ => le_abs_self _⟩
  have := h.mono (fun x => -1 * |f x|) f fun x _ => by linarith [neg_abs_le (f x)]
  rw [h.mul] at this; linarith

/-- The faulty script is no further from uniform than the scripts it stands for are on average. -/
theorem Script.faultyTV_le (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (as : Script ι) (r r' : ι) :
    as.faultyTV δ n r r' ≤ as.thin δ fun bs => bs.tv n r r' := by
  have M := as.thin_mean h0 h1
  have e : (as.thin δ fun bs => bs.tv n r r') =
      (∑ σ : Equiv.Perm (Fin n), as.thin δ fun bs => |bs.prob r r' σ - 1 / n.factorial|) / 2 := by
    rw [← M.sum, div_eq_inv_mul, ← M.mul]
    simp only [tv, div_eq_inv_mul]
  rw [e, faultyTV]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by norm_num)
  refine Eq.trans_le ?_ (M.abs_le _)
  have := M.add (fun bs => bs.prob r r' σ) fun _ => -(1 / n.factorial : ℝ)
  rw [M.const] at this
  simp only [sub_eq_add_neg, this]

/-! ### One pile, from above -/

omit [DecidableEq ι] [Fintype ι] in
/-- What halves with every riffle shrinks by `(1 + δ) / 2` with a faulty one. -/
lemma thin_riffles (r : ι) (F : Script ι → ℝ) {A : ℝ} (m : ℕ)
    (h : ∀ k, F (List.replicate k (.riffle r)) ≤ A * (1 / 2) ^ k) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Script.thin δ (List.replicate m (.riffle r)) F ≤ A * ((1 + δ) / 2) ^ m := by
  induction m generalizing F A with
  | zero => simpa [Script.thin] using h 0
  | succ m ih =>
    have a := ih F h
    have b := ih (fun bs => F (.riffle r :: bs)) (A := A / 2) fun k =>
      (h (k + 1)).trans_eq (by rw [pow_succ]; ring)
    rw [List.replicate_succ, Script.thin, pow_succ]
    have := mul_le_mul_of_nonneg_left a h0
    have := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h1)
    linarith

/-- **Riffling one pile with failures.** -/
theorem faulty_riffles_tv (r : ι) (h2 : 2 ≤ n) (m : ℕ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Script.faultyTV δ n (List.replicate m (.riffle r)) r r ≤ n * (n - 1) / 2 * ((1 + δ) / 2) ^ m :=
  (Script.faultyTV_le h0 h1 _ r r).trans <| thin_riffles r _ m (fun k => (riffles_tv r h2 k).trans_eq (by
    rw [pow_succ, div_pow, one_pow]; field_simp)) h0 h1

/-! ### Faulty riffles as a law on words -/

lemma riffle_still {α : Type*} (l : List α) : riffle (List.replicate l.length false) l = l := by
  have : ∀ l : List α, merge (List.replicate l.length false) l [] = l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.replicate_succ, merge, ih]
  simp [riffle, this]

omit [DecidableEq ι] [Fintype ι] in
lemma Script.thin_snoc (as : Script ι) (a : Action ι) (F : Script ι → ℝ) : (as ++ [a]).thin δ F =
    match a with
    | .riffle _ => δ * as.thin δ F + (1 - δ) * as.thin δ fun bs => F (bs ++ [a])
    | _ => as.thin δ fun bs => F (bs ++ [a]) := by
  induction as generalizing F with
  | nil => cases a <;> rfl
  | cons b as ih => cases a <;> cases b <;> simp only [List.cons_append, thin, ih] <;> ring

/-! ### Every faulty script, from below -/

/-- A riffle that does nothing with probability `δ`. -/
noncomputable def WordLaw.faulty (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : WordLaw := .mix h0 h1 .still .coin

theorem keeps_faulty (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : (WordLaw.faulty h0 h1).Keeps ((1 + δ) / 2) := by
  have := keeps_still.mix keeps_coin h0 h1 (by norm_num) (by norm_num) (by linarith)
  rwa [show δ * 1 + (1 - δ) * (1 / 2) = (1 + δ) / 2 by ring] at this

/-- The law of a faulty script, on states. -/
noncomputable abbrev faultyLaw (δ : ℝ) (n : ℕ) (as : Script ι) (r : ι) : ((ι → List ℕ) → ℝ) → ℝ :=
  fun f => as.thin δ fun bs => bs.expect f (newDeck n r)

/-- Each faulty pass keeps a pair with probability `(1 + δ) / 2`. -/
lemma kept_faulty (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (r : ι) (as : Script ι) : Kept ((1 + δ) / 2) n r as (faultyLaw δ n as r) := by
  induction as using List.reverseRecOn with
  | nil => exact .new
  | append_singleton as a ih =>
    have M := Script.thin_mean h0 h1 as
    convert ih.step a _ (keeps_faulty h0 h1) le_rfl using 2 with f
    rw [faultyLaw, Script.thin_snoc]
    simp only [Script.expect_snoc]
    cases a with
    | riffle i =>
      have e : (Action.riffle i).by (WordLaw.faulty h0 h1).mixer f =
          fun S => δ * f S + (1 - δ) * (Action.riffle i).expect f S := funext fun S => by
        simp only [Action.by, WordLaw.mixer, WordLaw.faulty, WordLaw.mix, WordLaw.still, riffle_still, update_eq_self]; rfl
      have lin : ∀ (bs : Script ι) (g : (ι → List ℕ) → ℝ) S, bs.expect (fun S => δ * f S + (1 - δ) * g S) S =
          δ * bs.expect f S + (1 - δ) * bs.expect g S := fun bs g => by
        induction bs with
        | nil => exact fun _ => rfl
        | cons b bs ih =>
          intro S
          cases b with
          | riffle j => simp only [Script.expect, Action.expect, ih, coin_add, coin_mul]
          | cut => exact ih _
          | stack => exact ih _
      simp only [e, faultyLaw, lin, M.add, M.mul]
    | cut i j k => rfl
    | stack i j => rfl

/-- Faulty riffles are one way of mixing piles, so what holds for every way holds for them. -/
lemma handled_faulty (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (r : ι) (as : Script ι) : Handled n r as (faultyLaw δ n as r) :=
  (kept_faulty h0 h1 r as).handled

/-- **Three cuts**, with failures. -/
theorem Script.Plays.faulty_three_cuts {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (hcap : cap < n) (hn : 2 ≤ n) {ε : ℝ} (hε : as.faultyTV δ n r r' ≤ ε) (small : ε < 1 / n) :
    3 ≤ as.total Action.cutCount (newView n r) :=
  h.three_cuts_by (handled_faulty h0 h1 r as) hcap hn hε small

/-- **Four cuts** for two full hands, with failures. -/
theorem Script.Plays.faulty_four_cuts {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (c4 : 4 ≤ cap) (big : 2 * cap ≤ n + 1) {ε : ℝ} (hε : as.faultyTV δ n r r' ≤ ε) (small : ε < 1 / n) :
    4 ≤ as.total Action.cutCount (newView n r) :=
  h.four_cuts_by (handled_faulty h0 h1 r as) c4 big hε small

/-- **Mixing**, with failures: they do not lower the number of stacks. -/
theorem Script.Plays.faulty_mixing {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (hn : 0 < n) {ε : ℝ} (hε : as.faultyTV δ n r r' ≤ ε) (e0 : 0 < ε) (hu : 1 / n + ε < 1) :
    n * Real.log n + (n - cap) * Real.log 2 ≤ n * Real.log cap +
      cap * Real.log 2 * (as.total Action.stackCount (newView n r) : ℕ) + (1 + n * ε) * Real.log (1 + n * ε) :=
  h.mixing_by (handled_faulty h0 h1 r as) hn hε e0 hu

lemma faulty_ratio (h1 : δ < 1) : (1 + δ) / 2 / (1 - (1 + δ) / 2) = (1 + δ) / (1 - δ) := by
  have : 1 - δ ≠ 0 := by linarith
  have e : 1 - (1 + δ) / 2 = (1 - δ) / 2 := by ring
  rw [e]; field_simp

/-- **Every deck, hand, threshold and failure rate.**  With `((1 + δ) / 2) ^ -L ≤ n - 1`, a card sits through about
`L` passes, and a cut saves at most `L` gaps. -/
theorem Script.Plays.faulty_gaps_ge {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (hn : 2 ≤ n)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {ε : ℝ} (hε : as.faultyTV δ n r r' ≤ ε) {L : ℕ}
    (hL : 1 ≤ ((1 + δ) / 2) ^ L * (n - 1)) :
    (n - 1) * (L - (1 + δ) / (1 - δ) * (1 + (n - 1) * ε)) ≤
      as.total Action.gapCount (newView n r) + L * as.total Action.cutCount (newView n r) := by
  have := h.gaps_ge_of_keeps (kept_faulty h0 h1.le r as) hn (by linarith) (by linarith) hε hL
  rwa [faulty_ratio h1] at this

/-- **Passes alone**, priced: a failed riffle costs as much as a good one. -/
theorem Script.Plays.faulty_time_ge [LT ι] [DecidableLT ι] {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (hn : 2 ≤ n) (hM : 1 ≤ cap) (h0 : 0 ≤ δ) (h1 : δ < 1) {ε : ℝ} (hε : as.faultyTV δ n r r' ≤ ε) {ρ x y c : ℚ}
    (hρ : 0 ≤ ρ) (hc : 0 ≤ c) {L : ℕ} (hL : 1 ≤ ((1 + δ) / 2) ^ L * (n - 1))
    (dear : ρ * L ≤ (x + y) * (cap - 1)) :
    ρ * ((n - 1) * (L - (1 + δ) / (1 - δ) * (1 + (n - 1) * ε))) ≤
      (cap - 1) * (as.time (constant ρ x y c) n r : ℝ) := by
  have := h.time_ge_of_keeps (kept_faulty h0 h1.le r as) hn hM (by linarith) (by linarith) hε hρ hc hL dear
  rwa [faulty_ratio h1] at this

/-- **One hand with failures, both directions.**  Let `q = (1 + δ) / 2` and `q ^ -L ≤ n - 1 < q ^ -(L + 1)`.
Riffling `2 L + 2 + k` times reaches `ε = q ^ k`, and no legal script gets there in less time than
`L - (1 + δ) / (1 - δ) · (1 + (n - 1) ε)` riffles, if a cut and a stack cost at least `L / (n - 1)` riffles. -/
theorem faulty_hand {n cap L : ℕ} (hn : 2 ≤ n) (hcap : n ≤ cap) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (low : 1 ≤ ((1 + δ) / 2) ^ L * (n - 1)) (high : ((1 + δ) / 2) ^ (L + 1) * (n - 1) ≤ 1) (k : ℕ) {ρ x y c : ℚ}
    (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (dear : ρ * L ≤ (x + y) * (n - 1)) :
    (∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays cap n 0 0 ∧ as.faultyTV δ n 0 0 ≤ ((1 + δ) / 2) ^ k ∧
      as.time (constant ρ x y c) n 0 = ρ * (2 * L + 2 + k)) ∧
    ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (as : Script ι) (r r' : ι), as.Plays cap n r r' →
      as.faultyTV δ n r r' ≤ ((1 + δ) / 2) ^ k →
        ρ * (L - (1 + δ) / (1 - δ) * (1 + (n - 1) * ((1 + δ) / 2) ^ k)) ≤
          (as.time (constant ρ x y c) n r : ℝ) := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have legal := riffles_legal (cap := cap) (0 : Fin 1) hn hcap (2 * L + 2 + k)
      (l := (List.range n).map some) (by simp)
    refine ⟨0, List.replicate (2 * L + 2 + k) (.riffle 0), ⟨legal.1, legal.2⟩,
      (faulty_riffles_tv 0 hn _ h0 h1.le).trans ?_, ?_⟩
    · set q := (1 + δ) / 2 with hq
      have q0 : 0 ≤ q := by positivity
      have sq : (q ^ (L + 1) * (n - 1)) * (q ^ (L + 1) * (n - 1)) ≤ 1 :=
        mul_le_one₀ high (mul_nonneg (by positivity) (by linarith)) high
      calc (n * (n - 1) / 2 * q ^ (2 * L + 2 + k) : ℝ)
          ≤ (n - 1) * (n - 1) * q ^ (2 * L + 2 + k) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith
        _ = (q ^ (L + 1) * (n - 1)) * (q ^ (L + 1) * (n - 1)) * q ^ k := by
            rw [show 2 * L + 2 + k = (L + 1) + (L + 1) + k by ring, pow_add, pow_add]; ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) sq
    · rw [Script.time, time_constant]
      have := one_hand_tally (n := n) (2 * L + 2 + k)
      rw [total_tally] at this
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2.1, this.2.2.1, this.2.2.2]; push_cast; ring
  · intro ι _ _ as r r' h tv
    have := h.cap_le.faulty_time_ge hn (by omega) h0 h1 tv hρ hc low dear
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < n - 1 by linarith)
    linarith

end Shufflemath.HumanTime
