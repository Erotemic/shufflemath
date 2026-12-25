module

public import Shufflemath.HumanTime.OneHand

@[expose] public section

/-!
# Passes that keep neighbours together, whatever the riffle

A riffle is a law on words (`WordLaw`): from which packet each card of the result comes.  It `Keeps ρ` if a word with two
equal letters at a given place is, with total weight `ρ`, some law on words with that letter doubled.  Then each pair of
neighbours stays together with probability `ρ`, and each place gets a pair that stayed with probability `ρ`.

* fair coins keep `1 / 2` (`keeps_coin`);
* clumpy riffles, where the next card comes from the same packet as the last one with probability `ρ`, keep `ρ` (`keeps_clumpy`);
* a riffle that fails keeps `1` (`keeps_still`), and mixtures keep the average (`WordLaw.Keeps.mix`).

`Script.Plays.gaps_ge_of_keeps`: if every pass keeps at least `ρ`, not always the same way, then with `ρ ^ -L ≤ n - 1`
every legal script has `(gaps riffled) + L cuts ≥ (n - 1) (L - ρ / (1 - ρ) · (1 + (n - 1) ε))`.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Function Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ} {δ ρ : ℝ}

/-! ### Laws on words -/

lemma Mean.mix {α : Type*} {P : α → Prop} {T U : (α → ℝ) → ℝ} (hT : Mean P T) (hU : Mean P U) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) : Mean P fun f => δ * T f + (1 - δ) * U f where
  add f g := by rw [hT.add, hU.add]; ring
  mul c f := by rw [hT.mul, hU.mul]; ring
  one := by rw [hT.one, hU.one]; ring
  mono f g h := add_le_add (mul_le_mul_of_nonneg_left (hT.mono _ _ h) h0)
    (mul_le_mul_of_nonneg_left (hU.mono _ _ h) (by linarith))

/-- Means over finitely many things can be swapped with any mean. -/
lemma Mean.swap {α β : Type*} {P : α → Prop} {Q : β → Prop} {T : (α → ℝ) → ℝ} {U : (β → ℝ) → ℝ} (hT : Mean P T)
    (hU : Mean Q U) (t : Finset β) (ht : ∀ b, Q b → b ∈ t) (f : α → β → ℝ) :
    T (fun a => U (f a)) = U fun b => T fun a => f a b := by
  classical
  have e : ∀ g : β → ℝ, U g = ∑ b ∈ t, U (fun c => if c = b then 1 else 0) * g b := fun g => by
    simp only [mul_comm _ (g _), ← hU.mul, ← hU.sum]
    refine hU.congr fun b hb => ?_
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc.symm]) fun h => (h (ht b hb)).elim]; simp
  rw [e, funext fun a => e (f a), hT.sum]
  exact sum_congr rfl fun b _ => hT.mul _ _

/-- For each pile size a law on words. -/
structure WordLaw where
  mean : ℕ → (List Bool → ℝ) → ℝ
  is : ∀ s, Mean (fun w => w.length = s) (mean s)

/-- Riffling by such words. -/
noncomputable def WordLaw.mixer (Q : WordLaw) : Mixer where
  mean l f := Q.mean l.length fun w => f (riffle w l)
  perm _ := ⟨fun _ _ => (Q.is _).add _ _, fun _ _ => (Q.is _).mul _ _, (Q.is _).one, fun _ _ h =>
    (Q.is _).mono _ _ fun _ hw => h _ (riffle_perm hw)⟩

/-- Each pair stays together with probability `ρ`, and each place gets a pair that did with probability `ρ`. -/
def WordLaw.Keeps (Q : WordLaw) (ρ : ℝ) : Prop := ∀ m, ∃ U : (List Bool → ℝ) → ℝ, Mean (fun w => w.length = m) U ∧
  ∀ g < m, ∀ F : List Bool → ℝ, Q.mean (m + 1) (fun w => if Same w g then F w else 0) = ρ * U fun w => F (dup g w)

/-- Fair coins: the GSR riffle. -/
noncomputable def WordLaw.coin : WordLaw where
  mean := HumanTime.coin
  is _ := ⟨fun _ _ => coin_add _ _ _, fun _ _ => coin_mul _ _ _, coin_const _ _, fun _ _ h => coin_mono h⟩

/-- No cut: nothing moves. -/
def WordLaw.still : WordLaw where
  mean s f := f (List.replicate s false)
  is s := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ h => h _ (by simp)⟩

/-- The next letter is `b`, the last one, with probability `ρ`. -/
noncomputable def clump (ρ : ℝ) : Bool → ℕ → (List Bool → ℝ) → ℝ
  | _, 0, F => F []
  | b, s + 1, F => ρ * clump ρ b s (fun w => F (b :: w)) + (1 - ρ) * clump ρ (!b) s fun w => F ((!b) :: w)

lemma clump_mean (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (b : Bool) (s : ℕ) : Mean (fun w => w.length = s) (clump ρ b s) := by
  induction s generalizing b with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ h => h _ rfl⟩
  | succ s ih =>
    have push : ∀ c b : Bool, Mean (fun w => w.length = s + 1) fun F => clump ρ c s fun w => F (b :: w) := fun c b =>
      ⟨fun _ _ => (ih c).add _ _, fun _ _ => (ih c).mul _ _, (ih c).one, fun _ _ h =>
        (ih c).mono _ _ fun w hw => h _ (by simp [hw])⟩
    exact (push b b).mix (push (!b) (!b)) h0 h1

/-- Clumpy riffles: the first card comes from either packet, each later one from the same packet as the last with
probability `ρ`.  Clumps have mean length `1 / (1 - ρ)`. -/
noncomputable def WordLaw.clumpy (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : WordLaw where
  mean s F := 1 / 2 * clump ρ true s F + (1 - 1 / 2) * clump ρ false s F
  is s := (clump_mean h0 h1 true s).mix (clump_mean h0 h1 false s) (by norm_num) (by norm_num)

noncomputable def WordLaw.mix (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (Q R : WordLaw) : WordLaw where
  mean s f := δ * Q.mean s f + (1 - δ) * R.mean s f
  is s := (Q.is s).mix (R.is s) h0 h1

theorem keeps_coin : WordLaw.coin.Keeps (1 / 2) := fun m =>
  ⟨coin m, WordLaw.coin.is m, fun _ hg F => (coin_same hg F).trans (by ring)⟩

theorem keeps_still : WordLaw.still.Keeps 1 := fun m => by
  refine ⟨WordLaw.still.mean m, WordLaw.still.is m, fun g hg F => ?_⟩
  have e : dup g (List.replicate m false) = List.replicate (m + 1) false := by
    simp [dup]; omega
  simp only [WordLaw.still, e, one_mul]
  exact ite_eq_left (by simp [Same, hg, hg.le])

lemma clump_same {m h : ℕ} (hh : h < m) (b : Bool) (F : List Bool → ℝ) :
    clump ρ b (m + 1) (fun w => if Same w h then F w else 0) = ρ * clump ρ b m fun w => F (dup h w) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction h generalizing m b F with
  | zero =>
    have z : ∀ (c : Bool) s, clump ρ c s (fun _ => 0) = 0 := fun c s => by
      induction s generalizing c with
      | zero => rfl
      | succ s ih => simp [clump, ih]
    simp only [clump, dup, Same, List.take_succ_cons, List.take_zero, List.drop_zero,
      List.singleton_append, List.getElem?_cons_zero, List.getElem?_cons_succ, zero_add]
    cases b <;> simp [z] <;> ring
  | succ h ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have p := fun c : Bool => ih c (fun w => F (c :: w)) m (by omega)
    refine (congrArg₂ (fun x y : ℝ => ρ * x + (1 - ρ) * y) (p b) (p !b)).trans ?_
    simp only [clump, dup, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    ring

theorem keeps_clumpy (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : (WordLaw.clumpy h0 h1).Keeps ρ := fun m =>
  ⟨(WordLaw.clumpy h0 h1).mean m, (WordLaw.clumpy h0 h1).is m, fun g hg F => by
    simp only [WordLaw.clumpy, clump_same hg]; ring⟩

/-- A mixture keeps the average. -/
theorem WordLaw.Keeps.mix {Q R : WordLaw} {κ ν : ℝ} (hQ : Q.Keeps κ) (hR : R.Keeps ν) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (k0 : 0 ≤ κ)
    (v0 : 0 ≤ ν) (pos : 0 < δ * κ + (1 - δ) * ν) : (WordLaw.mix h0 h1 Q R).Keeps (δ * κ + (1 - δ) * ν) := fun m => by
  obtain ⟨U, hU, u⟩ := hQ m
  obtain ⟨V, hV, v⟩ := hR m
  have a : 0 ≤ (1 - δ) * ν := mul_nonneg (by linarith) v0
  refine ⟨_, hU.mix hV (δ := δ * κ / (δ * κ + (1 - δ) * ν)) (by positivity) ((div_le_one pos).mpr (by linarith)), fun g hg F => ?_⟩
  simp only [WordLaw.mix, u g hg, v g hg]
  field_simp
  ring

/-! ### Scripts whose passes keep at least `ρ` -/

/-- `T` is a law of the state after the script, when every pass keeps at least `ρ`. -/
inductive Kept (ρ : ℝ) (n : ℕ) (r : ι) : Script ι → (((ι → List ℕ) → ℝ) → ℝ) → Prop
  | new : Kept ρ n r [] fun f => f (newDeck n r)
  | step {as : Script ι} {T : ((ι → List ℕ) → ℝ) → ℝ} (h : Kept ρ n r as T) (a : Action ι) (Q : WordLaw) {κ : ℝ}
      (hQ : Q.Keeps κ) (hκ : ρ ≤ κ) : Kept ρ n r (as ++ [a]) fun f => T (a.by Q.mixer f)

omit [Fintype ι] in
lemma Kept.handled {r : ι} {as : Script ι} {T : ((ι → List ℕ) → ℝ) → ℝ} (h : Kept ρ n r as T) : Handled n r as T := by
  induction h with
  | new => exact .new
  | step _ a Q _ _ ih => exact ih.step a Q.mixer

/-! ### Wear -/

/-- `x ^ k` for a living pair that has sat through `k` passes. -/
def wear (x : ℝ) : Option ℕ → ℝ
  | none => 0
  | some k => x ^ k

def wearLoad (x μ : ℝ) : Option ℕ → ℝ
  | none => 0
  | some k => x ^ k * (μ - k)

lemma wearLoad_le {x : ℝ} (hx : 0 ≤ x) (μ : ℝ) (o : Option ℕ) : wearLoad x μ o ≤ μ * wear x o := by
  cases o with
  | none => simp [wearLoad, wear]
  | some k =>
    simp only [wearLoad, wear]
    have : (0 : ℝ) ≤ x ^ k * k := by positivity
    linarith

lemma wear_map (x : ℝ) (o : Option ℕ) : wear x (o.map (· + 1)) = x * wear x o := by
  cases o <;> simp [wear, pow_succ, mul_comm]

lemma wearLoad_map {x : ℝ} (e : ρ * x = 1) (μ : ℝ) (o : Option ℕ) :
    ρ * wearLoad x μ (o.map (· + 1)) = wearLoad x μ o - wear x o := by
  cases o with
  | none => simp [wearLoad, wear]
  | some k =>
    simp only [wearLoad, wear, Option.map_some, pow_succ]; push_cast
    linear_combination x ^ k * (μ - (k + 1)) * e

variable {D : ι → List (Option ℕ)}

/-- As `Marked`, for pairs that survive a pass with probability `1 / x`. -/
structure Worn (n : ℕ) (x : ℝ) (J : ((ι → List ℕ) × Marks ι → ℝ) → ℝ) (D : ι → List (Option ℕ))
    (G C : ℕ) : Prop where
  mean : Mean (Truthful n D) J
  place : ∀ i g, J (fun p => wear x (p.2 i g)) ≤ 1
  mass : ∀ μ : ℝ, 0 ≤ μ →
    μ * (n - 1 : ℕ) ≤ J (fun p => sumGaps (wearLoad x μ) D p.2) + G + μ * C

variable {J : ((ι → List ℕ) × Marks ι → ℝ) → ℝ} {G C : ℕ} {x : ℝ}

lemma Worn.stack (h : Worn n x J D G C) {i j : ι} (ha : (Action.stack i j).Legal cap D) :
    Worn n x (fun f => J (act D (.stack i j) f)) (doStack i j D) G C := by
  have last : ∀ p, Truthful n D p → p.2 i ((D i).length - 1) = none := fun p hp => by
    by_contra e
    have := hp.lt e
    have := List.length_pos_of_ne_nil ha.2.1
    omega
  refine ⟨h.mean.act ha, fun y g => ?_, fun μ hμ => ?_⟩
  · simp only [act, markStack]
    by_cases hy : y = j
    · subst hy; simp [wear, h.mean.const]
    by_cases hx : y = i
    · subst hx
      simp only [update_of_ne hy, update_self]
      split <;> exact h.place _ _
    · simp only [update_of_ne hx, update_of_ne hy]; exact h.place y g
  · refine (h.mass μ hμ).trans_eq ?_
    congr 2
    exact h.mean.congr fun p hp => (sumGaps_stack _ _ ha.1 ha.2.1 ha.2.2 (by rw [last p hp]; rfl)).symm

lemma Worn.cut (h : Worn n x J D G C) (hx0 : 0 ≤ x) {i j : ι} {k : ℕ} (ha : (Action.cut i j k).Legal cap D) :
    Worn n x (fun f => J (act D (.cut i j k) f)) (doCut i j k D) G (C + 1) := by
  obtain ⟨hij, hj, hk, hk'⟩ := ha
  refine ⟨h.mean.act (cap := cap) (a := .cut i j k) ⟨hij, hj, hk, hk'⟩, fun y g => ?_, fun μ hμ => ?_⟩
  · simp only [act, markCut]
    by_cases hx : y = i
    · subst hx
      simp only [update_self]
      split
      · exact h.place _ _
      · simp [wear, h.mean.const]
    by_cases hy : y = j
    · subst hy; simp only [update_of_ne hx, update_self]; exact h.place i _
    · simp only [update_of_ne hx, update_of_ne hy]; exact h.place y g
  · have e := h.mean.congr fun p _ => sumGaps_cut (wearLoad x μ) p.2 hij hj hk hk'
    rw [h.mean.add] at e
    have lost : J (fun p => wearLoad x μ (p.2 i (k - 1))) ≤ μ := by
      refine (h.mean.mono _ _ fun p _ => wearLoad_le hx0 μ _).trans ?_
      rw [h.mean.mul]
      exact mul_le_of_le_one_right hμ (h.place _ _)
    have := h.mass μ hμ
    simp only [act]
    push_cast
    linarith

/-- Cards and marks after the pass `w` over pile `i`; if not `b`, its marks are dropped. -/
def pass (D : ι → List (Option ℕ)) (i : ι) (b : Bool) (p : (ι → List ℕ) × Marks ι) (w : List Bool) : (ι → List ℕ) × Marks ι :=
  (update p.1 i (riffle w (p.1 i)), update p.2 i (if b then markRiffle (D i).length w (p.2 i) else fun _ => none))

lemma Truthful.pass {p : (ι → List ℕ) × Marks ι} (h : Truthful n D p) {i : ι} (b : Bool) {w : List Bool}
    (hw : w.length = (D i).length) : Truthful n ((Action.riffle i).view D) (pass D i b p w) := by
  cases b with
  | true => simpa [HumanTime.pass] using h.riffle hw
  | false =>
    refine ⟨(h.riffle hw).1, fun x g hg => ?_⟩
    by_cases hx : x = i
    · subst hx; simp [HumanTime.pass] at hg
    · exact (h.riffle hw).2 x g (by simpa [HumanTime.pass, hx] using hg)

section word
variable {Q : WordLaw} {κ : ℝ} {m : ℕ} {U : (List Bool → ℝ) → ℝ}

lemma keeps_mark (u : ∀ g < m, ∀ F : List Bool → ℝ, Q.mean (m + 1) (fun w => if Same w g then F w else 0) = κ * U fun w => F (dup g w))
    (hU : Mean (fun w => w.length = m) U) {g : ℕ} (hg : g < m) (H : Option ℕ → ℝ) (h0 : H none = 0) (M : ℕ → Option ℕ) :
    Q.mean (m + 1) (fun w => H (markRiffle (m + 1) w M g)) = κ * U fun w => H ((M (src w g)).map (· + 1)) := by
  rw [← hU.congr (f := fun w => H ((M (src (dup g w) g)).map (· + 1))) fun w hw => by rw [src_dup_self (by omega)],
    ← u g hg fun w => H ((M (src w g)).map (· + 1))]
  congr 1; funext w
  simp only [markRiffle, Nat.add_lt_add_iff_right, hg, true_and]
  split <;> simp [h0]

lemma keeps_mark_sum (u : ∀ g < m, ∀ F : List Bool → ℝ, Q.mean (m + 1) (fun w => if Same w g then F w else 0) = κ * U fun w => F (dup g w))
    (hU : Mean (fun w => w.length = m) U) (H : Option ℕ → ℝ) (h0 : H none = 0) (M : ℕ → Option ℕ) :
    Q.mean (m + 1) (fun w => ∑ g ∈ range m, H (markRiffle (m + 1) w M g)) = κ * ∑ g ∈ range m, H ((M g).map (· + 1)) := by
  rw [(Q.is _).sum, sum_congr rfl fun g hg => keeps_mark u hU (mem_range.mp hg) H h0 M, ← Finset.mul_sum, ← hU.sum,
    hU.congr fun w hw => sum_src hw fun g => H ((M g).map (· + 1)), hU.const]

end word

/-- One pass that keeps `κ ≥ ρ`.  The surplus is dropped at random, all marks of the pile at once. -/
lemma Worn.riffle (h : Worn n x J D G C) {Q : WordLaw} {κ : ℝ} (hQ : Q.Keeps κ) (h0 : 0 < ρ) (hκ : ρ ≤ κ) (hx : ρ * x = 1) {i : ι}
    (ha : (Action.riffle i).Legal cap D) :
    Worn n x (fun f => ρ / κ * J (fun p => Q.mean (D i).length fun w => f (pass D i true p w)) +
        (1 - ρ / κ) * J (fun p => Q.mean (D i).length fun w => f (pass D i false p w)))
      ((Action.riffle i).view D) (G + ((D i).length - 1)) C := by
  obtain ⟨m, hm⟩ : ∃ m, (D i).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by have := ha.1; omega)).symm⟩
  obtain ⟨U, hU, u⟩ := hQ m
  have k0 : 0 < κ := h0.trans_le hκ
  have q0 : 0 ≤ ρ / κ := by positivity
  have q1 : ρ / κ ≤ 1 := (div_le_one k0).mpr hκ
  have len : ∀ y, ((Action.riffle i).view D y).length = (D y).length := by
    intro y; by_cases hy : y = i <;> simp [Action.view, hy]
  have hx0 : 0 ≤ x := by nlinarith
  have M := fun b => (⟨fun f g => by simp only [(Q.is _).add, h.mean.add], fun c f => by simp only [(Q.is _).mul, h.mean.mul],
    by simp only [(Q.is _).one, h.mean.one], fun f g hfg => h.mean.mono _ _ fun p hp => (Q.is _).mono _ _ fun w hw =>
      hfg _ (hp.pass b hw)⟩ : Mean (Truthful n ((Action.riffle i).view D)) fun f =>
        J (fun p => Q.mean (D i).length fun w => f (pass D i b p w)))
  refine ⟨(M true).mix (M false) q0 q1, fun y g => ?_, fun μ hμ => ?_⟩
  · by_cases hy : y = i
    · subst hy
      have b : J (fun p => Q.mean (D y).length fun w => wear x ((pass D y true p w).2 y g)) ≤ κ * x := by
        simp only [pass, update_self, ite_true, hm]
        by_cases hg : g < m
        · simp only [keeps_mark u hU hg (wear x) rfl, wear_map, hU.mul, h.mean.mul]
          rw [← mul_assoc]
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [h.mean.swap hU ((univ : Finset (List.Vector Bool m)).image List.Vector.toList)
            fun w hw => mem_image.mpr ⟨⟨w, hw⟩, mem_univ _, rfl⟩]
          exact (hU.mono _ _ fun w _ => h.place y _).trans_eq hU.one
        · simp only [markRiffle, Nat.add_lt_add_iff_right, hg, false_and, ite_false, wear, (Q.is _).const, h.mean.const]
          positivity
      have c : J (fun p => Q.mean (D y).length fun w => wear x ((pass D y false p w).2 y g)) = 0 := by
        simp [pass, wear, (Q.is _).const, h.mean.const]
      rw [c, mul_zero, add_zero]
      refine (mul_le_mul_of_nonneg_left b q0).trans_eq ?_
      rw [← mul_assoc, div_mul_cancel₀ _ k0.ne', hx]
    · simp only [pass, update_of_ne hy, (Q.is _).const]
      linarith [h.place y g]
  · set R : (ι → List ℕ) × Marks ι → ℝ := fun p =>
      ∑ y ∈ univ.erase i, ∑ g ∈ range ((D y).length - 1), wearLoad x μ (p.2 y g)
    set A : (ι → List ℕ) × Marks ι → ℝ := fun p => ∑ g ∈ range m, wearLoad x μ ((p.2 i g).map (· + 1))
    have here : ∀ p, sumGaps (wearLoad x μ) D p.2 =
        R p + (ρ * A p + ∑ g ∈ range m, wear x (p.2 i g)) := fun p => by
      have e : ∀ o, wearLoad x μ o = ρ * wearLoad x μ (o.map (· + 1)) + wear x o := fun o => by
        rw [wearLoad_map hx, sub_add_cancel]
      rw [sumGaps, ← add_sum_erase _ _ (mem_univ i), hm, mul_sum, ← sum_add_distrib, add_comm]
      exact congrArg _ (sum_congr rfl fun g _ => e _)
    have each : ∀ b p w, sumGaps (wearLoad x μ) ((Action.riffle i).view D) (pass D i b p w).2 =
        R p + ∑ g ∈ range m, wearLoad x μ ((if b then markRiffle (m + 1) w (p.2 i) else fun _ => none) g) := fun b p w => by
      simp only [sumGaps, len]
      rw [← add_sum_erase _ _ (mem_univ i), hm, add_comm]
      refine congrArg₂ _ (sum_congr rfl fun y hy => ?_) ?_
      · simp only [pass, update_of_ne (ne_of_mem_erase hy)]
      · simp only [pass, update_self, Nat.add_sub_cancel, hm]
    have good : ∀ p, Q.mean (m + 1) (fun w => sumGaps (wearLoad x μ) ((Action.riffle i).view D) (pass D i true p w).2) =
        R p + κ * A p := fun p => by
      simp only [each, ite_true]
      rw [(Q.is _).add, (Q.is _).const, keeps_mark_sum u hU _ rfl]
    have bad : ∀ p, Q.mean (m + 1) (fun w => sumGaps (wearLoad x μ) ((Action.riffle i).view D) (pass D i false p w).2) = R p := fun p => by
      simp only [each, Bool.false_eq_true, ite_false, wearLoad, sum_const_zero, add_zero, (Q.is _).const]
    have used : J (fun p => ∑ g ∈ range m, wear x (p.2 i g)) ≤ m := by
      rw [h.mean.sum]
      exact (sum_le_sum fun g _ => h.place i g).trans_eq (by simp)
    have := h.mass μ hμ
    simp only [here, h.mean.add, h.mean.mul] at this
    simp only [hm, good, bad, h.mean.add, h.mean.mul]
    have e : ρ / κ * (J R + κ * J A) + (1 - ρ / κ) * J R = J R + ρ * J A := by field_simp; ring
    rw [e]
    push_cast [Nat.add_sub_cancel]
    linarith

/-- Every such script has marks, and they do not disturb the cards. -/
theorem Kept.exists_worn (h0 : 0 < ρ) (hx : ρ * x = 1) {as : Script ι} {r : ι} {T : ((ι → List ℕ) → ℝ) → ℝ} (H : Kept ρ n r as T)
    (h : as.Legal cap (newView n r)) : ∃ J : ((ι → List ℕ) × Marks ι → ℝ) → ℝ,
      Worn n x J (as.view (newView n r)) (as.total Action.gapCount (newView n r))
        (as.total Action.cutCount (newView n r)) ∧ ∀ f : (ι → List ℕ) → ℝ, J (fun p => f p.1) = T f := by
  have hx0 : 0 ≤ x := by nlinarith
  induction H with
  | new =>
    set M : Marks ι := fun i g => if i = r ∧ g + 1 < n then some 0 else none
    have only : ∀ i ≠ r, ((newView n r i).length - 1) = 0 := fun i hi => by simp [onePile_other hi]
    have size : (newView n r r).length = n := by simp [onePile_same]
    have here : ∀ g ∈ range (n - 1), M r g = some 0 := fun g hg => by
      have := mem_range.mp hg
      simp [M, show g + 1 < n by omega]
    refine ⟨fun f => f (newDeck n r, M), ⟨⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun f g h =>
      h _ ⟨fits_start n r, fun i g hg => ?_⟩⟩, fun i g => ?_, fun μ _ => ?_⟩, fun f => rfl⟩
    · simp only [M] at hg
      split at hg
      · rename_i c
        rw [c.1]
        change Adj (onePile r (List.range n) r) g
        rw [onePile_same]
        exact ⟨g, List.getElem?_range (by omega), List.getElem?_range (by omega)⟩
      · exact absurd rfl hg
    · simp only [M]; split <;> simp [wear]
    · simp only [Script.view, sumGaps, Script.total]
      rw [sum_eq_single r (fun i _ hi => by rw [only i hi]; simp) (by simp), size,
        sum_congr rfl fun g hg => by rw [here g hg]]
      simp [wearLoad, mul_comm]
  | @step as T _ a Q κ hQ hκ ih =>
    rw [Script.legal_snoc] at h
    obtain ⟨J, hJ, e⟩ := ih h.1
    rw [Script.view_snoc, Script.total_snoc, Script.total_snoc]
    cases a with
    | riffle i =>
      refine ⟨_, hJ.riffle hQ h0 hκ hx h.2, fun f => ?_⟩
      have : ∀ b, J (fun p => Q.mean (as.view (newView n r) i).length fun w => f (pass (as.view (newView n r)) i b p w).1) =
          T ((Action.riffle i).by Q.mixer f) := fun b => by
        rw [← e]
        exact hJ.mean.congr fun p hp => by simp only [Action.by, WordLaw.mixer, pass, hp.1.length i]
      simp only [this]; ring
    | cut i j k => exact ⟨_, hJ.cut hx0 h.2, fun f => e fun S => f (doCut i j k S)⟩
    | stack i j => exact ⟨_, hJ.stack h.2, fun f => e fun S => f (doStack i j S)⟩

/-! ### Every script, from below -/

/-- The heaviest that a pair can be. -/
lemma wearLoad_top (hx : 1 < x) (L k : ℕ) : x ^ k * (L - k) ≤ x ^ L / (x - 1) := by
  have h : 0 < x - 1 := by linarith
  rcases Nat.lt_or_ge L k with c | c
  · have : (L : ℝ) ≤ k := by exact_mod_cast c.le
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (by positivity)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le c
    have b := one_add_mul_le_pow (a := x - 1) (by linarith) t
    rw [le_div_iff₀ h, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast
    rw [show 1 + (x - 1) = x by ring] at b
    linarith

variable {T : ((ι → List ℕ) → ℝ) → ℝ}

/-- **Every deck, hand and threshold, and every riffle that keeps pairs together with probability at least `ρ`.**  With
`ρ ^ -L ≤ n - 1`, a card sits through about `L` passes, and a cut saves at most `L` gaps. -/
theorem Script.Plays.gaps_ge_of_keeps {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (H : Kept ρ n r as T) (hn : 2 ≤ n)
    (h0 : 0 < ρ) (h1 : ρ < 1) {ε : ℝ} (hε : lawTV n T r' ≤ ε) {L : ℕ} (hL : 1 ≤ ρ ^ L * (n - 1)) :
    (n - 1) * (L - ρ / (1 - ρ) * (1 + (n - 1) * ε)) ≤
      as.total Action.gapCount (newView n r) + L * as.total Action.cutCount (newView n r) := by
  classical
  have hx : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have x1 : 1 < ρ⁻¹ := (one_lt_inv₀ h0).mpr h1
  obtain ⟨J, hJ, e⟩ := H.exists_worn h0 hx h.legal
  have n1 : (1 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set B := ρ⁻¹ ^ L / (ρ⁻¹ - 1)
  have B0 : 0 ≤ B := div_nonneg (by positivity) (by linarith)
  let W : List ℕ → ℝ := fun l => (#{g ∈ range (n - 1) | Adj l g} : ℕ)
  have Wm : ∀ l, W l ≤ (n - 1 : ℕ) := fun l => by
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _))
  have pairs : J (fun p => W (p.1 r')) ≤ 1 + (n - 1) * ε := by
    rw [e fun S => W (S r')]
    refine ((H.handled.isLaw h.legal).le_avg h.ends (fun l => Nat.cast_nonneg _) Wm).trans ?_
    rw [avg_adj (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have : (0 : ℝ) ≤ 1 / n := by positivity
    have := mul_le_mul_of_nonneg_left hε (by linarith : (0 : ℝ) ≤ n - 1)
    change 1 - 1 / (n : ℝ) + (n - 1) * lawTV n T r' ≤ _
    linarith
  have point : ∀ p, Truthful n (as.view (newView n r)) p →
      sumGaps (wearLoad ρ⁻¹ L) (as.view (newView n r)) p.2 ≤ B * W (p.1 r') := by
    intro p hp
    rw [sumGaps, sum_eq_single r' (fun i _ hi => by rw [h.ends i hi]; simp) (by simp), h.length]
    simp only [W, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
    refine sum_le_sum fun g _ => ?_
    cases hg : p.2 r' g with
    | none => simp only [wearLoad]; split <;> simp [B0]
    | some k =>
      rw [ite_eq_left (hp.2 r' g (by simp [hg])), mul_one]
      exact wearLoad_top x1 L k
  have mass := hJ.mass L (by positivity)
  have top := (hJ.mean.mono _ _ point).trans_eq (hJ.mean.mul _ _)
  have top := top.trans (mul_le_mul_of_nonneg_left pairs B0)
  have B1 : B ≤ (n - 1) * (ρ / (1 - ρ)) := by
    have e1 : ρ⁻¹ - 1 = (1 - ρ) / ρ := by field_simp
    have e2 : ρ⁻¹ ^ L ≤ n - 1 := by
      rw [inv_pow, inv_le_iff_one_le_mul₀' (by positivity)]; exact hL
    calc B ≤ (n - 1) / (ρ⁻¹ - 1) := div_le_div_of_nonneg_right e2 (by linarith)
      _ = _ := by rw [e1]; field_simp
  have ε0 : 0 ≤ ε := le_trans (by unfold lawTV; positivity) hε
  have := mul_le_mul_of_nonneg_right B1 (show 0 ≤ 1 + (n - 1) * ε by positivity)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at mass
  linarith

/-- **Passes alone**, priced: each costs the same, however little it does. -/
theorem Script.Plays.time_ge_of_keeps [LT ι] [DecidableLT ι] {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (H : Kept ρ n r as T) (hn : 2 ≤ n) (hM : 1 ≤ cap) (h0 : 0 < ρ) (h1 : ρ < 1) {ε : ℝ} (hε : lawTV n T r' ≤ ε) {q x y c : ℚ}
    (hq : 0 ≤ q) (hc : 0 ≤ c) {L : ℕ} (hL : 1 ≤ ρ ^ L * (n - 1)) (dear : q * L ≤ (x + y) * (cap - 1)) :
    q * ((n - 1) * (L - ρ / (1 - ρ) * (1 + (n - 1) * ε))) ≤ (cap - 1) * (as.time (constant q x y c) n r : ℝ) := by
  have gaps := h.gaps_ge_of_keeps H hn h0 h1 hε hL
  have pass : ((as.total Action.gapCount (newView n r) : ℕ) : ℝ) ≤
      (cap - 1) * (as.total Action.passCount (newView n r) : ℕ) := by
    have : ((as.total Action.gapCount (newView n r) : ℕ) : ℝ) ≤
      ((cap - 1) * as.total Action.passCount (newView n r) : ℕ) := by exact_mod_cast gaps_le as _ h.legal
    rwa [Nat.cast_mul, Nat.cast_sub hM, Nat.cast_one] at this
  have price := (Rat.cast_le (K := ℝ)).mpr
    (h.time_constant_ge (ρ := q) (x := x) (y := y) (by omega) hc le_rfl)
  push_cast at price
  have hM' : (0 : ℝ) ≤ cap - 1 := by
    have : (1 : ℝ) ≤ cap := by exact_mod_cast hM
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left price hM')
  have dear := (Rat.cast_le (K := ℝ)).mpr dear
  push_cast at dear
  have one := mul_le_mul_of_nonneg_left (gaps.trans (add_le_add_left pass _)) (Rat.cast_nonneg (K := ℝ).mpr hq)
  have two := mul_le_mul_of_nonneg_right dear (Nat.cast_nonneg (α := ℝ) (as.total Action.cutCount (newView n r)))
  linarith

/-! ### One riffle law throughout -/

omit [Fintype ι] in
/-- Mean of `f` after the script, when every pile is riffled by the words of `Q`. -/
noncomputable def Script.run (Q : WordLaw) : Script ι → ((ι → List ℕ) → ℝ) → (ι → List ℕ) → ℝ
  | [], f => f
  | a :: as, f => a.by Q.mixer (run Q as f)

/-- Distance from uniform then. -/
noncomputable def Script.tvBy (Q : WordLaw) (n : ℕ) (as : Script ι) (r r' : ι) : ℝ :=
  lawTV n (fun f => as.run Q f (newDeck n r)) r'

omit [Fintype ι] in
lemma Script.run_snoc (Q : WordLaw) (as : Script ι) (a : Action ι) (f : (ι → List ℕ) → ℝ) :
    (as ++ [a]).run Q f = as.run Q (a.by Q.mixer f) := by
  induction as with
  | nil => rfl
  | cons b as ih => simp only [List.cons_append, run, ih]

omit [Fintype ι] in
/-- **No defect**: fair coins give the ideal model back. -/
theorem Script.tvBy_coin (as : Script ι) (r r' : ι) : as.tvBy WordLaw.coin n r r' = as.tv n r r' := by
  have e : ∀ f, as.run WordLaw.coin f = as.expect f := fun f => by
    induction as with
    | nil => rfl
    | cons a as ih => rw [run, ih, show WordLaw.coin.mixer = Mixer.riffle from rfl, Action.by_riffle]; rfl
  simp only [tvBy, e]; rfl

omit [Fintype ι] in
lemma kept_run {Q : WordLaw} (hQ : Q.Keeps ρ) (r : ι) (as : Script ι) : Kept ρ n r as fun f => as.run Q f (newDeck n r) := by
  induction as using List.reverseRecOn with
  | nil => exact .new
  | append_singleton as a ih => simpa only [Script.run_snoc] using ih.step a Q hQ le_rfl

/-- **Clumpy riffles**: with clumps of mean length `1 / (1 - ρ)`, the passes that any legal script needs. -/
theorem Script.Plays.clumpy_time_ge [LT ι] [DecidableLT ι] {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (hn : 2 ≤ n)
    (hM : 1 ≤ cap) (h0 : 0 < ρ) (h1 : ρ < 1) {ε : ℝ} (hε : as.tvBy (.clumpy h0.le h1.le) n r r' ≤ ε) {q x y c : ℚ} (hq : 0 ≤ q)
    (hc : 0 ≤ c) {L : ℕ} (hL : 1 ≤ ρ ^ L * (n - 1)) (dear : q * L ≤ (x + y) * (cap - 1)) :
    q * ((n - 1) * (L - ρ / (1 - ρ) * (1 + (n - 1) * ε))) ≤ (cap - 1) * (as.time (constant q x y c) n r : ℝ) :=
  h.time_ge_of_keeps (kept_run (keeps_clumpy h0.le h1.le) r as) hn hM h0 h1 hε hq hc hL dear

end Shufflemath.HumanTime
