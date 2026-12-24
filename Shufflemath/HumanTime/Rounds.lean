module

public import Shufflemath.HumanTime.Colours
public import Shufflemath.HumanTime.Layout

@[expose] public section

/-!
# The ideal chain as powers of a symmetric operator

An ideal phase averages over the permutations of places that keep every pile (`ideal_eq`).
So if the route undoes itself, a phase, the route and a phase make a `Fair` operator
(`round_fair`), and its powers bound the ideal chain (`mixes_of_round`).
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

variable {N : ℕ} {C : Type*} [DecidableEq C] (u : Fin N → C)

/-- Permutations of places that keep all colours. -/
def keeps : Finset (Perm (Fin N)) := univ.filter fun π => ∀ x, u (π x) = u x

variable {u}

lemma mem_keeps {π : Perm (Fin N)} : π ∈ keeps u ↔ ∀ x, u (π x) = u x := by simp [keeps]

lemma keeps_mul {π ρ : Perm (Fin N)} (hπ : π ∈ keeps u) (hρ : ρ ∈ keeps u) : π * ρ ∈ keeps u :=
  mem_keeps.mpr fun x => by rw [Perm.mul_apply, mem_keeps.mp hπ, mem_keeps.mp hρ]

lemma keeps_inv {π : Perm (Fin N)} (hπ : π ∈ keeps u) : π⁻¹ ∈ keeps u :=
  mem_keeps.mpr fun x => by
    rw [← mem_keeps.mp hπ, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]

lemma keeps_pos : (0 : ℝ) < #(keeps u) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨1, mem_keeps.mpr fun _ => rfl⟩)

lemma sum_keeps_mul {ρ : Perm (Fin N)} (hρ : ρ ∈ keeps u) (F : Perm (Fin N) → ℝ) :
    ∑ π ∈ keeps u, F (π * ρ) = ∑ π ∈ keeps u, F π :=
  sum_equiv (Equiv.mulRight ρ) (fun π => ⟨fun h => keeps_mul h hρ, fun h => by
    simpa using keeps_mul h (keeps_inv hρ)⟩) fun _ _ => rfl

lemma sum_keeps_inv (F : Perm (Fin N) → ℝ) : ∑ π ∈ keeps u, F π⁻¹ = ∑ π ∈ keeps u, F π :=
  sum_equiv (Equiv.inv _) (fun π => ⟨keeps_inv, fun h => by simpa using keeps_inv h⟩) fun _ _ => rfl

variable (u)

/-- Average over all orders of every pile. -/
noncomputable def mean : Module.End ℝ (Perm (Fin N) → ℝ) where
  toFun f σ := (∑ π ∈ keeps u, f (π * σ)) / #(keeps u)
  map_add' f g := by funext σ; simp [sum_add_distrib, add_div]
  map_smul' c f := by funext σ; simp [← mul_sum, mul_div_assoc]

lemma mean_apply (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) :
    mean u f σ = (∑ π ∈ keeps u, f (π * σ)) / #(keeps u) := rfl

/-- The route. -/
def carry (κ : Perm (Fin N)) : Module.End ℝ (Perm (Fin N) → ℝ) where
  toFun f σ := f (κ * σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The average, as an operator. -/
noncomputable def flat : Module.End ℝ (Perm (Fin N) → ℝ) where
  toFun f _ := avg f
  map_add' f g := by funext σ; simp [avg, sum_add_distrib, add_div]
  map_smul' c f := by funext σ; simp [avg, ← mul_sum, mul_div_assoc]

/-- Phase, route, phase. -/
noncomputable def twoPhases (κ : Perm (Fin N)) : Module.End ℝ (Perm (Fin N) → ℝ) :=
  mean u * carry κ * mean u

/-- The same minus the average. -/
noncomputable def round (κ : Perm (Fin N)) : Module.End ℝ (Perm (Fin N) → ℝ) := twoPhases u κ - flat

variable {u}

lemma mean_coloured (f : Perm (Fin N) → ℝ) : Coloured u (mean u f) := fun ρ hρ σ => by
  rw [mean_apply, mean_apply]
  simp only [← mul_assoc]
  rw [sum_keeps_mul (mem_keeps.mpr hρ) fun π => f (π * σ)]

lemma mean_of_coloured {f : Perm (Fin N) → ℝ} (hf : Coloured u f) : mean u f = f := by
  funext σ
  rw [mean_apply, sum_congr rfl fun π hπ => hf π (mem_keeps.mp hπ) σ, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ keeps_pos.ne']

lemma mean_symm (f g : Perm (Fin N) → ℝ) : ∑ σ, mean u f σ * g σ = ∑ σ, f σ * mean u g σ := by
  simp only [mean_apply, div_mul_eq_mul_div, mul_div_assoc', ← sum_div, sum_mul, mul_sum]
  congr 1
  rw [sum_comm, sum_comm (s := univ), ← sum_keeps_inv]
  refine sum_congr rfl fun π _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft π)]
  exact sum_congr rfl fun σ _ => by simp

lemma carry_symm {κ : Perm (Fin N)} (hκ : κ * κ = 1) (f g : Perm (Fin N) → ℝ) :
    ∑ σ, carry κ f σ * g σ = ∑ σ, f σ * carry κ g σ := by
  rw [← Equiv.sum_comp (Equiv.mulLeft κ)]
  refine sum_congr rfl fun σ _ => ?_
  change f (κ * (κ * σ)) * g (κ * σ) = _
  rw [← mul_assoc, hκ, one_mul]; rfl

lemma mean_const (c : ℝ) : mean u (fun _ => c) = fun _ => c := mean_of_coloured fun _ _ _ => rfl

lemma avg_carry (κ : Perm (Fin N)) (f : Perm (Fin N) → ℝ) : avg (carry κ f) = avg f :=
  congrArg (· / _) (Equiv.sum_comp (Equiv.mulLeft κ) f)

lemma avg_mean (f : Perm (Fin N) → ℝ) : avg (mean u f) = avg f := by
  have := mean_symm (u := u) f fun _ => 1
  rw [mean_const] at this
  simpa [avg] using congrArg (· / (Fintype.card (Perm (Fin N)) : ℝ)) this

lemma avg_const (c : ℝ) : avg (fun _ : Perm (Fin N) => c) = c := by
  simp [avg, Fintype.card_ne_zero]

lemma twoPhases_apply (κ : Perm (Fin N)) (f : Perm (Fin N) → ℝ) :
    twoPhases u κ f = mean u (carry κ (mean u f)) := rfl

lemma round_apply (κ : Perm (Fin N)) (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) :
    round u κ f σ = twoPhases u κ f σ - avg f := rfl

theorem round_fair {κ : Perm (Fin N)} (hκ : κ * κ = 1) : Fair (round u κ) where
  symm f g := by
    simp only [round_apply, sub_mul, mul_sub, sum_sub_distrib, twoPhases_apply]
    rw [mean_symm, carry_symm hκ, mean_symm]
    simp only [avg, ← sum_mul, ← mul_sum]
    ring
  rename f π := by
    funext σ
    have r : ∀ f : Perm (Fin N) → ℝ, mean u (fun σ => f (σ * π)) = fun σ => mean u f (σ * π) :=
      fun f => by funext σ; simp only [mean_apply, mul_assoc]
    have a : avg (fun σ => f (σ * π)) = avg f :=
      congrArg (· / _) (Equiv.sum_comp (Equiv.mulRight π) f)
    have c : carry κ (fun σ => mean u f (σ * π)) = fun σ => carry κ (mean u f) (σ * π) := by
      funext σ; exact congrArg (mean u f) (mul_assoc _ _ _)
    rw [round_apply, round_apply, a, twoPhases_apply, twoPhases_apply, r, c, r]
  const := by
    funext σ
    rw [round_apply, twoPhases_apply, mean_const, avg_const]
    change mean u (fun _ => 1) σ - 1 = 0
    rw [mean_const, sub_self]

lemma round_coloured (κ : Perm (Fin N)) (f : Perm (Fin N) → ℝ) : Coloured u (round u κ f) :=
  fun π hπ σ => by
    rw [round_apply, round_apply, twoPhases_apply]
    rw [mean_coloured _ π hπ σ]

lemma round_form (κ : Perm (Fin N)) (f g : Perm (Fin N) → ℝ) (hf : Coloured u f)
    (hg : Coloured u g) : ∑ σ, g σ * round u κ f σ =
      ∑ σ, g σ * f (κ * σ) - (∑ σ, g σ) * (∑ σ, f σ) / N.factorial := by
  simp only [round_apply, mul_sub, sum_sub_distrib, twoPhases_apply]
  rw [← mean_symm, mean_of_coloured hg, mean_of_coloured hf, ← sum_mul]
  simp only [avg, Fintype.card_perm, Fintype.card_fin, mul_div_assoc]
  rfl

lemma round_pow (κ : Perm (Fin N)) (k : ℕ) (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) :
    (round u κ ^ (k + 1)) f σ = (twoPhases u κ ^ (k + 1)) f σ - avg f := by
  have c : ∀ c : ℝ, twoPhases u κ (fun _ => c) = fun _ => c := fun c => by
    rw [twoPhases_apply, mean_const]; exact mean_const c
  have a : ∀ f, avg (twoPhases u κ f) = avg f := fun f => by
    rw [twoPhases_apply, avg_mean, avg_carry, avg_mean]
  have ak : ∀ k f, avg ((twoPhases u κ ^ k) f) = avg f := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => intro f; rw [pow_succ, mul_apply_eq_comp, ih, a]
  induction k generalizing σ with
  | zero => rw [zero_add, pow_one, pow_one]; rfl
  | succ k ih =>
    have e : (round u κ ^ (k + 1)) f = (twoPhases u κ ^ (k + 1)) f - fun _ => avg f := funext ih
    rw [pow_succ', mul_apply_eq_comp, e, map_sub, Pi.sub_apply, round_apply, round_apply, ak, c,
      avg_const, sub_self, sub_zero, pow_succ' (twoPhases u κ) (k + 1), mul_apply_eq_comp]

/-! ### The ideal phase -/

variable {p : ℕ} {n : Fin p → ℕ} (hs : ∑ i, n i = N) {u : Fin N → Fin p}
  (hu : ∀ v j, u (posn hs v j) = v)

lemma even_mem (us : List (Fin p)) (G : Deck N → ℝ) {v : Fin p} (hv : v ∈ us) :
    even hs v (us.foldr (fun u F => even hs u F) G) = us.foldr (fun u F => even hs u F) G := by
  induction us with
  | nil => simp at hv
  | cons w us ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact even_idem hs _ _
    · rw [even_commute, ih hv]

include hu in
lemma embed_keeps (v : Fin p) (q : Perm (Fin (n v))) : embedOneDeck N p n hs v q ∈ keeps u := by
  refine mem_keeps.mpr fun x => ?_
  obtain ⟨w, j, rfl⟩ := exists_posn hs x
  by_cases h : w = v
  · subst h; rw [embed_same, hu, hu]
  · rw [embed_other hs h]

include hu in
lemma swap_embed {x y : Fin N} (h : u x = u y) :
    ∃ v q, swap x y = embedOneDeck N p n hs v q := by
  obtain ⟨v, i, rfl⟩ := exists_posn hs x
  obtain ⟨w, j, rfl⟩ := exists_posn hs y
  rw [hu, hu] at h
  subst h
  refine ⟨v, swap i j, ?_⟩
  ext z
  obtain ⟨w, l, rfl⟩ := exists_posn hs z
  have inj : ∀ a b, posn hs v a = posn hs v b ↔ a = b := fun a b => by
    simp [posn, Fin.ext_iff]
  by_cases h : w = v
  · subst h
    rw [embed_same, swap_apply_def, swap_apply_def]
    simp only [inj]
    split_ifs <;> rfl
  · rw [embed_other hs h, swap_apply_of_ne_of_ne] <;>
      exact fun e => h (by rw [← hu w l, e, hu])

include hu in
/-- An ideal phase averages over the permutations that keep every pile. -/
theorem ideal_eq (F : Deck N → ℝ) (d : Deck N) :
    ex (ideal hs d) F = mean u (fun σ => F σ⁻¹) d⁻¹ := by
  let side : (Deck N → ℝ) → Deck N → ℝ := fun F d => (∑ π ∈ keeps u, F (d * π)) / #(keeps u)
  have s : ∀ F d, mean u (fun σ => F σ⁻¹) d⁻¹ = side F d := fun F d => by
    rw [mean_apply]
    simp only [side, mul_inv_rev, inv_inv]
    rw [sum_keeps_inv fun π => F (d * π)]
  have step : ∀ v F, side (even hs v F) = side F := fun v F => by
    funext d
    simp only [side, even, avg]
    rw [← sum_div, sum_comm]
    have : ∀ q, ∑ π ∈ keeps u, F (d * π * embedOneDeck N p n hs v q) =
        ∑ π ∈ keeps u, F (d * π) := fun q => by
      simp only [mul_assoc]
      exact sum_keeps_mul (embed_keeps hs hu v q) fun π => F (d * π)
    simp only [this, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  set T := fun d => ex (ideal hs d) F with hT
  have T_eq : T = (List.finRange p).foldr (fun u F => even hs u F) F := ex_sweep_ideal hs _ F
  have sT : side T = side F := by
    rw [T_eq]
    generalize List.finRange p = us
    induction us with
    | nil => rfl
    | cons v us ih => rw [List.foldr_cons, step, ih]
  have inv_embed : ∀ v q d, T (d * embedOneDeck N p n hs v q) = T d := fun v q d => by
    have e : even hs v T = T := by rw [T_eq]; exact even_mem hs _ F (List.mem_finRange v)
    rw [← e]
    refine Eq.trans (congrArg avg (funext fun q' => ?_)) (avg_mul_left q _)
    rw [mul_assoc, ← embedOneDeck_mul]
  have inv_keeps : ∀ m, ∀ π ∈ keeps u, #π.support = m → ∀ d, T (d * π) = T d := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro π hπ hm d
    by_cases one : π = 1
    · rw [one, mul_one]
    obtain ⟨x, hx⟩ : ∃ x, π x ≠ x := by
      by_contra h; push Not at h; exact one (Equiv.ext h)
    obtain ⟨v, q, e⟩ := swap_embed hs hu (mem_keeps.mp hπ x).symm
    have k : swap x (π x) ∈ keeps u := e ▸ embed_keeps hs hu v q
    have : d * π = d * swap x (π x) * (swap x (π x) * π) := by
      rw [mul_assoc, ← mul_assoc (swap x (π x)), Equiv.swap_mul_self, one_mul]
    rw [this, ih _ (hm ▸ Perm.card_support_swap_mul hx) _ (keeps_mul k hπ) rfl, e, inv_embed]
  rw [s, ← sT]
  change T d = side T d
  simp only [side]
  rw [sum_congr rfl fun π hπ => inv_keeps _ π hπ rfl d, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ keeps_pos.ne']

include hu in
/-- Powers of one round bound the ideal chain. -/
theorem mixes_of_round {K : Deck N} (hK : K * K = 1) {q : ℕ → ℚ} 
    (h : ∀ k, 1 ≤ q k ∨
      0 < k ∧ Real.sqrt (powers (round_fair (u := u) hK).symmetric (2 * k)) / 2 ≤ q k) :
    Mixes hs K q := by
  have Ki : K⁻¹ = K := inv_eq_of_mul_eq_one_left hK
  intro k G w hG σ
  have w0 := hG.nonneg
  rcases h k with q1 | ⟨k0, h⟩
  · -- both numbers lie in the range of `G`
    obtain ⟨lo, hl⟩ := hG
    have m := avg_mem hl
    have v : ∀ k σ, lo ≤ (idealStep (ideal hs) (shift K))^[k] G σ ∧
        (idealStep (ideal hs) (shift K))^[k] G σ ≤ lo + w := by
      intro k
      induction k with
      | zero => exact hl
      | succ k ih =>
        intro σ
        rw [Function.iterate_succ_apply']
        exact ⟨(ex_const _ lo).ge.trans (ex_mono _ fun y => (ih _).1),
          (ex_mono _ fun y => (ih _).2).trans (ex_const _ _).le⟩
    refine (abs_le.mpr ⟨by linarith [v (k + 1) σ], by linarith [v (k + 1) σ]⟩ : _ ≤ w).trans ?_
    exact le_mul_of_one_le_right w0 (by exact_mod_cast q1)
  set g : Deck N → ℝ := fun d => ex (ideal hs d) fun y => G (shift K y)
  have gw : Within w g := (hG.comp (shift K)).ex (ideal hs)
  have gavg : avg g = avg G := by
    rw [avg_ideal_piles hs fun y => G (shift K y)]; exact avg_shift K G
  -- on inverses
  have inner : ∀ k, (fun σ => (idealStep (ideal hs) (shift K))^[k + 1] G σ⁻¹) =
      (twoPhases u K ^ k) fun σ => g σ⁻¹ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have col : Coloured u ((twoPhases u K ^ k) fun σ => g σ⁻¹) := by
        cases k with
        | zero =>
          have : (fun σ => g σ⁻¹) = mean u fun σ => G (shift K σ⁻¹) := by
            funext σ
            rw [show g σ⁻¹ = _ from ideal_eq hs hu _ σ⁻¹, inv_inv]
          rw [pow_zero]
          change Coloured u fun σ => g σ⁻¹
          rw [this]; exact mean_coloured _
        | succ k => rw [pow_succ', mul_apply_eq_comp]; exact mean_coloured _
      rw [pow_succ', mul_apply_eq_comp, twoPhases_apply, mean_of_coloured col, ← ih]
      funext σ
      rw [Function.iterate_succ_apply', idealStep, ideal_eq hs hu, inv_inv]
      refine congrFun (congrArg (mean u) (funext fun τ => ?_)) σ
      change _ = (idealStep (ideal hs) (shift K))^[k + 1] G (K * τ)⁻¹
      rw [mul_inv_rev, Ki]; rfl
  have at_σ := congrFun (inner k) σ⁻¹
  simp only [inv_inv] at at_σ
  rw [at_σ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0.ne'
  have a : avg (fun σ : Deck N => g σ⁻¹) = avg G := by
    rw [← gavg]; exact congrArg (· / _) (Equiv.sum_comp (Equiv.inv (Deck N)) g)
  have far := (round_fair (u := u) hK).far_le (k + 1) k0 (gw.comp (·⁻¹)) σ⁻¹
  rw [round_pow, a] at far
  exact far.trans (mul_le_mul_of_nonneg_left h w0)

end Shufflemath.HumanTime
