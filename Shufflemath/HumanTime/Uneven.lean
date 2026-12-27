module

public import Shufflemath.HumanTime.OneSwap
public import Shufflemath.HumanTime.ShuffleNorm

@[expose] public section

/-!
# An exchange between piles that change their sizes

`passOver u w κ` is: mix the piles `w`, exchange cards by `κ`, mix the piles `u`, less the mean.  Nothing asks the exchange to be even, or the piles to
be as large afterwards as before.

* `passOver_size`: what is left of a statistic, from the eigenvalues of "there and back" (`passOver w u κ⁻¹ * passOver u w κ`) on clean statistics.
* `passOver_few`: these eigenvalues for statistics of a few cards.
* `passOver_low`: and for more cards, which come in many copies.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ} {C : Type*} [DecidableEq C] {u w : Fin N → C} {κ : Perm (Fin N)}

variable (u w κ) in
/-- Mix, exchange, mix, less the mean. -/
noncomputable def passOver : Module.End ℝ (Perm (Fin N) → ℝ) := mean u * carry κ * mean w - flat

lemma passOver_apply (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : passOver u w κ f σ = mean u (carry κ (mean w f)) σ - avg f := rfl

lemma carry_adj (f g : Perm (Fin N) → ℝ) : ∑ σ, carry κ f σ * g σ = ∑ σ, f σ * carry κ⁻¹ g σ := by
  rw [← Equiv.sum_comp (Equiv.mulLeft κ⁻¹)]
  refine sum_congr rfl fun σ _ => ?_
  change f (κ * (κ⁻¹ * σ)) * g (κ⁻¹ * σ) = _
  rw [mul_inv_cancel_left]; rfl

lemma passOver_adj (f g : Perm (Fin N) → ℝ) : ∑ σ, passOver u w κ f σ * g σ = ∑ σ, f σ * passOver w u κ⁻¹ g σ := by
  simp only [passOver_apply, sub_mul, mul_sub, sum_sub_distrib]
  rw [mean_symm, carry_adj, mean_symm]
  simp only [avg, ← sum_mul, ← mul_sum]
  ring

lemma passOver_rename (f : Perm (Fin N) → ℝ) (π : Perm (Fin N)) : passOver u w κ (fun σ => f (σ * π)) = fun σ => passOver u w κ f (σ * π) := by
  funext σ
  have a : avg (fun σ => f (σ * π)) = avg f := avg_equiv (Equiv.mulRight π) f
  rw [passOver_apply, passOver_apply, a]
  simp only [mean_apply, carry, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]

lemma passOver_one : passOver u w κ (fun _ => 1) = 0 := by
  funext σ
  rw [passOver_apply, mean_const, avg_const]
  change mean u (fun _ => 1) σ - 1 = 0
  rw [mean_const, sub_self]

lemma passOver_coloured (f : Perm (Fin N) → ℝ) : Coloured u (passOver u w κ f) := fun π hπ σ => by
  rw [passOver_apply, passOver_apply, mean_coloured _ π hπ σ]

variable (u w κ) in
/-- There and back. -/
noncomputable def bothWays : Module.End ℝ (Perm (Fin N) → ℝ) := passOver w u κ⁻¹ * passOver u w κ

lemma bothWays_form (f g : Perm (Fin N) → ℝ) : ∑ σ, bothWays u w κ f σ * g σ = ∑ σ, passOver u w κ f σ * passOver u w κ g σ := by
  have := passOver_adj (u := w) (w := u) (κ := κ⁻¹) (passOver u w κ f) g
  rwa [inv_inv] at this

theorem bothWays_fair : Fair (bothWays u w κ) where
  symm f g := by
    rw [bothWays_form, sum_congr rfl fun σ _ => mul_comm (f σ) _, bothWays_form]
    exact sum_congr rfl fun σ _ => mul_comm _ _
  rename f π := by
    change passOver w u κ⁻¹ (passOver u w κ _) = _
    rw [passOver_rename, passOver_rename]; rfl
  const := by
    change passOver w u κ⁻¹ (passOver u w κ _) = 0
    rw [passOver_one, map_zero]

/-- What an eigenvalue says about sizes. -/
lemma bothWays_energy {b : ℝ} {f : Perm (Fin N) → ℝ} (hf : f ∈ Module.End.eigenspace (bothWays u w κ) b) :
    ∑ σ, passOver u w κ f σ ^ 2 = b * ∑ σ, f σ ^ 2 := by
  have := bothWays_form (u := u) (w := w) (κ := κ) f f
  rw [Module.End.mem_eigenspace_iff.mp hf] at this
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, ← sq] at this
  exact this.symm

lemma sum_sq_pos {f : Perm (Fin N) → ℝ} (f0 : f ≠ 0) : 0 < ∑ σ, f σ ^ 2 := by
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp f0
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨σ, mem_univ _, by have := sq_pos_of_ne_zero hσ; exact this⟩

lemma bothWays_nonneg {b : ℝ} (ne : Module.End.eigenspace (bothWays u w κ) b ≠ ⊥) : 0 ≤ b := by
  obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have := bothWays_energy hf
  by_contra c
  nlinarith [sum_sq_pos f0, sum_nonneg fun (σ : Perm (Fin N)) (_ : σ ∈ univ) => sq_nonneg (passOver u w κ f σ)]

/-- **What the exchange leaves of a statistic**, from the eigenvalues there and back. -/
theorem passOver_size {l : ℝ} (l0 : 0 ≤ l)
    (small : ∀ b, ∀ S : Finset (Fin N), 0 < #S → Module.End.eigenspace (bothWays u w κ) b ⊓ cleans S ≠ ⊥ → b ≤ l) (f : Perm (Fin N) → ℝ) :
    size (passOver u w κ f) ^ 2 ≤ l * size f ^ 2 := by
  have B := (bothWays_fair (u := u) (w := w) (κ := κ)).size_le (l := l ^ 2) (fun b S S0 ne =>
    pow_le_pow_left₀ (bothWays_nonneg fun z => ne (by rw [z, bot_inf_eq])) (small b S S0 ne) 2) (sq_nonneg l) f
  simp only [size_sq, avg, ← mul_div_assoc] at B ⊢
  have M0 : (0 : ℝ) < Fintype.card (Perm (Fin N)) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff_of_pos_right M0] at B ⊢
  have p0 : 0 ≤ ∑ σ, f σ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have cs := sum_mul_sq_le_sq_mul_sq univ (bothWays u w κ f) f
  rw [bothWays_form] at cs
  simp only [← sq] at cs
  refine le_of_sq_le_sq ?_ (mul_nonneg l0 p0)
  calc _ ≤ _ := cs
    _ ≤ l ^ 2 * (∑ σ, f σ ^ 2) * ∑ σ, f σ ^ 2 := mul_le_mul_of_nonneg_right B p0
    _ = _ := by ring

/-! ### Few cards -/

lemma passOver_clean {S : Finset (Fin N)} {f : Perm (Fin N) → ℝ} (cl : f ∈ cleans S) : passOver u w κ f ∈ cleans S := by
  have turn : ∀ (π σ : Perm (Fin N)), passOver u w κ f (σ * π) = passOver u w κ (fun σ => f (σ * π)) σ := fun π σ => (congrFun (passOver_rename f π) σ).symm
  refine ⟨fun a ha b hb σ => ?_, fun c hc σ => ?_⟩
  · rw [turn]
    exact congrFun (congrArg _ (funext fun σ => cl.other a ha b hb σ)) σ
  · have : (fun σ => ∑ d ∈ univ \ S, f (σ * swap c d)) = -f := funext fun σ => cl.mean c hc σ
    simp only [turn]
    rw [← Finset.sum_apply, ← map_sum]
    have e : ∑ d ∈ univ \ S, (fun σ => f (σ * swap c d)) = -f := by rw [← this]; funext σ; simp
    rw [e, map_neg]; rfl

/-- What `clean_through` asks of an exchange that sends `room (w ∘ κ, u) (i, j)` cards from pile `j` to pile `i`. -/
structure Spreads [Fintype C] (u w : Fin N → C) (κ : Perm (Fin N)) (K : ℕ) (β : ℕ → ℝ) (α g m : C → ℝ) : Prop where
  share0 : ∀ j, 0 ≤ α j
  share1 : ∀ j, α j ≤ 1
  table : ∀ j, ∑ i, |(room (fun x => (w (κ x), u x)) (i, j) : ℝ) - α j * room w i| ≤ g j
  big : ∀ j, m j + K ≤ room u j
  rooms : ∀ i, K < room w i
  start : 1 ≤ β 0
  pos : ∀ b, 0 ≤ β b
  anti : Antitone β
  step : ∀ j b, 0 < b → b ≤ K + 1 → g j * β (b - 1) + K * β (b - 2) ≤ m j * β b

/-- **There and back, a clean statistic of `k` cards keeps at most `β k * β' k`.** -/
theorem passOver_few [Fintype C] {S : Finset (Fin N)} {K : ℕ} (hS : #S ≤ K + 1) (S0 : 0 < #S) {β β' : ℕ → ℝ} {α g m α' g' m' : C → ℝ}
    (go : Spreads u w κ K β α g m) (back : Spreads w u κ⁻¹ K β' α' g' m') {b : ℝ}
    (ne : Module.End.eigenspace (bothWays u w κ) b ⊓ cleans S ≠ ⊥) : b ≤ β #S * β' #S := by
  by_cases b0 : b = 0
  · rw [b0]; exact mul_nonneg (go.pos _) (back.pos _)
  obtain ⟨f, ⟨hf, cl⟩, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have ev : passOver w u κ⁻¹ (passOver u w κ f) = b • f := Module.End.mem_eigenspace_iff.mp hf
  have col : Coloured w f := by
    have : f = b⁻¹ • passOver w u κ⁻¹ (passOver u w κ f) := by rw [ev, smul_smul, inv_mul_cancel₀ b0, one_smul]
    intro π hπ σ
    rw [this, Pi.smul_apply, Pi.smul_apply, passOver_coloured _ π hπ]
  obtain ⟨σ₀, -, top⟩ := exists_max_image univ (fun σ => |f σ|) univ_nonempty
  have top : ∀ σ, |f σ| ≤ |f σ₀| := fun σ => top σ (mem_univ σ)
  have pos : 0 < |f σ₀| := by
    refine lt_of_le_of_ne (abs_nonneg _) fun z => f0 (funext fun σ => ?_)
    exact abs_nonpos_iff.mp ((top σ).trans z.ge)
  have cl' : passOver u w κ f ∈ cleans S := passOver_clean cl
  have there : ∀ σ, |passOver u w κ f σ| ≤ β #S * |f σ₀| := fun σ => by
    rw [passOver_apply, mean_of_coloured col, avg_clean cl S0, sub_zero]
    exact clean_through hS go.share0 go.share1 go.table go.big go.rooms go.start go.pos go.anti go.step col cl top σ
  have home := clean_through hS back.share0 back.share1 back.table back.big back.rooms back.start back.pos back.anti back.step
    (passOver_coloured f) cl' there σ₀
  have at₀ := congrFun ev σ₀
  rw [passOver_apply, mean_of_coloured (passOver_coloured f), avg_clean cl' S0, sub_zero, Pi.smul_apply, smul_eq_mul] at at₀
  rw [at₀, abs_mul, ← mul_assoc, mul_comm (β' _)] at home
  exact (le_abs_self b).trans (le_of_mul_le_mul_right home pos)

/-! ### Many cards -/

variable (u w κ) in
/-- How much likelier than in uniform order a deck can be behind mixed piles and the exchange. -/
noncomputable def crowd : ℝ := N.factorial * #(keeps fun x => (w (κ x), u x)) / ((#(keeps w) : ℝ) * #(keeps u))

/-- The squares of `passOver` on orthonormal statistics add up to at most `crowd - 1`. -/
lemma passOver_basis_le {n : ℕ} {h : Fin n → Perm (Fin N) → ℝ} (orth : ∀ a b, ∑ x, h a x * h b x = if a = b then 1 else 0) :
    ∑ a, ∑ σ, passOver u w κ (h a) σ ^ 2 ≤ crowd u w κ - 1 := by
  classical
  set M : ℝ := ((Fintype.card (Perm (Fin N)) : ℕ) : ℝ) with hM
  have M0 : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have on : Orthonormal ℝ fun a => vec (h a) := by
    rw [orthonormal_iff_ite]; intro a b; rw [inner_vec, orth]
  let T : Module.End ℝ (Perm (Fin N) → ℝ) := mean u * carry κ * mean w
  let e : Perm (Fin N) → Perm (Fin N) → ℝ := fun τ ρ => if τ = ρ then 1 else 0
  have lin : ∀ (L : Module.End ℝ (Perm (Fin N) → ℝ)) g σ, L g σ = ∑ τ, g τ * L (e τ) σ := fun L g σ => by
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ L g]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
  have avgE : ∀ τ, avg (e τ) = 1 / M := fun τ => by simp [avg, e, hM]
  have row : ∀ σ, ∑ τ, passOver u w κ (e τ) σ ^ 2 ≤ (crowd u w κ - 1) / M := fun σ => by
    have p0 : ∀ τ, 0 ≤ T (e τ) σ := fun τ => by
      change 0 ≤ mean u (carry κ (mean w (e τ))) σ
      rw [mean_apply]
      refine div_nonneg (sum_nonneg fun π _ => ?_) (Nat.cast_nonneg _)
      change 0 ≤ mean w (e τ) _
      rw [mean_apply]
      exact div_nonneg (sum_nonneg fun π _ => by dsimp only [e]; split_ifs <;> norm_num) (Nat.cast_nonneg _)
    have top : ∀ τ, T (e τ) σ ≤ crowd u w κ / M := fun τ => by
      have := carry_le_two (u := u) (κ := κ) (mean_coloured (u := w) (e τ)) (fun σ => by
        rw [mean_apply]
        exact div_nonneg (sum_nonneg fun π _ => by dsimp only [e]; split_ifs <;> norm_num) (Nat.cast_nonneg _)) σ
      rw [avg_mean, avgE, mul_one_div] at this
      exact this
    have total : ∑ τ, T (e τ) σ = 1 := by
      have := lin T (fun _ => 1) σ
      simp only [one_mul] at this
      rw [← this]
      change mean u (carry κ (mean w _)) σ = 1
      rw [mean_const]
      change mean u (fun _ => 1) σ = 1
      rw [mean_const]
    have each : ∀ τ, passOver u w κ (e τ) σ ^ 2 ≤ crowd u w κ / M * T (e τ) σ - 2 / M * T (e τ) σ + 1 / M ^ 2 := fun τ => by
      have : passOver u w κ (e τ) σ = T (e τ) σ - 1 / M := by rw [passOver_apply, avgE]; rfl
      rw [this]
      have := mul_le_mul_of_nonneg_right (top τ) (p0 τ)
      have x : (T (e τ) σ - 1 / M) ^ 2 = T (e τ) σ * T (e τ) σ - 2 / M * T (e τ) σ + 1 / M ^ 2 := by field_simp; ring
      rw [x]; linarith
    refine (sum_le_sum fun τ _ => each τ).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, total, sum_const, card_univ, nsmul_eq_mul, ← hM]
    field_simp; ring
  have bessel : ∀ σ, ∑ a, passOver u w κ (h a) σ ^ 2 ≤ (crowd u w κ - 1) / M := fun σ => by
    have := on.sum_inner_products_le (s := univ) (vec fun τ => passOver u w κ (e τ) σ)
    simp only [Real.norm_eq_abs, sq_abs, inner_vec] at this
    refine (le_of_eq (sum_congr rfl fun a _ => by rw [lin])).trans (this.trans (le_of_eq_of_le ?_ (row σ)))
    rw [← real_inner_self_eq_norm_sq, inner_vec]
    exact sum_congr rfl fun τ _ => (sq _).symm
  rw [sum_comm]
  refine (sum_le_sum fun σ _ => bessel σ).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, ← hM, mul_div_cancel₀ _ M0.ne']

/-- **A clean statistic of `k` cards comes in many copies**, so little is left of each. -/
theorem passOver_low {b : ℝ} {S : Finset (Fin N)} (half : 2 * #S ≤ N) (ne : Module.End.eigenspace (bothWays u w κ) b ⊓ cleans S ≠ ⊥) :
    b * N.choose #S ≤ (crowd u w κ - 1) * (#S + 1) := by
  have fair := bothWays_fair (u := u) (w := w) (κ := κ)
  set V := Module.End.eigenspace (bothWays u w κ) b with hV
  have b0 : 0 ≤ b := bothWays_nonneg fun z => ne (by rw [← hV] at z; rw [z, bot_inf_eq])
  obtain ⟨g, ⟨hg, hc⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have dim := copies_dim (F := ∅) (Q := S) (J := univ) (g := g) (by simpa using hc) g0 (disjoint_empty_left _) (disjoint_empty_left _)
    (card_le_univ S |>.trans (by simp)) (V := V) fun π _ sub => fair.renames b g hg π
  rw [card_empty, Nat.sub_zero, card_univ, Fintype.card_fin] at dim
  obtain ⟨h, mem, orth⟩ := exists_basis V
  have total := passOver_basis_le (u := u) (w := w) (κ := κ) orth
  have unit : ∀ a, ∑ σ, passOver u w κ (h a) σ ^ 2 = b := fun a => by
    rw [bothWays_energy (mem a)]
    have := orth a a
    simp only [ite_true, ← sq] at this
    rw [this, mul_one]
  simp only [unit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  have o := overlap_self half
  have f0 : (0 : ℝ) ≤ Module.finrank ℝ V := Nat.cast_nonneg _
  calc b * N.choose #S ≤ b * (Module.finrank ℝ V * overlap N N #S) := mul_le_mul_of_nonneg_left dim b0
    _ ≤ b * (Module.finrank ℝ V * (#S + 1)) := by gcongr
    _ = Module.finrank ℝ V * b * (#S + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right total (by positivity)

end Shufflemath.HumanTime
