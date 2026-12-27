module

public import Shufflemath.HumanTime.Colours

@[expose] public section

/-!
# Dimensions multiply over blocks of cards

A statistic that sees only the piles of the cards is symmetric in the cards of one pile.  So
among `m` cards it has a clean part with at least `m / p` cards free, and these with as many
others form a block.  The copies inside the block (`copies_space`) multiply the dimension left
for the other cards, and so on (`dim_ge`).  This bounds eigenvalues of statistics of nearly
all cards (`Fair.eigen_top`), where one block is too little for large decks.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ}

/-- Orthonormal functions that span a space. -/
lemma exists_basis {α : Type*} [Fintype α] (V : Submodule ℝ (α → ℝ)) :
    ∃ h : Fin (Module.finrank ℝ V) → α → ℝ, (∀ a, h a ∈ V) ∧
      ∀ a b, ∑ x, h a x * h b x = if a = b then 1 else 0 := by
  let W := V.map (vec (α := α)).toLinearMap
  have dim : Module.finrank ℝ W = Module.finrank ℝ V := (vec.submoduleMap V).finrank_eq.symm
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr dim)
  have pre : ∀ a, ∃ f ∈ V, vec f = (b a : EuclideanSpace ℝ α) := fun a => (b a).2
  choose h mem eq using pre
  refine ⟨h, mem, fun a c => ?_⟩
  rw [← inner_vec, eq, eq, ← Submodule.coe_inner]
  exact orthonormal_iff_ite.mp b.orthonormal a c

/-- Copies of a whole space `V₀` of clean statistics: dimensions multiply. -/
theorem copies_space {U Q : Finset (Fin N)} (hQ : Q ⊆ U) {V₀ V : Submodule ℝ (Perm (Fin N) → ℝ)}
    (clean : V₀ ≤ cleansIn U Q)
    (hV : ∀ f ∈ V₀, ∀ π : Perm (Fin N), (∀ c ∉ U, π c = c) → (fun σ => f (σ * π)) ∈ V) :
    ((#U).choose #Q : ℝ) * Module.finrank ℝ V₀ ≤ Module.finrank ℝ V * overlap #U #U #Q := by
  classical
  obtain ⟨e, he, h, mem, orth⟩ : ∃ e, e = Module.finrank ℝ V₀ ∧ ∃ h : Fin e → Perm (Fin N) → ℝ,
      (∀ a, h a ∈ V₀) ∧ ∀ a b, ∑ x, h a x * h b x = if a = b then 1 else 0 :=
    ⟨_, rfl, exists_basis V₀⟩
  rw [← he]
  by_cases e0 : e = 0
  · rw [e0, Nat.cast_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity)
  have pick : ∀ T : U.powersetCard #Q, ∃ π : Perm (Fin N), (∀ c ∉ U, π c = c) ∧
      Q.map π.toEmbedding = T.1 := fun T =>
    have t := mem_powersetCard.mp T.2
    exists_rename hQ t.1 t.2.symm
  choose π fix image using pick
  have keep : ∀ T, U.map (π T).toEmbedding = U := fun T => by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map])
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    by_contra out
    have : π T y = y := (π T).injective (fix T _ out)
    exact out (this.symm ▸ hy)
  let v : Fin e × U.powersetCard #Q → Perm (Fin N) → ℝ := fun i σ => h i.1 (σ * π i.2)
  have fact : (0 : ℝ) < Fintype.card (Perm (Fin N)) := by exact_mod_cast Fintype.card_pos
  have rank := rank_bound' V v (fun i => hV _ (mem i.1) _ (fix i.2)) fun i =>
    (Equiv.sum_comp (Equiv.mulRight (π i.2)) fun σ => h i.1 σ * h i.1 σ).trans (by simp [orth])
  -- one vector against all copies on `T'`
  have near : ∀ (i : Fin e × U.powersetCard #Q) (T' : U.powersetCard #Q),
      ∑ b, (∑ σ, v i σ * v (b, T') σ) ^ 2 ≤ 1 / ((#U - #Q).choose #(T'.1 \ i.2.1) : ℝ) ^ 2 := by
    rintro ⟨a, T⟩ T'
    have t := mem_powersetCard.mp T.2
    have t' := mem_powersetCard.mp T'.2
    set c : Fin e → ℝ := fun b => ∑ σ, v (a, T) σ * v (b, T') σ
    set S := ∑ b, c b ^ 2
    have small : #(T'.1 \ T.1) + #Q ≤ #U := by
      have := card_union_of_disjoint (sdiff_disjoint : Disjoint (T'.1 \ T.1) T.1)
      rw [t.2] at this
      rw [← this]
      exact card_le_card (union_subset (sdiff_subset.trans t'.1) t.1)
    have pos : (0 : ℝ) < (#U - #Q).choose #(T'.1 \ T.1) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
    by_cases z : S = 0
    · rw [z]; positivity
    have Sp : 0 < S := lt_of_le_of_ne S0 (Ne.symm z)
    -- the combination of the copies with coefficients `c`
    let H : Perm (Fin N) → ℝ := ∑ b, c b • h b
    have HV : H ∈ V₀ := Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (mem b)
    have Hval : ∀ σ, H σ = ∑ b, c b * h b σ := fun σ => by simp [H]
    have HH : ∑ σ, H σ * H σ = S := by
      simp only [Hval, sum_mul_sum]
      rw [sum_comm]
      have : ∀ b, ∑ σ, ∑ b', c b * h b σ * (c b' * h b' σ) = c b ^ 2 := by
        intro b
        rw [sum_comm]
        have : ∀ b', ∑ σ, c b * h b σ * (c b' * h b' σ) = c b * c b' * if b = b' then 1 else 0 := by
          intro b'
          rw [← orth, mul_sum]
          exact sum_congr rfl fun σ _ => by ring
        simp [this, sq]
      exact sum_congr rfl fun b _ => this b
    have vH : ∑ σ, v (a, T) σ * H (σ * π T') = S := by
      simp only [Hval, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sq, show c b * c b = c b * ∑ σ, v (a, T) σ * v (b, T') σ from rfl, mul_sum]
      exact sum_congr rfl fun σ _ => by simp only [v]; ring
    have c1 : Clean U (Q.map (π T).toEmbedding) fun σ => (Real.sqrt S • h a) (σ * π T) :=
      Clean.rename (clean (Submodule.smul_mem _ _ (mem a))) (π T) (keep T)
    have c2 := Clean.rename (clean HV) (π T') (keep T')
    rw [image] at c1 c2
    have n1 : ∑ σ, (Real.sqrt S • h a) (σ * π T) * (Real.sqrt S • h a) (σ * π T) = S := by
      refine (Equiv.sum_comp (Equiv.mulRight (π T)) fun σ =>
        (Real.sqrt S • h a) σ * (Real.sqrt S • h a) σ).trans ?_
      have : ∀ σ, (Real.sqrt S • h a) σ * (Real.sqrt S • h a) σ = S * (h a σ * h a σ) := fun σ => by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_mul_mul_comm, Real.mul_self_sqrt S0]
      simp only [this, ← mul_sum, orth, ite_true, mul_one]
    have n2 : ∑ σ, H (σ * π T') * H (σ * π T') = S :=
      (Equiv.sum_comp (Equiv.mulRight (π T')) fun σ => H σ * H σ).trans HH
    have k := clean_corr (B := S / Fintype.card (Perm (Fin N))) _ small c1 c2 t.1 t'.1 t.2 t'.2 rfl
      (by rw [corr, avg, n1]) (by rw [corr, avg, n2])
    have prod : ∑ σ, (Real.sqrt S • h a) (σ * π T) * H (σ * π T') = Real.sqrt S * S := by
      rw [← vH, mul_sum]
      exact sum_congr rfl fun σ _ => by simp only [Pi.smul_apply, smul_eq_mul, v]; ring
    rw [corr, avg, prod, abs_div, abs_of_pos fact, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right fact, abs_of_nonneg (by positivity)] at k
    have k' : Real.sqrt S * (#U - #Q).choose #(T'.1 \ T.1) ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ Sp
      linarith
    rw [le_div_iff₀ (by positivity), ← Real.sq_sqrt S0, ← mul_pow]
    exact pow_le_one₀ (by positivity) k'
  have row : ∀ i : Fin e × U.powersetCard #Q, ∑ j, (∑ σ, v i σ * v j σ) ^ 2 ≤ overlap #U #U #Q := by
    intro i
    have t := mem_powersetCard.mp i.2.2
    rw [Fintype.sum_prod_type_right]
    calc _ ≤ ∑ T' : U.powersetCard #Q, 1 / ((#U - #Q).choose #(T'.1 \ i.2.1) : ℝ) ^ 2 :=
          sum_le_sum fun T' _ => near i T'
      _ = overlap #U #U #Q := sum_far t.1 t.2
  have total := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin e × U.powersetCard #Q))) => row i
  rw [sum_const, card_univ, nsmul_eq_mul] at total
  have cardι : (Fintype.card (Fin e × U.powersetCard #Q) : ℝ) = (#U).choose #Q * e := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, card_powersetCard]; push_cast; ring
  rw [cardι] at rank total
  have p : (0 : ℝ) < (#U).choose #Q * e :=
    mul_pos (by exact_mod_cast Nat.choose_pos (card_le_card hQ)) (by exact_mod_cast Nat.pos_of_ne_zero e0)
  have := rank.trans (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _))
  refine le_of_mul_le_mul_left ?_ p
  linarith

lemma overlap_le {f q : ℕ} (h : q ≤ f) : overlap (f + q) (f + q) q ≤ q + 1 := by
  rw [overlap, Nat.add_sub_cancel, min_eq_left h]
  have : ∀ j ∈ range (q + 1), (q.choose j * f.choose j : ℝ) / f.choose j ^ 2 ≤ 1 := by
    intro j hj
    have pos : (0 : ℝ) < f.choose j := by
      exact_mod_cast Nat.choose_pos (by rw [mem_range] at hj; omega)
    rw [div_le_one (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose j h) pos.le
  refine (sum_le_sum this).trans (le_of_eq ?_)
  simp

/-- The same for copies on `J` of all `N` cards. -/
lemma overlap_le' {J k : ℕ} (hk : k ≤ J) (hJ : J ≤ N) (h : k * (J - k) ≤ (N - k) ^ 2) :
    overlap N J k ≤ J - k + 1 := by
  set a := J - k
  set n := N - k
  have an : a ≤ n := Nat.sub_le_sub_right hJ k
  have each : ∀ j ≤ a, k.descFactorial j * a.descFactorial j ≤ n.descFactorial j ^ 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have one : (k - j) * (a - j) ≤ (n - j) ^ 2 := by
        rcases le_total k j with c | c
        · rw [Nat.sub_eq_zero_of_le c, zero_mul]; positivity
        obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le c
        obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ a)
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le an
        rw [show k - j = x by omega, show a - j = y by omega, show n - j = y + z by omega]
        rw [show n = j + y + z by omega, hy, hx] at h
        rcases le_total x (y + 2 * z) with d | d
        · nlinarith [Nat.mul_le_mul_right y d, sq_nonneg z]
        · nlinarith [Nat.mul_le_mul_left j d]
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
      calc _ = (k - j) * (a - j) * (k.descFactorial j * a.descFactorial j) := by ring
        _ ≤ (n - j) ^ 2 * n.descFactorial j ^ 2 := Nat.mul_le_mul one (ih (by omega))
        _ = _ := by ring
  have small : ∀ j ∈ range (a + 1), (k.choose j * a.choose j : ℝ) / n.choose j ^ 2 ≤ 1 := by
    intro j hj
    have ja : j ≤ a := by rw [mem_range] at hj; omega
    have pos : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (ja.trans an)
    rw [div_le_one (by positivity)]
    have := each j ja
    simp only [Nat.descFactorial_eq_factorial_mul_choose] at this
    have f := Nat.factorial_pos j
    have : j.factorial ^ 2 * (k.choose j * a.choose j) ≤ j.factorial ^ 2 * n.choose j ^ 2 := by
      nlinarith
    exact_mod_cast Nat.le_of_mul_le_mul_left this (by positivity)
  have sub : range (min k a + 1) ⊆ range (a + 1) := range_subset_range.mpr (by omega)
  calc overlap N J k ≤ ∑ j ∈ range (a + 1), (k.choose j * a.choose j : ℝ) / n.choose j ^ 2 :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ ≤ ∑ _j ∈ range (a + 1), 1 := sum_le_sum small
    _ = J - k + 1 := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast [a, hk]; ring

variable {p : ℕ} {u : Fin N → Fin p}

/-- A statistic that does not tell the cards `F` apart has a clean part that leaves them free. -/
lemma exists_clean {U F : Finset (Fin N)} (FU : F ⊆ U) {V : Submodule ℝ (Perm (Fin N) → ℝ)}
    (hV : RenamesIn U V) {m : Perm (Fin N) → ℝ} (mV : m ∈ V) (mL : m ∈ localsIn U (U \ F))
    (m0 : m ≠ 0) : ∃ S ⊆ U, V ⊓ cleansIn U S ≠ ⊥ ∧ #F ≤ #(U \ S) := by
  by_contra none
  push Not at none
  have span := clean_span_in hV (U \ F) sdiff_subset ⟨mV, mL⟩
  have bot : (⨆ T ∈ (U \ F).powerset, V ⊓ cleansIn U T) = ⊥ := by
    refine iSup₂_eq_bot.mpr fun T hT => ?_
    by_contra c
    have hT := mem_powerset.mp hT
    have lt := none T (hT.trans sdiff_subset) c
    have : #F ≤ #(U \ T) := card_le_card fun x hx =>
      mem_sdiff.mpr ⟨FU hx, fun t => (mem_sdiff.mp (hT t)).2 hx⟩
    omega
  rw [bot] at span
  exact m0 ((Submodule.mem_bot ℝ).mp span)

/-- A statistic of piles among the cards `U` has a clean part that leaves at least one in `p` of
them free. -/
lemma exists_free {U : Finset (Fin N)} (hU : U.Nonempty) {V : Submodule ℝ (Perm (Fin N) → ℝ)} (ne : V ≠ ⊥)
    (hV : RenamesIn U V) (col : ∀ f ∈ V, Coloured u f) :
    ∃ S ⊆ U, V ⊓ cleansIn U S ≠ ⊥ ∧ #U ≤ p * #(U \ S) := by
  classical
  obtain ⟨h, hh, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨σ₀, h0⟩ := Function.ne_iff.mp h0
  -- a pile with many of the cards `U`
  obtain ⟨a, ha⟩ : ∃ a, #U ≤ p * #(U.filter fun c => u (σ₀ c) = a) := by
    by_contra c
    push Not at c
    have fib := card_eq_sum_card_fiberwise (f := fun c => u (σ₀ c)) (s := U) (t := univ)
      fun _ _ => mem_univ _
    have p0 : 0 < p := hU.elim fun x _ => (u x).pos
    have : ∑ a : Fin p, p * #(U.filter fun c => u (σ₀ c) = a) < ∑ _a : Fin p, #U :=
      sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun a _ => c a
    rw [← mul_sum, ← fib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  set F := U.filter fun c => u (σ₀ c) = a
  have FU : F ⊆ U := filter_subset _ _
  let P : Finset (Perm (Fin N)) := univ.filter fun w => ∀ c ∉ F, w c = c
  have memP : ∀ {w}, w ∈ P ↔ ∀ c ∉ F, w c = c := by simp [P]
  let m : Perm (Fin N) → ℝ := fun σ => ∑ w ∈ P, h (σ * w)
  have mV : m ∈ V := by
    have : m = ∑ w ∈ P, fun σ => h (σ * w) := by funext σ; simp [m]
    rw [this]
    exact Submodule.sum_mem _ fun w hw => hV h hh w fun c hc => memP.mp hw c fun x => hc (FU x)
  have mL : m ∈ localsIn U (U \ F) := by
    intro x hx y hy σ
    rw [sdiff_sdiff_right_self, mem_inter] at hx hy
    have sw : ∀ w, w ∈ P → swap x y * w ∈ P := fun w hw => memP.mpr fun c hc => by
      rw [Perm.mul_apply, memP.mp hw c hc, swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem hx.2 hc).symm (ne_of_mem_of_not_mem hy.2 hc).symm]
    refine sum_equiv (Equiv.mulLeft (swap x y)) (fun w => ⟨sw w, fun h => ?_⟩) fun w _ => ?_
    · have := sw _ h
      rwa [Equiv.coe_mulLeft, ← mul_assoc, Equiv.swap_mul_self, one_mul] at this
    · rw [Equiv.coe_mulLeft, mul_assoc]
  have m0 : m ≠ 0 := by
    have each : ∀ w ∈ P, h (σ₀ * w) = h σ₀ := by
      intro w hw
      have inF : ∀ c ∈ F, w c ∈ F := fun c hc => by
        by_contra out
        have : w c = c := w.injective (memP.mp hw _ out)
        exact out (this.symm ▸ hc)
      have := col h hh (σ₀ * w * σ₀⁻¹) (fun x => by
        have e : x = σ₀ (σ₀⁻¹ x) := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        rw [Perm.mul_apply, Perm.mul_apply]
        by_cases c : σ₀⁻¹ x ∈ F
        · rw [(mem_filter.mp (inF _ c)).2, e]
          simpa using (mem_filter.mp c).2.symm
        · rw [memP.mp hw _ c, ← e]) σ₀
      rwa [inv_mul_cancel_right] at this
    intro z
    have := congrFun z σ₀
    simp only [m, Pi.zero_apply] at this
    rw [sum_congr rfl each, sum_const, nsmul_eq_mul] at this
    rcases mul_eq_zero.mp this with c | c
    · exact (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨1, memP.mpr fun _ _ => rfl⟩).ne') c
    · exact h0 c
  obtain ⟨S, SU, ne, le⟩ := exists_clean FU hV mV mL m0
  exact ⟨S, SU, ne, ha.trans (Nat.mul_le_mul_left p le)⟩

/-- `D m c` bounds the dimension that `m` cards must give, if at most `c` cards can be free.  The
first block takes the largest free set, `f` cards, so no later one is larger. -/
def Grows (N p cap : ℕ) (D : ℕ → ℕ → ℝ) : Prop := (∀ c ≤ cap, D 0 c ≤ 1) ∧
  ∀ m ≤ N, ∀ c ≤ cap, ∀ f ≤ c, 0 < m → m ≤ p * f → f ≤ m → D m c * ((min f (m - f) : ℕ) + 1) ≤
    (f + min f (m - f)).choose (min f (m - f)) * D (m - f - min f (m - f)) f

/-- A table for more cards, more piles and more free cards will do. -/
lemma Grows.mono {N' p' cap cap' : ℕ} {D : ℕ → ℕ → ℝ} (h : Grows N' p' cap' D) (hN : N ≤ N') (hp : p ≤ p') (hc : cap ≤ cap') :
    Grows N p cap D :=
  ⟨fun c c' => h.1 c (c'.trans hc), fun m mN c c' f fc m0 mp fm =>
    h.2 m (mN.trans hN) c (c'.trans hc) f fc m0 (mp.trans (Nat.mul_le_mul_right f hp)) fm⟩

/-- `f` does not tell the cards `F` apart. -/
def Alike (F : Finset (Fin N)) (f : Perm (Fin N) → ℝ) : Prop := ∀ a ∈ F, ∀ b ∈ F, ∀ σ, f (σ * swap a b) = f σ

theorem dim_ge {cap : ℕ} {D : ℕ → ℕ → ℝ} (hD : Grows N p cap D) (U : Finset (Fin N))
    (V : Submodule ℝ (Perm (Fin N) → ℝ)) (ne : V ≠ ⊥) (hV : RenamesIn U V)
    (col : ∀ f ∈ V, Coloured u f) {c : ℕ} (hc : c ≤ cap)
    (few : ∀ f ∈ V, ∀ F ⊆ U, c < #F →
      Alike F f → f = 0) :
    D #U c ≤ Module.finrank ℝ V := by
  classical
  induction hn : #U using Nat.strong_induction_on generalizing U V c with
  | _ m ih =>
  have dim : 1 ≤ Module.finrank ℝ V := Submodule.one_le_finrank_iff.mpr ne
  rcases Nat.eq_zero_or_pos m with rfl | mpos
  · exact (hD.1 c hc).trans (by exact_mod_cast dim)
  -- the largest free set
  obtain ⟨S₀, SU₀, neS₀, big₀⟩ := exists_free (card_pos.mp (hn ▸ mpos)) ne hV col
  obtain ⟨S, memS, max⟩ := exists_max_image (U.powerset.filter fun S => V ⊓ cleansIn U S ≠ ⊥)
    (fun S => #(U \ S)) ⟨S₀, mem_filter.mpr ⟨mem_powerset.mpr SU₀, neS₀⟩⟩
  obtain ⟨SU, neS⟩ := mem_filter.mp memS
  rw [mem_powerset] at SU
  have big := big₀.trans (Nat.mul_le_mul_left p (max S₀ (mem_filter.mpr ⟨mem_powerset.mpr SU₀, neS₀⟩)))
  obtain ⟨g, ⟨gV, gc⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot neS
  set f := #(U \ S)
  have fcap : f ≤ c := by
    by_contra c
    exact g0 (few g gV (U \ S) sdiff_subset (by omega) gc.other)
  have cS : #S = m - f := by have := card_sdiff_of_subset SU; have := card_le_card SU; omega
  have fm : f ≤ m := by rw [← hn]; exact card_le_card sdiff_subset
  set q := min f (m - f)
  obtain ⟨Q, QS, hq⟩ := exists_subset_card_eq (s := S) (n := q) (by rw [cS]; exact min_le_right _ _)
  set U₁ := U \ S ∪ Q
  have dis : Disjoint (U \ S) Q := disjoint_of_subset_right QS sdiff_disjoint
  have cU : #U₁ = f + q := by rw [card_union_of_disjoint dis, hq]
  have rest : U₁ \ Q = U \ S := by
    rw [union_sdiff_distrib, _root_.sdiff_self, bot_eq_empty, union_empty,
      sdiff_eq_self_of_disjoint dis]
  have U₁U : U₁ ⊆ U := union_subset sdiff_subset (QS.trans SU)
  set V₀ := V ⊓ cleansIn U₁ Q
  have ne₀ : V₀ ≠ ⊥ := fun z => g0 ((Submodule.mem_bot ℝ).mp (z ▸ ⟨gV,
    fun a ha b hb => gc.other a (rest ▸ ha) b (rest ▸ hb),
    fun i hi σ => by rw [rest]; exact gc.mean i (QS hi) σ⟩))
  have fixes : ∀ {π : Perm (Fin N)}, (∀ c ∉ S \ Q, π c = c) → ∀ X ⊆ U₁,
      X.map π.toEmbedding = X := by
    intro π hπ X hX
    have fx : ∀ x ∈ X, π x = x := fun x hx => hπ x fun h => by
      rcases mem_union.mp (hX hx) with a | a
      · exact (mem_sdiff.mp a).2 (mem_sdiff.mp h).1
      · exact (mem_sdiff.mp h).2 a
    refine (eq_of_subset_of_card_le (fun x hx => mem_map.mpr ⟨x, hx, fx x hx⟩)
      (by rw [card_map])).symm
  have left := ih #(S \ Q) (by
      rw [card_sdiff_of_subset QS, cS, hq]
      have : 0 < f := Nat.pos_of_ne_zero fun z => by rw [z, mul_zero] at big; omega
      omega) (S \ Q) V₀ ne₀
    (fun h hh π hπ => ⟨hV h hh.1 π fun c hc => hπ c fun x => hc (SU (mem_sdiff.mp x).1), by
      have := Clean.rename hh.2 π (fixes hπ U₁ le_rfl)
      rwa [fixes hπ Q subset_union_right] at this⟩)
    (fun h hh => col h hh.1) (fcap.trans hc) (fun h hh F hF more sym => by
      by_contra h0
      have FU := hF.trans (sdiff_subset.trans SU)
      obtain ⟨T, TU, neT, le⟩ := exists_clean FU hV hh.1
        (fun x hx y hy => sym x (by simpa [FU] using hx) y (by simpa [FU] using hy)) h0
      have := max T (mem_filter.mpr ⟨mem_powerset.mpr TU, neT⟩)
      omega) rfl
  have mul := copies_space (V := V) (subset_union_right : Q ⊆ U₁) (V₀ := V₀) inf_le_right
    fun h hh π hπ => hV h hh.1 π fun c hc => hπ c fun x => hc (U₁U x)
  rw [cU, hq] at mul
  have small : overlap (f + q) (f + q) q ≤ q + 1 := overlap_le (min_le_left _ _)
  have grow := hD.2 m (by rw [← hn]; exact (card_le_univ U).trans (Fintype.card_fin N).le) c hc f fcap mpos
    (by rw [← hn]; exact big) fm
  rw [card_sdiff_of_subset QS, cS, hq] at left
  have grow : D m c * (q + 1) ≤ (f + q).choose q * D (m - f - q) f := grow
  have pos : (0 : ℝ) < q + 1 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  calc _ ≤ _ := grow
    _ ≤ (f + q).choose q * (Module.finrank ℝ V₀ : ℝ) :=
        mul_le_mul_of_nonneg_left left (Nat.cast_nonneg _)
    _ ≤ _ := mul
    _ ≤ _ := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)

/-- Isolate the part of an eigenspace orthogonal to every lower degree.
Keeping only cards in `J` still leaves a nonzero space if `J` is large enough. -/
theorem Fair.degree_space {B : Module.End ℝ (Perm (Fin N) → ℝ)} (h : Fair B) {a : ℝ} {c : ℕ}
    {S J : Finset (Fin N)} (hJ : #S ≤ #J) (hS : N ≤ #S + c)
    (ne : Module.End.eigenspace B a ⊓ cleans S ≠ ⊥) :
    ∃ V ≤ Module.End.eigenspace B a ⊓ locals J, V ≠ ⊥ ∧ RenamesIn J V ∧
      ∀ f ∈ V, ∀ F, c < #F → Alike F f → f = 0 := by
  classical
  obtain ⟨g, ⟨hg, cl⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  -- orthogonal to all statistics of fewer cards
  let O : Submodule ℝ (Perm (Fin N) → ℝ) :=
    { carrier := {f | ∀ S' : Finset (Fin N), #S' < #S → ∀ k ∈ locals S', ∑ σ, f σ * k σ = 0}
      zero_mem' := fun _ _ _ _ => by simp
      add_mem' := fun hf hk S' l k hk' => by
        simp only [Pi.add_apply, add_mul, sum_add_distrib, hf S' l k hk', hk S' l k hk', add_zero]
      smul_mem' := fun c f hf S' l k hk' => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hf S' l k hk', mul_zero] }
  have turn : ∀ f ∈ O, ∀ π : Perm (Fin N), (fun σ => f (σ * π)) ∈ O := fun f hf π S' l k hk => by
    rw [← hf _ (by rwa [card_map]) _ (local_rename hk π⁻¹),
      ← Equiv.sum_comp (Equiv.mulRight π) fun σ => f σ * k (σ * π⁻¹)]
    exact sum_congr rfl fun σ _ => by simp
  set V := Module.End.eigenspace B a ⊓ locals J ⊓ O
  have neV : V ≠ ⊥ := by
    obtain ⟨S', S'J, card⟩ := exists_subset_card_eq hJ
    obtain ⟨π, -, image⟩ := exists_rename (U := univ) (subset_univ S) (subset_univ S') card.symm
    have cl' := cl.rename π (map_univ_equiv π)
    rw [image] at cl'
    refine fun z => g0 ?_
    have : (fun σ => g (σ * π)) = 0 := (Submodule.mem_bot ℝ).mp (z ▸ ⟨⟨h.renames a g hg π,
      cleans_le S'J cl'⟩, turn g (fun S' l k hk => clean_orth cl hk l) π⟩)
    funext σ
    simpa using congrFun this (σ * π⁻¹)
  have ren : RenamesIn J V := fun f hf π fix => by
    have keep : J.map π.toEmbedding = J := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map])
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      by_contra out
      exact out ((π.injective (fix _ out) : π y = y).symm ▸ hy)
    exact ⟨⟨h.renames a f hf.1.1 π, by have := local_rename hf.1.2 π; rwa [keep] at this⟩,
      turn f hf.2 π⟩
  refine ⟨V, inf_le_left, neV, ren, ?_⟩
  intro f hf F big sym
  have loc : f ∈ locals Fᶜ := fun x hx y hy => sym x (by simpa using hx) y (by simpa using hy)
  have z := hf.2 Fᶜ (by
    have := card_le_univ F
    rw [Fintype.card_fin] at this
    rw [card_compl, Fintype.card_fin]; omega) f loc
  funext σ
  exact mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp z σ (mem_univ σ))

/-- A clean eigenvector of all but `c` cards that sees only piles has a small eigenvalue, by the
trace on any `J` cards that hold as many. -/
theorem Fair.eigen_top {B : Module.End ℝ (Perm (Fin N) → ℝ)} (h : Fair B) {a t : ℝ} {cap c : ℕ}
    {D : ℕ → ℕ → ℝ} (hD : Grows N p cap D) (hc : c ≤ cap)
    (col : ∀ f ∈ Module.End.eigenspace B a, Coloured u f) {S J : Finset (Fin N)} (hJ : #S ≤ #J)
    (hS : N ≤ #S + c) (tr : TraceLe B J t)
    (ne : Module.End.eigenspace B a ⊓ cleans S ≠ ⊥) : a ^ 2 * D #J c ≤ t := by
  obtain ⟨V, sub, neV, ren, few⟩ := h.degree_space hJ hS ne
  have dim := dim_ge hD J V neV ren (fun f hf => col f (sub hf).1) hc
    (fun f hf F _ => few f hf F)
  refine le_trans (mul_le_mul_of_nonneg_left (dim.trans ?_) (sq_nonneg a)) (tr.one a)
  exact_mod_cast Submodule.finrank_mono sub

end Shufflemath.HumanTime
