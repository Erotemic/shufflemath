module

public import Shufflemath.HumanTime.Passes

@[expose] public section

/-!
# Statistics of few cards are nearly orthogonal

`σ c` is the place of card `c`.  Among the cards `U` (the others being fixed), a statistic is
`Clean U S` if it depends only on the places of the cards `S` and has mean 0 over the place of
each of them.  Two clean statistics of `k` cards whose card sets differ in `j` cards have
correlation at most `1 / (#U - k).choose j` (`clean_corr`).  So the copies of one clean
statistic on many card sets span many dimensions (`rank_bound`).  And clean statistics are
everywhere: a space closed under renaming the cards is spanned by them (`clean_span`).
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ} {U S S' : Finset (Fin N)} {f h : Perm (Fin N) → ℝ}

structure Clean (U S : Finset (Fin N)) (f : Perm (Fin N) → ℝ) : Prop where
  /-- Exchanging two other cards changes nothing. -/
  other : ∀ a ∈ U \ S, ∀ b ∈ U \ S, ∀ σ, f (σ * swap a b) = f σ
  /-- Mean 0 over the places a card of `S` can have. -/
  mean : ∀ i ∈ S, ∀ σ, ∑ c ∈ U \ S, f (σ * swap i c) = -f σ

/-- Renaming the cards of a clean statistic. -/
lemma Clean.rename (hf : Clean U S f) (π : Perm (Fin N)) (hπ : U.map π.toEmbedding = U) :
    Clean U (S.map π.toEmbedding) fun σ => f (σ * π) := by
  have conj : ∀ (σ : Perm (Fin N)) (a b), σ * swap (π a) (π b) * π = σ * π * swap a b := by
    intro σ a b
    rw [mul_assoc, mul_assoc, Equiv.mul_swap_eq_swap_mul]
  have e : U \ S.map π.toEmbedding = (U \ S).map π.toEmbedding := by
    conv_lhs => rw [← hπ]
    ext x; simp only [mem_sdiff, mem_map_equiv]
  refine ⟨fun a ha b hb σ => ?_, fun i hi σ => ?_⟩
  · rw [e] at ha hb
    obtain ⟨a, ha', rfl⟩ := mem_map.mp ha
    obtain ⟨b, hb', rfl⟩ := mem_map.mp hb
    exact (congrArg f (conj σ a b)).trans (hf.other a ha' b hb' _)
  · obtain ⟨i, hi', rfl⟩ := mem_map.mp hi
    rw [e, sum_map, ← hf.mean i hi']
    exact sum_congr rfl fun c _ => congrArg f (conj σ i c)

lemma map_swap {i c : Fin N} (hi : i ∈ U) (hc : c ∈ U) : U.map (swap i c).toEmbedding = U := by
  ext x
  rw [mem_map_equiv, symm_swap]
  by_cases xi : x = i
  · subst xi; simp [hi, hc]
  by_cases xc : x = c
  · subst xc; simp [hi, hc]
  · rw [swap_apply_of_ne_of_ne xi xc]

/-- Mean product. -/
noncomputable def corr (f h : Perm (Fin N) → ℝ) : ℝ := avg fun σ => f σ * h σ

lemma corr_shift (f h : Perm (Fin N) → ℝ) (π : Perm (Fin N)) :
    corr (fun σ => f (σ * π)) (fun σ => h (σ * π)) = corr f h :=
  congrArg (· / _) (Equiv.sum_comp (Equiv.mulRight π) fun σ => f σ * h σ)

lemma abs_corr_le {B : ℝ} (hf : corr f f ≤ B) (hh : corr h h ≤ B) : |corr f h| ≤ B := by
  have key : ∀ s : ℝ, s ^ 2 = 1 → s * corr f h ≤ B := by
    intro s hs
    have p : 0 ≤ avg fun σ => (f σ - s * h σ) ^ 2 :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    have e : (avg fun σ => (f σ - s * h σ) ^ 2) = corr f f - 2 * (s * corr f h) + s ^ 2 * corr h h := by
      simp only [corr, avg, mul_div_assoc', mul_sum, ← sub_div, ← add_div, ← sum_sub_distrib,
        ← sum_add_distrib]
      exact congrArg (· / _) (sum_congr rfl fun _ _ => by ring)
    rw [e, hs] at p
    linarith
  exact abs_le.mpr ⟨by linarith [key (-1) (by norm_num)], by linarith [key 1 (by norm_num)]⟩

/-- Clean statistics of `k` cards that differ in `j` cards are nearly orthogonal. -/
theorem clean_corr {k : ℕ} {B : ℝ} (j : ℕ) (hj : j + k ≤ #U) (hf : Clean U S f) (hh : Clean U S' h)
    (hU : S ⊆ U) (hU' : S' ⊆ U)
    (hS : #S = k) (hS' : #S' = k) (diff : #(S' \ S) = j) (bf : corr f f ≤ B) (bh : corr h h ≤ B) :
    |corr f h| * (#U - k).choose j ≤ B := by
  induction j generalizing S' h with
  | zero => simpa using abs_corr_le bf bh
  | succ j ih =>
    obtain ⟨i, hi⟩ : (S' \ S).Nonempty := card_pos.mp (by omega)
    have hi' := mem_sdiff.mp hi
    have diff' : #(S \ S') = j + 1 := by rw [card_sdiff_comm (hS.trans hS'.symm), diff]
    -- cards outside both sets
    have free : #((U \ S') \ (S \ S')) = #U - k - (j + 1) := by
      rw [card_sdiff_of_subset (sdiff_subset_sdiff hU le_rfl), card_sdiff_of_subset hU', hS', diff']
    have same : ∀ c ∈ (U \ S') \ (S \ S'), corr f (fun σ => h (σ * swap i c)) = corr f h := by
      intro c hc
      have hcS : c ∉ S := fun m => (mem_sdiff.mp hc).2
        (mem_sdiff.mpr ⟨m, (mem_sdiff.mp (mem_sdiff.mp hc).1).2⟩)
      rw [← corr_shift f h (swap i c)]
      congr 1; funext σ
      exact (hf.other i (mem_sdiff.mpr ⟨hU' hi'.1, hi'.2⟩) c
        (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hc).1).1, hcS⟩) σ).symm
    have total : ∑ c ∈ U \ S', corr f (fun σ => h (σ * swap i c)) = -corr f h := by
      simp only [corr, avg]
      rw [← sum_div, sum_comm, ← neg_div, ← sum_neg_distrib]
      refine congrArg (· / _) (sum_congr rfl fun σ _ => ?_)
      rw [← mul_sum, hh.mean i hi'.1]; ring
    have near : ∀ c ∈ S \ S', |corr f (fun σ => h (σ * swap i c))| * (#U - k).choose j ≤ B := by
      intro c hc
      have hc' := mem_sdiff.mp hc
      have keep := map_swap (hU' hi'.1) (hU hc'.1)
      refine ih (by omega) (hh.rename (swap i c) keep)
        ((map_subset_map.mpr hU').trans keep.subset) (by rw [card_map, hS']) ?_
        ((corr_shift h h _).trans_le bh)
      have e : S'.map (swap i c).toEmbedding \ S = (S' \ S).erase i := by
        ext x
        simp only [mem_sdiff, mem_erase, mem_map_equiv, symm_swap]
        by_cases xi : x = i
        · subst xi; simp [hc'.2]
        by_cases xc : x = c
        · subst xc; simp [hc'.1]
        · rw [swap_apply_of_ne_of_ne xi xc]; simp [xi]
      rw [e, card_erase_of_mem hi, diff, Nat.add_sub_cancel]
    rw [← sum_sdiff (s₁ := S \ S') (sdiff_subset_sdiff hU le_rfl),
      sum_congr rfl same, sum_const, free, nsmul_eq_mul] at total
    have sum_near : |∑ c ∈ S \ S', corr f (fun σ => h (σ * swap i c))| * (#U - k).choose j ≤
        (j + 1) * B := by
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
      rw [sum_mul]
      refine (sum_le_sum near).trans (le_of_eq ?_)
      rw [sum_const, diff', nsmul_eq_mul]; push_cast; ring
    have e : ∑ c ∈ S \ S', corr f (fun σ => h (σ * swap i c)) =
        -((#U - k - (j + 1) : ℕ) + 1) * corr f h := by linarith
    have pos : (0 : ℝ) ≤ (#U - k - (j + 1) : ℕ) + 1 := by positivity
    rw [e, abs_mul, abs_neg, abs_of_nonneg pos] at sum_near
    have binom : ((#U - k).choose (j + 1) : ℝ) * (j + 1) =
        (#U - k).choose j * ((#U - k - (j + 1) : ℕ) + 1) := by
      have := Nat.choose_succ_right_eq (#U - k) j
      rw [show #U - k - j = #U - k - (j + 1) + 1 by omega] at this
      exact_mod_cast this
    have : (|corr f h| * (#U - k).choose (j + 1)) * (j + 1) ≤ B * (j + 1) := by
      rw [mul_assoc, binom]; linarith
    exact le_of_mul_le_mul_right this (by positivity)

/-- If `n` unit vectors lie in a space of dimension `d`, the squares of all their products add
up to at least `n ^ 2 / d`. -/
theorem rank_bound {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → κ → ℝ)
    (unit : ∀ i, ∑ a, x i a ^ 2 = 1) :
    (Fintype.card ι : ℝ) ^ 2 ≤ Fintype.card κ * ∑ i, ∑ j, (∑ a, x i a * x j a) ^ 2 := by
  -- both sides through the matrix `∑ i, x i a * x i b`
  have flip : ∑ i, ∑ j, (∑ a, x i a * x j a) ^ 2 = ∑ a, ∑ b, (∑ i, x i a * x i b) ^ 2 := by
    simp only [sq, sum_mul_sum]
    calc _ = ∑ i, ∑ a, ∑ j, ∑ b, x i a * x j a * (x i b * x j b) :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, x i a * x j a * (x i b * x j b) := by
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_comm
      _ = _ := by
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have trace : ∑ a, ∑ i, x i a * x i a = Fintype.card ι := by
    rw [sum_comm]
    simp only [← sq, unit, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [flip, ← trace]
  refine (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a => ∑ i, x i a * x i a)).trans ?_
  rw [card_univ]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  exact single_le_sum (f := fun b => (∑ i, x i a * x i b) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)

/-! ### Clean statistics span -/

/-- Orthogonal decomposition of functions on a finite type. -/
lemma exists_orth {α : Type*} [Fintype α] (D : Submodule ℝ (α → ℝ)) (f : α → ℝ) :
    ∃ d ∈ D, ∀ e ∈ D, ∑ x, (f x - d x) * e x = 0 := by
  set L := (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm
  obtain ⟨y, hy, z, hz, e⟩ := (D.map L.toLinearMap).exists_add_mem_mem_orthogonal (L f)
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨d, hd, fun g hg => ?_⟩
  have o := (Submodule.mem_orthogonal _ _).mp hz (L g) ⟨g, hg, rfl⟩
  have ez : z = L (f - d) := by rw [map_sub, e]; simp
  rw [ez] at o
  simpa [L, PiLp.inner_apply] using o

/-- The statistics that are clean among the cards `U`, for the cards `S`. -/
def cleansIn (U S : Finset (Fin N)) : Submodule ℝ (Perm (Fin N) → ℝ) where
  carrier := {f | Clean U S f}
  zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => by simp⟩
  add_mem' {f h} hf hh := ⟨fun a ha b hb σ => by
      simp only [Pi.add_apply, hf.other a ha b hb, hh.other a ha b hb],
    fun i hi σ => by simp only [Pi.add_apply, sum_add_distrib, hf.mean i hi, hh.mean i hi]; ring⟩
  smul_mem' c f hf := ⟨fun a ha b hb σ => by
      simp only [Pi.smul_apply, hf.other a ha b hb],
    fun i hi σ => by simp only [Pi.smul_apply, ← smul_sum, hf.mean i hi, smul_neg]⟩

/-- Statistics that see of the cards `U` only the places of `S`. -/
def localsIn (U S : Finset (Fin N)) : Submodule ℝ (Perm (Fin N) → ℝ) where
  carrier := {f | ∀ a ∈ U \ S, ∀ b ∈ U \ S, ∀ σ, f (σ * swap a b) = f σ}
  zero_mem' := fun _ _ _ _ _ => rfl
  add_mem' hf hh := fun a ha b hb σ => by simp only [Pi.add_apply, hf a ha b hb, hh a ha b hb]
  smul_mem' c f hf := fun a ha b hb σ => by simp only [Pi.smul_apply, hf a ha b hb]

/-- `M` is closed under renaming the cards `U`. -/
def RenamesIn (U : Finset (Fin N)) (M : Submodule ℝ (Perm (Fin N) → ℝ)) : Prop :=
  ∀ f ∈ M, ∀ π : Perm (Fin N), (∀ c ∉ U, π c = c) → (fun σ => f (σ * π)) ∈ M

/-- The clean statistics of the cards `S`. -/
abbrev cleans (S : Finset (Fin N)) : Submodule ℝ (Perm (Fin N) → ℝ) := cleansIn univ S

/-- Statistics of the places of the cards `S`. -/
def locals (S : Finset (Fin N)) : Submodule ℝ (Perm (Fin N) → ℝ) where
  carrier := {f | ∀ a ∉ S, ∀ b ∉ S, ∀ σ, f (σ * swap a b) = f σ}
  zero_mem' := fun _ _ _ _ _ => rfl
  add_mem' hf hh := fun a ha b hb σ => by simp only [Pi.add_apply, hf a ha b hb, hh a ha b hb]
  smul_mem' c f hf := fun a ha b hb σ => by simp only [Pi.smul_apply, hf a ha b hb]

/-- `M` is closed under renaming the cards. -/
def Renames (M : Submodule ℝ (Perm (Fin N) → ℝ)) : Prop :=
  ∀ f ∈ M, ∀ π : Perm (Fin N), (fun σ => f (σ * π)) ∈ M

/-- Moving card `i` of `S` to the place of `c`, after exchanging `a` and `b`, is the same as
moving it to the place of `swap a b c`. -/
lemma place_swap {g : Perm (Fin N) → ℝ} (hg : g ∈ localsIn U S) {i a b c : Fin N} (hi : i ∈ S)
    (ha : a ∈ U \ S.erase i) (hb : b ∈ U \ S.erase i) (hc : c ∈ U \ S.erase i) (σ : Perm (Fin N)) :
    g (σ * swap a b * swap i c) = g (σ * swap i (swap a b c)) := by
  have out : ∀ {x}, x ∈ U \ S.erase i → x ≠ i → x ∈ U \ S := fun h n =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp h).1, fun m => (mem_sdiff.mp h).2 (mem_erase.mpr ⟨n, m⟩)⟩
  -- the case that `i` itself is exchanged
  have key : ∀ b ∈ U \ S, g (σ * swap i b * swap i c) = g (σ * swap i (swap i b c)) := by
    intro b hb
    have ib : b ≠ i := fun e => (mem_sdiff.mp hb).2 (e ▸ hi)
    by_cases ci : c = i
    · subst ci; rw [swap_self, swap_apply_left]; exact congrArg g (Equiv.ext fun _ => rfl)
    by_cases cb : c = b
    · subst cb; rw [mul_assoc, swap_mul_self, swap_apply_right, swap_self]; rfl
    rw [swap_apply_of_ne_of_ne ci cb, ← hg c (out hc ci) b hb (σ * swap i c), mul_assoc, mul_assoc]
    congr 2
    rw [Equiv.mul_swap_eq_swap_mul (swap i c), swap_apply_right,
      swap_apply_of_ne_of_ne ib (Ne.symm cb)]
  by_cases ai : a = i
  · subst ai
    by_cases ba : b = a
    · subst ba; rw [swap_self]; rfl
    · exact key b (out hb ba)
  by_cases bi : b = i
  · subst bi
    rw [swap_comm a b]; exact key a (out ha ai)
  rw [mul_assoc, Equiv.mul_swap_eq_swap_mul, ← mul_assoc, hg a (out ha ai) b (out hb bi),
    swap_apply_of_ne_of_ne (Ne.symm ai) (Ne.symm bi)]

/-- In a space closed under renaming the cards `U`, statistics of the cards `S` of `U` are sums of
clean ones. -/
theorem clean_span_in {M : Submodule ℝ (Perm (Fin N) → ℝ)} (hM : RenamesIn U M) (S : Finset (Fin N))
    (hS : S ⊆ U) : M ⊓ localsIn U S ≤ ⨆ T ∈ S.powerset, M ⊓ cleansIn U T := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro f hf
    set D : Submodule ℝ (Perm (Fin N) → ℝ) := ⨆ i ∈ S, M ⊓ localsIn U (S.erase i)
    have small : ∀ i ∈ S, M ⊓ localsIn U (S.erase i) ≤ D := fun i hi =>
      le_iSup₂_of_le (f := fun i (_ : i ∈ S) => M ⊓ localsIn U (S.erase i)) i hi le_rfl
    have hD : D ≤ M ⊓ localsIn U S := iSup₂_le fun i _ => inf_le_inf le_rfl fun g hg a ha b hb =>
      hg a (sdiff_subset_sdiff le_rfl (erase_subset _ _) ha) b
        (sdiff_subset_sdiff le_rfl (erase_subset _ _) hb)
    have hD' : D ≤ ⨆ T ∈ S.powerset, M ⊓ cleansIn U T := iSup₂_le fun i hi =>
      (ih _ (erase_ssubset hi) ((erase_subset _ _).trans hS)).trans (iSup₂_le fun T hT =>
        le_iSup₂_of_le (f := fun T (_ : T ∈ S.powerset) => M ⊓ cleansIn U T) T
          (mem_powerset.mpr ((mem_powerset.mp hT).trans (erase_subset _ _))) le_rfl)
    obtain ⟨d, hd, orth⟩ := exists_orth D f
    have hg : f - d ∈ M ⊓ localsIn U S := Submodule.sub_mem _ hf (hD hd)
    -- the rest is clean
    have clean : f - d ∈ cleansIn U S := by
      refine ⟨fun a ha b hb => hg.2 a ha b hb, fun i hi => ?_⟩
      set g := f - d
      set m : Perm (Fin N) → ℝ := fun σ => ∑ c ∈ U \ S.erase i, g (σ * swap i c)
      have hm : m ∈ M ⊓ localsIn U (S.erase i) := by
        refine ⟨?_, fun a ha b hb σ => ?_⟩
        · have : m = ∑ c ∈ U \ S.erase i, fun σ => g (σ * swap i c) := by
            funext σ; simp [m]
          rw [this]
          exact Submodule.sum_mem _ fun c hc => hM g hg.1 _ fun x hx =>
            swap_apply_of_ne_of_ne (fun e => hx (e ▸ hS hi)) fun e => hx (e ▸ (mem_sdiff.mp hc).1)
        · -- `c` and `swap a b c` contribute alike
          refine sum_bij (fun c _ => swap a b c) (fun c hc => ?_) (fun _ _ _ _ h =>
            (swap a b).injective h) (fun c hc => ⟨swap a b c, ?_, by simp⟩) fun c hc => ?_
          · rw [← map_swap ha hb]
            exact mem_map_of_mem _ hc
          · rw [← map_swap ha hb]
            exact mem_map_of_mem _ hc
          · exact place_swap hg.2 hi ha hb hc σ
      have perp : ∑ σ, g σ * m σ = 0 := orth m (small i hi hm)
      have zero : ∑ σ, m σ * m σ = 0 := by
        have e : ∀ c ∈ U \ S.erase i, ∑ σ, g (σ * swap i c) * m σ = 0 := by
          intro c hc
          rw [← perp, ← Equiv.sum_comp (Equiv.mulRight (swap i c)) fun σ => g σ * m σ]
          refine sum_congr rfl fun σ _ => ?_
          exact congrArg (g (σ * swap i c) * ·)
            (hm.2 i (mem_sdiff.mpr ⟨hS hi, notMem_erase i S⟩) c hc σ).symm
        calc ∑ σ, m σ * m σ = ∑ σ, ∑ c ∈ U \ S.erase i, g (σ * swap i c) * m σ :=
              sum_congr rfl fun σ _ => sum_mul _ _ _
          _ = 0 := by rw [sum_comm]; exact sum_eq_zero e
      intro σ
      have mz : m σ = 0 := mul_self_eq_zero.mp
        ((sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp zero σ (mem_univ σ))
      have set_eq : U \ S.erase i = insert i (U \ S) := by
        ext x
        by_cases e : x = i
        · subst e; simp [hS hi]
        · simp [e]
      simp only [m] at mz
      rw [set_eq, sum_insert (by simp [hi]), swap_self] at mz
      change g (σ * 1) + _ = 0 at mz
      rw [mul_one] at mz
      linarith
    have : f = d + (f - d) := by simp
    rw [this]
    exact Submodule.add_mem _ (hD' hd) (Submodule.mem_iSup_of_mem S
      (Submodule.mem_iSup_of_mem (mem_powerset_self S) ⟨hg.1, clean⟩))

/-- The same for all cards. -/
theorem clean_span {M : Submodule ℝ (Perm (Fin N) → ℝ)} (hM : Renames M) (S : Finset (Fin N)) :
    M ⊓ locals S ≤ ⨆ T ∈ S.powerset, M ⊓ cleans T :=
  le_trans (inf_le_inf le_rfl fun _ hf a ha b hb => hf a (mem_sdiff.mp ha).2 b (mem_sdiff.mp hb).2)
    (clean_span_in (fun f hf π _ => hM f hf π) S (subset_univ S))

end Shufflemath.HumanTime
