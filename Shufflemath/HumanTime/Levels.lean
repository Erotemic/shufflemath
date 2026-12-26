module

public import Shufflemath.HumanTime.Colours

@[expose] public section

/-!
# Rounds that are not symmetric

`Modes.lean` bounds powers of a symmetric operator that treats all cards alike.  A round with two different routes is not symmetric.
But any operator that treats all cards alike keeps the *level* of a statistic: `level k` is spanned by the clean statistics of `k` cards,
and different levels are orthogonal (`clean_orth`).  So each step shrinks what is left on level `k` by the norm of the operator there
(`hs_levels`), and the squares of an operator `T` can be read off any symmetric `B` with `‖T x‖ = ‖B x‖`.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ}

/-! ### Any inner product space -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : ι → Submodule ℝ E}

lemma parts (orth : OrthogonalFamily ℝ (fun i => D i) fun i => (D i).subtypeₗᵢ) (top : ⨆ i, D i = ⊤) (x : E) :
    ∑ i, (D i).starProjection x = x :=
  orth.sum_projection_of_mem_iSup x (top ▸ Submodule.mem_top)

lemma norm_parts (orth : OrthogonalFamily ℝ (fun i => D i) fun i => (D i).subtypeₗᵢ) {f : ι → E} (hf : ∀ i, f i ∈ D i) :
    ‖∑ i, f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  simpa using orth.norm_sum (fun i => ⟨f i, hf i⟩) univ

variable {T : Module.End ℝ E}

lemma pow_keep {V : Submodule ℝ E} (keep : ∀ x ∈ V, T x ∈ V) (n : ℕ) : ∀ x ∈ V, (T ^ n) x ∈ V := by
  induction n with
  | zero => exact fun x hx => hx
  | succ n ih => exact fun x hx => by rw [pow_succ', mul_apply_eq_comp]; exact keep _ (ih x hx)

lemma pow_shrinks {V : Submodule ℝ E} (keep : ∀ x ∈ V, T x ∈ V) {c : ℝ} (c0 : 0 ≤ c) (hc : ∀ x ∈ V, ‖T x‖ ^ 2 ≤ c * ‖x‖ ^ 2) (n : ℕ)
    {x : E} (hx : x ∈ V) : ‖(T ^ (n + 1)) x‖ ^ 2 ≤ c ^ n * ‖T x‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' T, mul_apply_eq_comp, pow_succ' c, mul_assoc]
    exact (hc _ (pow_keep keep _ x hx)).trans (mul_le_mul_of_nonneg_left ih c0)

/-- What powers of `T` leave of the vectors `e`, part by part. -/
theorem hs_levels (orth : OrthogonalFamily ℝ (fun i => D i) fun i => (D i).subtypeₗᵢ) (top : ⨆ i, D i = ⊤)
    (keep : ∀ i, ∀ x ∈ D i, T x ∈ D i) {c : ι → ℝ} (c0 : ∀ i, 0 ≤ c i) (hc : ∀ i, ∀ x ∈ D i, ‖T x‖ ^ 2 ≤ c i * ‖x‖ ^ 2)
    (e : κ → E) (n : ℕ) : ∑ y, ‖(T ^ (n + 1)) (e y)‖ ^ 2 ≤ ∑ i, c i ^ n * ∑ y, ‖T ((D i).starProjection (e y))‖ ^ 2 := by
  have mem : ∀ i x, (D i).starProjection x ∈ D i := fun i x => Submodule.starProjection_apply_mem _ x
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  conv_lhs => rw [← parts orth top (e y), map_sum]
  rw [norm_parts orth fun i => pow_keep (keep i) _ _ (mem i _)]
  exact sum_le_sum fun i _ => pow_shrinks (keep i) (c0 i) (hc i) n (mem i _)

lemma sum_parts (orth : OrthogonalFamily ℝ (fun i => D i) fun i => (D i).subtypeₗᵢ) (top : ⨆ i, D i = ⊤)
    (keep : ∀ i, ∀ x ∈ D i, T x ∈ D i) (e : κ → E) :
    ∑ i, ∑ y, ‖T ((D i).starProjection (e y))‖ ^ 2 = ∑ y, ‖T (e y)‖ ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_rhs => rw [← parts orth top (e y), map_sum]
  rw [norm_parts orth fun i => keep i _ (Submodule.starProjection_apply_mem _ _)]

variable {B : E →ₗ[ℝ] E} {V : Submodule ℝ E}

lemma eigen_restrict (keep : ∀ x ∈ V, B x ∈ V) (a : ℝ) :
    (Module.End.eigenspace (B.restrict keep) a).map V.subtype = Module.End.eigenspace B a ⊓ V := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_inf, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simpa using congrArg Subtype.val hy, y.2⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, hx⟩, Subtype.ext (by simpa using h), rfl⟩

/-- A symmetric operator is as large as its eigenvalues. -/
lemma sq_le_of_eigen (hB : B.IsSymmetric) (keep : ∀ x ∈ V, B x ∈ V) {c : ℝ}
    (hc : ∀ a, Module.End.eigenspace B a ⊓ V ≠ ⊥ → a ^ 2 ≤ c) : ∀ x ∈ V, ‖B x‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by
  intro x hx
  have hR := hB.restrict_invariant keep
  set b := hR.eigenvectorBasis rfl
  have small : ∀ i, hR.eigenvalues rfl i ^ 2 ≤ c := fun i => hc _ fun z => by
    have m : (b i : E) ∈ Module.End.eigenspace B (hR.eigenvalues rfl i) ⊓ V := by
      rw [← eigen_restrict keep]
      exact ⟨b i, Module.End.mem_eigenspace_iff.mpr (hR.apply_eigenvectorBasis rfl i), rfl⟩
    rw [z, Submodule.mem_bot] at m
    exact b.orthonormal.ne_zero i (Subtype.ext m)
  have e1 := b.sum_sq_norm_inner_right (⟨x, hx⟩ : V)
  have e2 := b.sum_sq_norm_inner_right (B.restrict keep ⟨x, hx⟩)
  change _ = ‖x‖ ^ 2 at e1
  change _ = ‖B x‖ ^ 2 at e2
  rw [← e1, ← e2, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← hR (b i), hR.apply_eigenvectorBasis, inner_smul_left, norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simpa using small i

/-- Squares of `B` on a part, by eigenvalues. -/
lemma sum_level (hB : B.IsSymmetric) (keep : ∀ x ∈ V, B x ∈ V) (e : OrthonormalBasis κ ℝ E) :
    ∃ s : Finset ℝ, ∑ y, ‖B (V.starProjection (e y))‖ ^ 2 =
      ∑ a ∈ s, a ^ 2 * Module.finrank ℝ (Module.End.eigenspace B a ⊓ V : Submodule ℝ E) := by
  have hR := hB.restrict_invariant keep
  set b := hR.eigenvectorBasis rfl
  refine ⟨univ.image (hR.eigenvalues rfl), ?_⟩
  have rank : ∀ a, Module.finrank ℝ (Module.End.eigenspace B a ⊓ V : Submodule ℝ E) =
      Module.finrank ℝ (Module.End.eigenspace (B.restrict keep) a) := fun a => by
    rw [← eigen_restrict keep]; exact (Submodule.equivMapOfInjective _ V.injective_subtype _).finrank_eq.symm
  simp only [rank]
  rw [← powers_eq hR 2, powers]
  have one : ∀ y, ‖B (V.starProjection (e y))‖ ^ 2 = ∑ i, inner ℝ (e y) (B (b i)) ^ 2 := fun y => by
    have h := b.sum_sq_norm_inner_right (B.restrict keep (V.orthogonalProjectionOnto (e y)))
    change _ = ‖B (V.starProjection (e y))‖ ^ 2 at h
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    rw [← hR (b i), Real.norm_eq_abs, sq_abs, real_inner_comm]
    have := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (B.restrict keep (b i)) (e y)
    exact congrArg (· ^ 2) this
  rw [sum_congr rfl fun y _ => one y, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h := e.sum_sq_norm_inner_right (B (b i))
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [h]
  have := congrArg (fun x : V => ‖x‖) (hR.apply_eigenvectorBasis rfl i)
  change ‖B (b i)‖ = _ at this
  rw [this, norm_smul, b.orthonormal.1 i]; simp

end Hilbert

/-! ### Levels -/

/-- `T` treats all cards alike. -/
def TreatsAlike (T : Module.End ℝ (Perm (Fin N) → ℝ)) : Prop :=
  ∀ f (π : Perm (Fin N)), T (fun σ => f (σ * π)) = fun σ => T f (σ * π)

lemma TreatsAlike.clean {T : Module.End ℝ (Perm (Fin N) → ℝ)} (h : TreatsAlike T) {S : Finset (Fin N)} {f : Perm (Fin N) → ℝ}
    (hf : Clean univ S f) : Clean univ S (T f) := by
  refine ⟨fun a ha b hb σ => ?_, fun i hi σ => ?_⟩
  · have := congrArg T (funext (hf.other a ha b hb))
    rw [h] at this; exact congrFun this σ
  · have e : ∑ c ∈ univ \ S, (fun σ => f (σ * swap i c)) = -f := by
      funext σ; simpa using hf.mean i hi σ
    have := congrFun (congrArg T e) σ
    rw [map_sum, map_neg, Finset.sum_apply] at this
    simp only [h f] at this
    exact this

/-- The span of the clean statistics of `k` cards, as vectors. -/
noncomputable def level (N k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Perm (Fin N))) :=
  ⨆ S ∈ (univ : Finset (Fin N)).powersetCard k, (cleans S).map vec.toLinearMap

lemma level_orth : OrthogonalFamily ℝ (fun k : Fin (N + 1) => level N k) fun k => (level N k).subtypeₗᵢ := by
  have lt : ∀ {k l : ℕ}, k < l → level N k ⟂ level N l := by
    intro k l kl
    simp only [level, Submodule.isOrtho_iSup_left, Submodule.isOrtho_iSup_right]
    intro S hS S' hS'
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨f, hf, rfl⟩ _ ⟨h, hh, rfl⟩
    have c := clean_orth hh (cleans_le le_rfl hf) (by rw [(mem_powersetCard.mp hS).2, (mem_powersetCard.mp hS').2]; exact kl)
    refine (inner_vec f h).trans (Eq.trans (sum_congr rfl fun _ _ => mul_comm _ _) c)
  refine OrthogonalFamily.of_pairwise fun k l kl => ?_
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne kl) with h | h
  · exact lt h
  · exact (lt h).symm

lemma cleans_level (S : Finset (Fin N)) : (cleans S).map vec.toLinearMap ≤ level N #S :=
  le_iSup₂_of_le (f := fun T (_ : T ∈ (univ : Finset (Fin N)).powersetCard #S) => (cleans T).map vec.toLinearMap) S
    (mem_powersetCard.mpr ⟨subset_univ _, rfl⟩) le_rfl

lemma level_top : ⨆ k : Fin (N + 1), level N k = ⊤ := by
  have span : (⊤ : Submodule ℝ (Perm (Fin N) → ℝ)) ≤ ⨆ S : Finset (Fin N), cleans S := fun f _ =>
    (clean_span (M := ⊤) (fun _ _ _ => Submodule.mem_top) (univ : Finset (Fin N))).trans
      (iSup₂_le fun S _ => inf_le_right.trans (le_iSup (fun S => cleans S) S))
      ⟨Submodule.mem_top, fun a ha => absurd (mem_univ a) ha⟩
  have m := Submodule.map_mono (f := vec.toLinearMap) span
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr vec.surjective, Submodule.map_iSup] at m
  refine eq_top_iff.mpr (m.trans (iSup_le fun S => (cleans_level S).trans ?_))
  have c : #S < N + 1 := Nat.lt_succ_of_le (by simpa using card_le_univ S)
  exact le_iSup (fun k : Fin (N + 1) => level N k) ⟨#S, c⟩

lemma TreatsAlike.keep {T : Module.End ℝ (Perm (Fin N) → ℝ)} (h : TreatsAlike T) (k : ℕ) : ∀ x ∈ level N k, onVec T x ∈ level N k := by
  suffices level N k ≤ (level N k).comap (onVec T) from this
  refine iSup₂_le fun S hS => ?_
  rintro _ ⟨f, hf, rfl⟩
  change onVec T (vec f) ∈ level N k
  rw [onVec_vec]
  exact (mem_powersetCard.mp hS).2 ▸ cleans_level S ⟨T f, h.clean hf, rfl⟩

/-- In a space closed under renaming, what lies on level `k` comes from clean statistics of `k` cards in it. -/
lemma level_span {M : Submodule ℝ (Perm (Fin N) → ℝ)} (hM : Renames M) (k : ℕ) : M.map vec.toLinearMap ⊓ level N k ≤
    ⨆ S ∈ (univ : Finset (Fin N)).powersetCard k, (M ⊓ cleans S).map vec.toLinearMap := by
  set A := ⨆ S ∈ (univ : Finset (Fin N)).powersetCard k, (M ⊓ cleans S).map vec.toLinearMap
  set R := ⨆ S ∈ (univ : Finset (Finset (Fin N))).filter (#· ≠ k), (cleans S).map vec.toLinearMap
  have hA : A ≤ level N k := iSup₂_mono fun S _ => Submodule.map_mono inf_le_right
  have hR : R ⟂ level N k := by
    simp only [R, Submodule.isOrtho_iSup_left]
    intro S hS
    refine Submodule.IsOrtho.mono_left (cleans_level S) ?_
    have ne := (mem_filter.mp hS).2
    by_cases kN : k < N + 1
    · have c : #S < N + 1 := Nat.lt_succ_of_le (by simpa using card_le_univ S)
      exact level_orth.isOrtho (i := ⟨#S, c⟩) (j := ⟨k, kN⟩) fun e => ne (congrArg Fin.val e)
    · have : level N k = ⊥ := by
        rw [level, powersetCard_eq_empty.mpr (by simpa using kN)]; simp
      rw [this]; exact Submodule.isOrtho_bot_right
  have all : M.map vec.toLinearMap ≤ A ⊔ R := by
    have span := Submodule.map_mono (f := vec.toLinearMap) (clean_span hM univ)
    rw [show M ⊓ locals univ = M from inf_eq_left.mpr fun f _ a ha => absurd (mem_univ a) ha] at span
    simp only [Submodule.map_iSup] at span
    refine span.trans (iSup₂_le fun S _ => ?_)
    by_cases h : #S = k
    · exact (le_iSup₂_of_le (f := fun S (_ : S ∈ (univ : Finset (Fin N)).powersetCard k) =>
        (M ⊓ cleans S).map vec.toLinearMap) S (mem_powersetCard.mpr ⟨subset_univ _, h⟩) le_rfl).trans le_sup_left
    · exact ((Submodule.map_mono inf_le_right).trans (le_iSup₂_of_le
        (f := fun S (_ : S ∈ (univ : Finset (Finset (Fin N))).filter (#· ≠ k)) => (cleans S).map vec.toLinearMap)
        S (mem_filter.mpr ⟨mem_univ _, h⟩) le_rfl)).trans le_sup_right
  rintro x ⟨hx, hk⟩
  obtain ⟨a, ha, r, hr, rfl⟩ := Submodule.mem_sup.mp (all hx)
  have : r ∈ level N k := by simpa using Submodule.sub_mem _ hk (hA ha)
  have z : r = 0 := inner_self_eq_zero.mp (Submodule.isOrtho_iff_inner_eq.mp hR r hr r this)
  rw [z, add_zero]; exact ha

/-! ### Square roots -/

lemma aeval_apply_eigen {E : Type*} [AddCommGroup E] [Module ℝ E] {G : Module.End ℝ E} {x : E} {a : ℝ} (h : G x = a • x)
    (P : Polynomial ℝ) : Polynomial.aeval G P x = P.eval a • x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ, add_smul]
  | monomial n c =>
    have : ∀ n, (G ^ n) x = a ^ n • x := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
    simp [Polynomial.aeval_monomial, this, smul_smul, mul_comm]

/-- An operator that treats all cards alike has a symmetric one of the same size at every statistic. -/
theorem exists_root {T T' : Module.End ℝ (Perm (Fin N) → ℝ)} (hT : TreatsAlike T) (hT' : TreatsAlike T')
    (adj : ∀ f g, ∑ σ, T f σ * g σ = ∑ σ, f σ * T' g σ) (const : T (fun _ => 1) = 0) :
    ∃ B, Fair B ∧ (∀ f, ∑ σ, B f σ ^ 2 = ∑ σ, T f σ ^ 2) ∧ ∀ f, B (B f) = T' (T f) := by
  classical
  let G := T' * T
  have Gs : ∀ f g, ∑ σ, G f σ * g σ = ∑ σ, T f σ * T g σ := fun f g => by
    rw [show ∑ σ, T f σ * T g σ = ∑ σ, T g σ * T f σ from sum_congr rfl fun _ _ => mul_comm _ _, adj]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hG : (onVec G).IsSymmetric := fun x y => by
    obtain ⟨f, rfl⟩ := vec.surjective x
    obtain ⟨g, rfl⟩ := vec.surjective y
    rw [onVec_vec, onVec_vec, inner_vec, inner_vec, Gs, ← sum_congr rfl fun σ _ => mul_comm (G g σ) (f σ), Gs]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  set b := hG.eigenvectorBasis rfl
  set ev := hG.eigenvalues rfl
  let P : Polynomial ℝ := Lagrange.interpolate (univ.image ev) id fun a => Real.sqrt a
  have hP : ∀ i, P.eval (ev i) = Real.sqrt (ev i) := fun i =>
    Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) (mem_image_of_mem _ (mem_univ i))
  let B := Polynomial.aeval G P
  have onB : onVec B = Polynomial.aeval (onVec G) P := by
    have : ∀ Q : Polynomial ℝ, onVec (Polynomial.aeval G Q) = Polynomial.aeval (onVec G) Q := fun Q => by
      ext1 x
      obtain ⟨f, rfl⟩ := vec.surjective x
      rw [onVec_vec]
      induction Q using Polynomial.induction_on' with
      | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
      | monomial n c =>
        simp only [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul, onVec_pow]
    exact this P
  have Bb : ∀ i, onVec B (b i) = Real.sqrt (ev i) • b i := fun i => by
    rw [onB, aeval_apply_eigen (hG.apply_eigenvectorBasis rfl i), ← hP]; rfl
  have ev0 : ∀ i, 0 ≤ ev i := fun i => by
    obtain ⟨f, hf⟩ := vec.surjective (b i)
    have e : inner ℝ (onVec G (b i)) (b i) = ev i := by
      rw [hG.apply_eigenvectorBasis, inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; simp [ev]
    rw [← e, ← hf, onVec_vec, inner_vec, Gs]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  have Bs : (onVec B).IsSymmetric := by
    rw [onB]
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add]; exact hP.add hQ
    | monomial n c =>
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
      exact LinearMap.IsSymmetric.smul (conj_trivial c) (hG.pow n)
  have sq : onVec B * onVec B = onVec G := b.toBasis.ext fun i => by
    rw [b.coe_toBasis, mul_apply_eq_comp, Bb, map_smul, Bb, smul_smul, Real.mul_self_sqrt (ev0 i)]
    exact (hG.apply_eigenvectorBasis rfl i).symm
  have size : ∀ f, ∑ σ, B f σ ^ 2 = ∑ σ, T f σ ^ 2 := fun f => by
    have e := Bs (onVec B (vec f)) (vec f)
    rw [← mul_apply_eq_comp, sq, onVec_vec, onVec_vec, inner_vec, inner_vec, Gs] at e
    simp only [pow_two]; exact e.symm
  have Gr : ∀ f (π : Perm (Fin N)), G (fun σ => f (σ * π)) = fun σ => G f (σ * π) := fun f π =>
    (congrArg T' (hT f π)).trans (hT' _ π)
  refine ⟨B, ⟨fun f g => ?_, fun f π => ?_, ?_⟩, size, fun f => vec.injective (by
    rw [← onVec_vec, ← onVec_vec, ← mul_apply_eq_comp, sq, onVec_vec]; rfl)⟩
  · have := Bs (vec f) (vec g)
    rwa [onVec_vec, onVec_vec, inner_vec, inner_vec] at this
  · change Polynomial.aeval G P _ = fun σ => Polynomial.aeval G P f (σ * π)
    generalize P = Q
    induction Q using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]; rfl
    | monomial n c =>
      have : ∀ n, (G ^ n) (fun σ => f (σ * π)) = fun σ => (G ^ n) f (σ * π) := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, Gr]; rfl
      simp only [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, this]; rfl
  · have z := size fun _ => 1
    rw [const] at z
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at z
    funext σ
    exact pow_eq_zero_iff two_ne_zero |>.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp z σ (mem_univ σ))

/-! ### Powers of a round -/

/-- Sum of the squares of an operator. -/
noncomputable def squares (T : Module.End ℝ (Perm (Fin N) → ℝ)) : ℝ :=
  ∑ y, ‖onVec T (EuclideanSpace.basisFun (Perm (Fin N)) ℝ y)‖ ^ 2

lemma onVec_pow' (T : Module.End ℝ (Perm (Fin N) → ℝ)) (n : ℕ) : onVec (T ^ n) = onVec T ^ n := by
  ext1 x
  obtain ⟨f, rfl⟩ := vec.surjective x
  rw [onVec_pow, onVec_vec]

/-- **Powers of an operator that treats all cards alike**, from the eigenvalues of a symmetric one of the same size. -/
theorem squares_pow_le {T B : Module.End ℝ (Perm (Fin N) → ℝ)} (hT : TreatsAlike T) (h : Fair B)
    (same : ∀ f, ∑ σ, B f σ ^ 2 = ∑ σ, T f σ ^ 2) {t c : ℕ → ℝ} {cH tN : ℝ} (K R : ℕ)
    (hc : ∀ k, 0 ≤ c k) (hH : 0 ≤ cH)
    (tr : ∀ S : Finset (Fin N), #S ∈ Icc 1 K → ∀ s : Finset ℝ, ∑ a ∈ s, a ^ 2 *
      Module.finrank ℝ (Module.End.eigenspace B a ⊓ cleans S : Submodule ℝ _) ≤ t #S) (trN : TraceLe B univ tN)
    (low : ∀ a, ∀ S : Finset (Fin N), #S ∈ Icc 1 K → Module.End.eigenspace B a ⊓ cleans S ≠ ⊥ → a ^ 2 ≤ c #S)
    (high : ∀ a, ∀ S : Finset (Fin N), K < #S → Module.End.eigenspace B a ⊓ cleans S ≠ ⊥ → a ^ 2 ≤ cH) :
    squares (T ^ (R + 1)) ≤ ∑ k ∈ Icc 1 K, N.choose k * (c k ^ R * t k) + cH ^ R * tN := by
  classical
  have hs := h.symmetric
  have norms : ∀ x, ‖onVec T x‖ = ‖onVec B x‖ := fun x => by
    obtain ⟨f, rfl⟩ := vec.surjective x
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [onVec_vec, onVec_vec, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_vec, inner_vec]
    simpa only [pow_two] using (same f).symm
  let M : ℝ → Submodule ℝ (Perm (Fin N) → ℝ) := fun a => Module.End.eigenspace B a
  have cut : ∀ a k, Module.End.eigenspace (onVec B) a ⊓ level N k ≤
      ⨆ S ∈ (univ : Finset (Fin N)).powersetCard k, (M a ⊓ cleans S).map vec.toLinearMap := fun a k => by
    rw [eigen_map]; exact level_span (h.renames a) k
  have some_clean : ∀ a k, Module.End.eigenspace (onVec B) a ⊓ level N k ≠ ⊥ →
      ∃ S : Finset (Fin N), #S = k ∧ M a ⊓ cleans S ≠ ⊥ := by
    intro a k ne
    by_contra none
    push Not at none
    refine ne (eq_bot_iff.mpr ((cut a k).trans (iSup₂_le fun S hS => ?_)))
    rw [none S (mem_powersetCard.mp hS).2, Submodule.map_bot]
  -- the size on each level
  let d : ℕ → ℝ := fun k => if k ∈ Icc 1 K then c k else if k = 0 then 0 else cH
  have d0 : ∀ k, 0 ≤ d k := fun k => by simp only [d]; split_ifs <;> first | exact hc k | exact le_rfl | exact hH
  have step : ∀ k : Fin (N + 1), ∀ x ∈ level N k, ‖onVec T x‖ ^ 2 ≤ d k * ‖x‖ ^ 2 := by
    intro k x hx
    rw [norms]
    refine sq_le_of_eigen hs (TreatsAlike.keep h.rename k) (fun a ne => ?_) x hx
    obtain ⟨S, hS, ne⟩ := some_clean a k ne
    simp only [d]
    split_ifs with h1 h0
    · rw [← hS]; exact low a S (hS ▸ h1) ne
    · by_contra a0
      have : a ≠ 0 := fun e => a0 (by rw [e]; simp)
      rw [h0] at hS
      exact ne (by rw [card_eq_zero.mp hS]; exact h.no_card this)
    · exact high a S (by rw [mem_Icc] at h1; omega) ne
  set e := EuclideanSpace.basisFun (Perm (Fin N)) ℝ
  let H : ℕ → ℝ := fun k => ∑ y, ‖onVec T ((level N k).starProjection (e y))‖ ^ 2
  have H0 : ∀ k, 0 ≤ H k := fun k => sum_nonneg fun _ _ => sq_nonneg _
  have Hsum : ∑ k : Fin (N + 1), H k ≤ tN := by
    rw [sum_parts level_orth level_top (fun k => hT.keep k) e, sum_congr rfl fun y _ => by rw [norms]]
    have p := sum_norm_pow hs e 1
    rw [pow_one, powers_eq] at p
    rw [p]
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) (trN.all (univ.image (hs.eigenvalues rfl)))
    rw [eigen_map, mul_one, (vec.submoduleMap (Module.End.eigenspace B a)).finrank_eq.symm]
  have Hlow : ∀ k ∈ Icc 1 K, H k ≤ N.choose k * t k := by
    intro k hk
    obtain ⟨s, hs'⟩ := sum_level hs (V := level N k) (TreatsAlike.keep h.rename k) e
    have : H k = _ := (sum_congr rfl fun y _ => by rw [norms]).trans hs'
    rw [this]
    have dim : ∀ a, (Module.finrank ℝ (Module.End.eigenspace (onVec B) a ⊓ level N k : Submodule ℝ _) : ℝ) ≤
        ∑ S ∈ (univ : Finset (Fin N)).powersetCard k, (Module.finrank ℝ (M a ⊓ cleans S : Submodule ℝ _) : ℝ) := by
      intro a
      have b := (Submodule.finrank_mono (cut a k)).trans (finrank_biSup_le _ _)
      have b := (Nat.cast_le (α := ℝ)).mpr b
      rw [Nat.cast_sum] at b
      exact b.trans (le_of_eq (sum_congr rfl fun S _ => by
        rw [(vec.submoduleMap (M a ⊓ cleans S)).finrank_eq.symm]))
    refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (dim a) (sq_nonneg a)).trans ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum fun S hS => ?_ : _ ≤ ∑ S ∈ (univ : Finset (Fin N)).powersetCard k, t k).trans (le_of_eq ?_)
    · have := (mem_powersetCard.mp hS).2
      exact (tr S (this ▸ hk) s).trans_eq (by rw [this])
    · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have main := hs_levels level_orth level_top (fun k => hT.keep k) (c := fun k => d k) (fun k => d0 k) step e R
  rw [squares, onVec_pow']
  refine main.trans ?_
  change ∑ k : Fin (N + 1), d k ^ R * H k ≤ _
  have zero : H 0 = 0 := by
    refine sum_eq_zero fun y _ => le_antisymm ((step 0 _ (Submodule.starProjection_apply_mem _ (e y))).trans (le_of_eq ?_)) (sq_nonneg _)
    simp [d]
  rw [Fin.sum_univ_eq_sum_range fun k => d k ^ R * H k, ← sum_filter_add_sum_filter_not _ (· ∈ Icc 1 K)]
  rw [Fin.sum_univ_eq_sum_range H] at Hsum
  refine add_le_add ?_ ?_
  · rw [← sum_subset (s₁ := (range (N + 1)).filter (· ∈ Icc 1 K)) (fun k hk => (mem_filter.mp hk).2) fun k hk hk' => by
      have : N < k := by
        by_contra l; exact hk' (mem_filter.mpr ⟨mem_range.mpr (by omega), hk⟩)
      rw [Nat.choose_eq_zero_of_lt this]; simp]
    refine sum_le_sum fun k hk => ?_
    have hk := (mem_filter.mp hk).2
    simp only [d, ite_eq_left hk]
    refine (mul_le_mul_of_nonneg_left (Hlow k hk) (pow_nonneg (hc k) R)).trans (le_of_eq (by ring))
  · refine le_trans (sum_le_sum fun k hk => ?_ : _ ≤ ∑ k ∈ (range (N + 1)).filter (· ∉ Icc 1 K), cH ^ R * H k) ?_
    · have hk := (mem_filter.mp hk).2
      by_cases k0 : k = 0
      · subst k0; rw [zero]; simp
      · simp only [d, ite_eq_right hk, ite_eq_right k0]; exact le_rfl
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => H0 k).trans Hsum)
        (pow_nonneg hH R)

/-! ### Distance from uniform -/

lemma squares_eq (U : Module.End ℝ (Perm (Fin N) → ℝ)) :
    squares U = ∑ τ, ∑ x, U (Pi.single τ 1) x ^ 2 := by
  refine sum_congr rfl fun τ _ => ?_
  rw [EuclideanSpace.basisFun_apply]
  change ‖onVec U (vec (Pi.single τ 1))‖ ^ 2 = _
  rw [onVec_vec, ← real_inner_self_eq_norm_sq, inner_vec]
  exact sum_congr rfl fun x _ => (sq _).symm

lemma entry {U U' : Module.End ℝ (Perm (Fin N) → ℝ)} (adj : ∀ f g, ∑ σ, U f σ * g σ = ∑ σ, f σ * U' g σ)
    (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : U f σ = ∑ x, f x * U' (Pi.single σ 1) x := by
  rw [← adj]; simp [Pi.single_apply]

lemma squares_adj {U U' : Module.End ℝ (Perm (Fin N) → ℝ)} (adj : ∀ f g, ∑ σ, U f σ * g σ = ∑ σ, f σ * U' g σ) :
    squares U' = squares U := by
  rw [squares_eq, squares_eq, sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun τ _ => congrArg (· ^ 2) ?_
  rw [entry adj]; simp [Pi.single_apply]

/-- Distance from uniform after an operator that treats all cards alike. -/
theorem abs_le_squares {U U' : Module.End ℝ (Perm (Fin N) → ℝ)} (hU' : TreatsAlike U')
    (adj : ∀ f g, ∑ σ, U f σ * g σ = ∑ σ, f σ * U' g σ) (const : U (fun _ => 1) = 0) {f : Perm (Fin N) → ℝ} {w : ℝ}
    (hf : Within w f) (σ : Perm (Fin N)) : |U f σ| ≤ w * (Real.sqrt (squares U) / 2) := by
  classical
  obtain ⟨lo, hlo⟩ := hf
  have w0 : 0 ≤ w := by linarith [hlo σ]
  set g : Perm (Fin N) → ℝ := fun x => f x - (lo + w / 2)
  have hg : ∀ x, g x ^ 2 ≤ (w / 2) ^ 2 := fun x => sq_le_sq.mpr (by
    have := hlo x
    rw [abs_of_nonneg (by linarith : 0 ≤ w / 2)]
    exact abs_le.mpr ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩)
  have fg : U f = U g := by
    have e : f = g + (lo + w / 2) • fun _ => (1 : ℝ) := by funext x; simp [g]
    conv_lhs => rw [e, map_add, map_smul, const, smul_zero, add_zero]
  -- all rows have the same norm
  have rows : ∀ τ, ∑ x, U' (Pi.single τ 1) x ^ 2 = ∑ x, U' (Pi.single σ 1) x ^ 2 := by
    intro τ
    have e : (Pi.single σ 1 : Perm (Fin N) → ℝ) = fun x => (Pi.single τ 1 : Perm (Fin N) → ℝ) (x * (σ⁻¹ * τ)) := by
      funext x
      simp only [Pi.single_apply]
      refine if_congr ⟨fun h => by rw [h]; group, fun h => ?_⟩ rfl rfl
      have := congrArg (· * (σ⁻¹ * τ)⁻¹) h
      simpa [mul_assoc] using this
    rw [e, hU']
    exact (Equiv.sum_comp (Equiv.mulRight (σ⁻¹ * τ)) fun x => U' (Pi.single τ 1) x ^ 2).symm
  have card : (Fintype.card (Perm (Fin N)) : ℝ) * ∑ x, U' (Pi.single σ 1) x ^ 2 = squares U := by
    rw [← squares_adj adj, squares_eq, sum_congr rfl fun τ _ => rows τ, sum_const, card_univ, nsmul_eq_mul]
  have cs := sum_mul_sq_le_sq_mul_sq univ g (U' (Pi.single σ 1))
  have size : ∑ x, g x ^ 2 ≤ Fintype.card (Perm (Fin N)) * (w / 2) ^ 2 := by
    refine (sum_le_sum fun x _ => hg x).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have p0 : 0 ≤ squares U := sum_nonneg fun _ _ => sq_nonneg _
  rw [fg, entry adj]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ _ := cs
    _ ≤ (Fintype.card (Perm (Fin N)) * (w / 2) ^ 2) * ∑ x, U' (Pi.single σ 1) x ^ 2 :=
        mul_le_mul_of_nonneg_right size (sum_nonneg fun _ _ => sq_nonneg _)
    _ = squares U * (w / 2) ^ 2 := by rw [← card]; ring
    _ = _ := by rw [mul_pow w, div_pow _ (2 : ℝ), div_pow _ (2 : ℝ), Real.sq_sqrt p0]; ring

lemma adj_pow {T T' : Module.End ℝ (Perm (Fin N) → ℝ)} (adj : ∀ f g, ∑ σ, T f σ * g σ = ∑ σ, f σ * T' g σ) (n : ℕ)
    (f g : Perm (Fin N) → ℝ) : ∑ σ, (T ^ n) f σ * g σ = ∑ σ, f σ * (T' ^ n) g σ := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, adj, ih]

lemma TreatsAlike.pow {T : Module.End ℝ (Perm (Fin N) → ℝ)} (h : TreatsAlike T) (n : ℕ) : TreatsAlike (T ^ n) := fun f π => by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, h]; rfl

/-! ### Traces on clean statistics -/

/-- All clean statistics of `S` in a space closed under renaming have copies in `J`, nearly orthogonal ones. -/
theorem all_copies_dim {M : Submodule ℝ (Perm (Fin N) → ℝ)} (hM : Renames M) {S J : Finset (Fin N)} (hJ : #S ≤ #J) :
    (Module.finrank ℝ (M ⊓ cleans S : Submodule ℝ _) : ℝ) * (#J).choose #S ≤
      Module.finrank ℝ (M ⊓ locals J : Submodule ℝ _) * overlap N #J #S := by
  classical
  set D := (M ⊓ cleans S).map vec.toLinearMap
  let b := stdOrthonormalBasis ℝ D
  have dD : Module.finrank ℝ (M ⊓ cleans S : Submodule ℝ _) = Module.finrank ℝ D :=
    (vec.submoduleMap (M ⊓ cleans S)).finrank_eq
  have gs : ∀ i, ∃ g ∈ M ⊓ cleans S, vec g = (b i : EuclideanSpace ℝ (Perm (Fin N))) := fun i => (b i).2
  choose g hg vg using gs
  have on : ∀ i j, ∑ σ, g i σ * g j σ = if i = j then 1 else 0 := fun i j => by
    rw [← inner_vec, vg, vg, ← Submodule.coe_inner]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have pick : ∀ T : J.powersetCard #S, ∃ π : Perm (Fin N), S.map π.toEmbedding = T.1 := fun T => by
    obtain ⟨π, -, h⟩ := exists_rename (subset_univ S) (subset_univ T.1) (mem_powersetCard.mp T.2).2.symm
    exact ⟨π, h⟩
  choose π image using pick
  let v : Fin (Module.finrank ℝ D) × J.powersetCard #S → Perm (Fin N) → ℝ := fun x σ => g x.1 (σ * π x.2)
  have cl : ∀ x, Clean univ x.2.1 (v x) := fun x => by
    have := (hg x.1).2.rename (π x.2) (map_univ_equiv _)
    rwa [image] at this
  have onT : ∀ i j T, ∑ σ, v (i, T) σ * v (j, T) σ = if i = j then 1 else 0 := fun i j T =>
    (Equiv.sum_comp (Equiv.mulRight (π T)) fun σ => g i σ * g j σ).trans (on i j)
  have mem : ∀ x, v x ∈ M ⊓ locals J := fun x =>
    ⟨hM _ (hg x.1).1 _, cleans_le (mem_powersetCard.mp x.2.2).1 (cl x)⟩
  have rank := rank_bound' (M ⊓ locals J) v mem fun x => (onT x.1 x.1 x.2).trans (ite_eq_left rfl)
  have fact : (0 : ℝ) < Fintype.card (Perm (Fin N)) := by exact_mod_cast Fintype.card_pos
  have near : ∀ x : Fin (Module.finrank ℝ D) × J.powersetCard #S, ∀ T' : J.powersetCard #S,
      ∑ j, (∑ σ, v x σ * v (j, T') σ) ^ 2 ≤ 1 / ((N - #S).choose #(T'.1 \ x.2.1) : ℝ) ^ 2 := by
    intro x T'
    set c : Fin (Module.finrank ℝ D) → ℝ := fun j => ∑ σ, v x σ * v (j, T') σ
    set X := ∑ j, c j ^ 2
    have X0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
    rcases X0.eq_or_lt with z | pos
    · rw [← z]; positivity
    set h : Perm (Fin N) → ℝ := (Real.sqrt X)⁻¹ • ∑ j, c j • v (j, T')
    have hh : Clean univ T'.1 h := (cleans T'.1).smul_mem _ (Submodule.sum_mem _ fun j _ => (cleans T'.1).smul_mem _ (cl (j, T')))
    have r0 := Real.sqrt_pos.mpr pos
    have cross : ∑ σ, v x σ * h σ = Real.sqrt X := by
      have : ∑ σ, v x σ * h σ = (Real.sqrt X)⁻¹ * ∑ j, c j * ∑ σ, v x σ * v (j, T') σ := by
        simp only [h, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sum]
        rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [this, show ∑ j, c j * ∑ σ, v x σ * v (j, T') σ = X from sum_congr rfl fun j _ => (sq _).symm]
      rw [inv_mul_eq_div, Real.div_sqrt]
    have self : ∑ σ, h σ * h σ = 1 := by
      have : ∑ σ, h σ * h σ = (Real.sqrt X)⁻¹ ^ 2 * ∑ i, ∑ j, c i * c j * ∑ σ, v (i, T') σ * v (j, T') σ := by
        simp only [h, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sum, sum_mul]
        rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [this]
      simp only [onT, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_eq_left]
      rw [inv_pow, Real.sq_sqrt X0, show ∑ i, c i * c i = X from sum_congr rfl fun j _ => (sq _).symm]
      exact inv_mul_cancel₀ pos.ne'
    have s1 := (mem_powersetCard.mp x.2.2).2
    have s2 := (mem_powersetCard.mp T'.2).2
    have small : #(T'.1 \ x.2.1) + #S ≤ #(univ : Finset (Fin N)) := by
      have := card_union_of_disjoint (sdiff_disjoint : Disjoint (T'.1 \ x.2.1) x.2.1)
      rw [s1] at this
      exact this.symm.trans_le (card_le_card (subset_univ _))
    have cc := clean_corr (B := 1 / Fintype.card (Perm (Fin N))) _ small (cl x) hh (subset_univ _) (subset_univ _) s1 s2 rfl
      (by rw [corr, avg]; exact (congrArg (· / _) ((onT x.1 x.1 x.2).trans (ite_eq_left rfl))).le)
      (by rw [corr, avg]; exact (congrArg (· / _) self).le)
    rw [corr, avg, cross, abs_div, abs_of_pos fact, div_mul_eq_mul_div, div_le_div_iff_of_pos_right fact,
      abs_of_pos r0, card_univ, Fintype.card_fin] at cc
    have cpos : (0 : ℝ) < (N - #S).choose #(T'.1 \ x.2.1) := by
      rw [card_univ, Fintype.card_fin] at small
      exact_mod_cast Nat.choose_pos (by omega)
    have := pow_le_pow_left₀ r0.le ((le_div_iff₀ cpos).mpr cc) 2
    rwa [Real.sq_sqrt X0, div_pow, one_pow] at this
  have row : ∀ x, ∑ y, (∑ σ, v x σ * v y σ) ^ 2 ≤ overlap N #J #S := fun x => by
    rw [Fintype.sum_prod_type_right]
    have h := mem_powersetCard.mp x.2.2
    exact (sum_le_sum fun T' _ => near x T').trans (sum_far h.1 h.2).le
  have total := sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin (Module.finrank ℝ D) × J.powersetCard #S))) => row x
  rw [sum_const, card_univ, nsmul_eq_mul] at total
  have card : (Fintype.card (Fin (Module.finrank ℝ D) × J.powersetCard #S) : ℝ) =
      Module.finrank ℝ (M ⊓ cleans S : Submodule ℝ _) * (#J).choose #S := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, card_powersetCard, dD]; push_cast; rfl
  rw [card] at rank total
  have ov : 0 ≤ overlap N #J #S := sum_nonneg fun _ _ => by positivity
  have := rank.trans (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _))
  set Y := (Module.finrank ℝ (M ⊓ cleans S : Submodule ℝ _) : ℝ) * (#J).choose #S
  have Y0 : 0 ≤ Y := by positivity
  rcases Y0.eq_or_lt with z | pos
  · rw [← z]; positivity
  · exact le_of_mul_le_mul_left (by linarith) pos

/-- The trace on the clean statistics of few cards, from the trace on many. -/
theorem Fair.trace_low {B : Module.End ℝ (Perm (Fin N) → ℝ)} (h : Fair B) {t : ℝ} {S J : Finset (Fin N)} (hJ : #S ≤ #J)
    (tr : TraceLe B J t) (s : Finset ℝ) : (∑ a ∈ s, a ^ 2 *
      Module.finrank ℝ (Module.End.eigenspace B a ⊓ cleans S : Submodule ℝ _)) * (#J).choose #S ≤ t * overlap N #J #S := by
  have ov : 0 ≤ overlap N #J #S := sum_nonneg fun _ _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tr s) ov)
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (all_copies_dim (h.renames a) hJ) (sq_nonneg a)

end Shufflemath.HumanTime
