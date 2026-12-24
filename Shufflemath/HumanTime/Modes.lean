module

public import Shufflemath.HumanTime.Copies

@[expose] public section

/-!
# Mixing of a symmetric operator that does not care about the names of the cards

`B` is a symmetric operator on statistics that commutes with renaming cards and kills
constants: a shuffle minus the uniform one.  `modes_le` bounds the sum of all
`a ^ (2 (R + 1))` over the eigenvalues `a` of `B`, and `far_le` the distance of `R + 1` steps
from uniform, given only the traces of `B ^ 2` on the statistics of `J` cards.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ}

/-! ### Traces -/

section Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B : E →ₗ[ℝ] E}

/-- Eigenvalues inside a space `L`, squared and with multiplicity, add up to at most the
squared norms of `B` on an orthonormal basis of `L`. -/
lemma sum_sq_eigen_le (hB : B.IsSymmetric) {κ : Type*} [Fintype κ] (e : κ → E) (L : Submodule ℝ E)
    (basis : ∀ x ∈ L, ‖x‖ ^ 2 = ∑ y, inner ℝ (e y) x ^ 2) (s : Finset ℝ) :
    ∑ a ∈ s, a ^ 2 * Module.finrank ℝ (Module.End.eigenspace B a ⊓ L : Submodule ℝ E) ≤
      ∑ y, ‖B (e y)‖ ^ 2 := by
  let W : ℝ → Submodule ℝ E := fun a => Module.End.eigenspace B a ⊓ L
  let u : (a : ℝ) → Fin (Module.finrank ℝ (W a)) → W a := fun a => stdOrthonormalBasis ℝ (W a)
  have fam : OrthogonalFamily ℝ (fun a => W a) fun a => (W a).subtypeₗᵢ := fun a b ab x y =>
    hB.orthogonalFamily_eigenspaces ab ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
  have on := fam.orthonormal_sigma_orthonormal (v_family := u) fun a =>
    (stdOrthonormalBasis ℝ (W a)).orthonormal
  let v : (Σ a, Fin (Module.finrank ℝ (W a))) → E := fun p => (u p.1 p.2 : E)
  have on' : Orthonormal ℝ v := on
  have ev : ∀ p, B (v p) = p.1 • v p := fun p => Module.End.mem_eigenspace_iff.mp (u p.1 p.2).2.1
  have one : ∀ p, p.1 ^ 2 = ∑ y, inner ℝ (v p) (B (e y)) ^ 2 := by
    intro p
    have h := basis (p.1 • v p) (L.smul_mem _ (u p.1 p.2).2.2)
    rw [norm_smul, on'.1 p, mul_one, Real.norm_eq_abs, sq_abs, ← ev] at h
    rw [h]
    exact sum_congr rfl fun y _ => by rw [← hB (e y) (v p), real_inner_comm]
  let I : Finset (Σ a, Fin (Module.finrank ℝ (W a))) := s.sigma fun _ => univ
  calc _ = ∑ p ∈ I, p.1 ^ 2 := by
        rw [sum_sigma]
        refine sum_congr rfl fun a _ => ?_
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_comm _ _
    _ = ∑ y, ∑ p ∈ I, inner ℝ (v p) (B (e y)) ^ 2 := by
        rw [sum_comm]; exact sum_congr rfl fun p _ => one p
    _ ≤ _ := sum_le_sum fun y _ => by
        simpa only [Real.norm_eq_abs, sq_abs] using on'.sum_inner_products_le (B (e y))

/-- Powers of eigenvalues, with multiplicity. -/
noncomputable def powers (hB : B.IsSymmetric) (m : ℕ) : ℝ :=
  ∑ i, hB.eigenvalues rfl i ^ m

lemma powers_eq (hB : B.IsSymmetric) (m : ℕ) : powers hB m =
    ∑ a ∈ univ.image (hB.eigenvalues rfl), a ^ m * Module.finrank ℝ (Module.End.eigenspace B a) := by
  rw [powers, ← sum_fiberwise_of_maps_to (g := hB.eigenvalues rfl)
    fun i _ => mem_image_of_mem _ (mem_univ i)]
  refine sum_congr rfl fun a _ => ?_
  have c := hB.card_filter_eigenvalues_eq rfl a
  change #(univ.filter fun i => hB.eigenvalues rfl i = a) = _ at c
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], sum_const, c, nsmul_eq_mul, mul_comm]

/-- The squared norms of `B ^ n` on any orthonormal basis. -/
lemma sum_norm_pow (hB : B.IsSymmetric) {κ : Type*} [Fintype κ] (d : OrthonormalBasis κ ℝ E)
    (n : ℕ) : ∑ y, ‖(B ^ n) (d y)‖ ^ 2 = powers hB (2 * n) := by
  set b := hB.eigenvectorBasis rfl
  have ev : ∀ i, (B ^ n) (b i) = (hB.eigenvalues rfl i) ^ n • b i := by
    intro i
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hB.apply_eigenvectorBasis, smul_smul,
        pow_succ]
      rfl
  calc _ = ∑ y, ∑ i, inner ℝ (b i) ((B ^ n) (d y)) ^ 2 := sum_congr rfl fun y _ => by
        rw [← b.sum_sq_norm_inner_right]; simp only [Real.norm_eq_abs, sq_abs]
    _ = ∑ i, ∑ y, inner ℝ (d y) ((B ^ n) (b i)) ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
        rw [← hB.pow n (b i) (d y), real_inner_comm]
    _ = _ := sum_congr rfl fun i _ => by
        have := d.sum_sq_norm_inner_right ((B ^ n) (b i))
        simp only [Real.norm_eq_abs, sq_abs] at this
        rw [this, ev, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs, ← pow_mul,
          mul_comm]

end Trace

/-! ### Operators on statistics -/

/-- `B` treats all cards alike, is symmetric, and kills constants. -/
structure Fair (B : Module.End ℝ (Perm (Fin N) → ℝ)) : Prop where
  symm : ∀ f g, ∑ σ, B f σ * g σ = ∑ σ, f σ * B g σ
  rename : ∀ f (π : Perm (Fin N)), B (fun σ => f (σ * π)) = fun σ => B f (σ * π)
  const : B (fun _ => 1) = 0

/-- Functions as vectors. -/
noncomputable def vec {α : Type*} [Fintype α] : (α → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ α :=
  (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm

lemma inner_vec {α : Type*} [Fintype α] (f g : α → ℝ) : inner ℝ (vec f) (vec g) = ∑ x, f x * g x := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl

variable {B : Module.End ℝ (Perm (Fin N) → ℝ)}

/-- `B` on vectors. -/
noncomputable def onVec (B : Module.End ℝ (Perm (Fin N) → ℝ)) :
    Module.End ℝ (EuclideanSpace ℝ (Perm (Fin N))) := vec.toLinearMap ∘ₗ B ∘ₗ vec.symm.toLinearMap

lemma onVec_vec (f : Perm (Fin N) → ℝ) : onVec B (vec f) = vec (B f) := by
  simp [onVec]

lemma onVec_pow (n : ℕ) (f : Perm (Fin N) → ℝ) : (onVec B ^ n) (vec f) = vec ((B ^ n) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, onVec_vec]

lemma Fair.symmetric (h : Fair B) : (onVec B).IsSymmetric := by
  intro x y
  obtain ⟨f, rfl⟩ := vec.surjective x
  obtain ⟨g, rfl⟩ := vec.surjective y
  rw [onVec_vec, onVec_vec, inner_vec, inner_vec, h.symm]

lemma eigen_map (a : ℝ) : Module.End.eigenspace (onVec B) a =
    (Module.End.eigenspace B a).map vec.toLinearMap := by
  ext x
  obtain ⟨f, rfl⟩ := vec.surjective x
  rw [Module.End.mem_eigenspace_iff, onVec_vec, ← map_smul, vec.injective.eq_iff]
  constructor
  · intro h; exact ⟨f, Module.End.mem_eigenspace_iff.mpr h, rfl⟩
  · rintro ⟨g, hg, e⟩
    rw [← vec.injective e]; exact Module.End.mem_eigenspace_iff.mp hg

lemma Fair.renames (h : Fair B) (a : ℝ) : Renames (Module.End.eigenspace B a) := by
  intro f hf π
  rw [Module.End.mem_eigenspace_iff] at hf ⊢
  rw [h.rename, hf]; rfl

/-- `B ^ 2` has trace at most `t` on the statistics of the cards `S`. -/
def TraceLe (B : Module.End ℝ (Perm (Fin N) → ℝ)) (S : Finset (Fin N)) (t : ℝ) : Prop :=
  ∀ s : Finset ℝ, ∑ a ∈ s, a ^ 2 *
    Module.finrank ℝ (Module.End.eigenspace B a ⊓ locals S : Submodule ℝ _) ≤ t

lemma TraceLe.one {S : Finset (Fin N)} {t : ℝ} (h : TraceLe B S t) (a : ℝ) : a ^ 2 *
    Module.finrank ℝ (Module.End.eigenspace B a ⊓ locals S : Submodule ℝ _) ≤ t := by
  simpa using h {a}

lemma cleans_le {T S : Finset (Fin N)} (h : T ⊆ S) : cleans T ≤ locals S := fun _ hf a ha b hb =>
  hf.other a (by simpa using fun m => ha (h m)) b (by simpa using fun m => hb (h m))

lemma locals_univ : locals (univ : Finset (Fin N)) = ⊤ :=
  eq_top_iff.mpr fun _ _ a ha => absurd (mem_univ a) ha

/-- A clean eigenvector of few cards has a small eigenvalue: it has many copies. -/
lemma Fair.eigen_low (h : Fair B) {a t : ℝ} {S J : Finset (Fin N)} (hJ : #S ≤ #J)
    (tr : TraceLe B J t) (ne : Module.End.eigenspace B a ⊓ cleans S ≠ ⊥) :
    a ^ 2 * (#J).choose #S ≤ t * overlap N #J #S := by
  obtain ⟨g, ⟨hg, hc⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have dim := copies_dim (F := ∅) (Q := S) (J := J) (g := g) (by simpa using hc) g0
    (disjoint_empty_left _) (disjoint_empty_left _) hJ
    (V := Module.End.eigenspace B a ⊓ locals J) fun π _ sub =>
      ⟨h.renames a g hg π, cleans_le sub (hc.rename π (map_univ_equiv π))⟩
  rw [card_empty, Nat.sub_zero] at dim
  have ov : 0 ≤ overlap N #J #S := sum_nonneg fun _ _ => by positivity
  calc _ ≤ a ^ 2 * (_ * overlap N #J #S) := mul_le_mul_of_nonneg_left dim (sq_nonneg a)
    _ = _ * overlap N #J #S := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (tr.one a) ov

/-- The same for many cards, keeping all but `q` of them fixed. -/
lemma Fair.eigen_high (h : Fair B) {a t : ℝ} {S : Finset (Fin N)} {q : ℕ} (hq : q ≤ #S)
    (hn : #S ≤ N) (tr : TraceLe B univ t) (ne : Module.End.eigenspace B a ⊓ cleans S ≠ ⊥) :
    a ^ 2 * (N - (#S - q)).choose q ≤ t * overlap (N - (#S - q)) (N - (#S - q)) q := by
  obtain ⟨g, ⟨hg, hc⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨Q, hQ, rfl⟩ := exists_subset_card_eq hq
  have cF : #(S \ Q) = #S - #Q := card_sdiff_of_subset hQ
  have cJ : #(S \ Q)ᶜ = N - (#S - #Q) := by rw [card_compl, Fintype.card_fin, cF]
  have dim := copies_dim (F := S \ Q) (Q := Q) (J := (S \ Q)ᶜ) (g := g)
    (by rw [sdiff_union_of_subset hQ]; exact hc) g0 sdiff_disjoint disjoint_compl_right
    (by omega) (V := Module.End.eigenspace B a ⊓ locals univ) fun π _ _ =>
      ⟨h.renames a g hg π, by rw [locals_univ]; trivial⟩
  rw [cJ, cF] at dim
  have ov : 0 ≤ overlap (N - (#S - #Q)) (N - (#S - #Q)) #Q := sum_nonneg fun _ _ => by positivity
  calc _ ≤ a ^ 2 * (_ * overlap _ _ #Q) := mul_le_mul_of_nonneg_left dim (sq_nonneg a)
    _ = _ * overlap _ _ #Q := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (tr.one a) ov

lemma finrank_biSup_le {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : ι → Submodule ℝ V) (s : Finset ι) :
    Module.finrank ℝ (⨆ i ∈ s, W i : Submodule ℝ V) ≤ ∑ i ∈ s, Module.finrank ℝ (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.iSup_insert, sum_insert hi]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

lemma Fair.dim_le (h : Fair B) (a : ℝ) : Module.finrank ℝ (Module.End.eigenspace B a) ≤
    ∑ S : Finset (Fin N), Module.finrank ℝ (Module.End.eigenspace B a ⊓ cleans S : Submodule ℝ _) := by
  have span := clean_span (h.renames a) univ
  rw [locals_univ, inf_top_eq, powerset_univ] at span
  exact (Submodule.finrank_mono span).trans (finrank_biSup_le _ _)

lemma dim_bot {V : Submodule ℝ (Perm (Fin N) → ℝ)} (h : V = ⊥) : (Module.finrank ℝ V : ℝ) = 0 := by
  rw [h, finrank_bot, Nat.cast_zero]

lemma TraceLe.all {t : ℝ} (h : TraceLe B univ t) (s : Finset ℝ) :
    ∑ a ∈ s, a ^ 2 * (Module.finrank ℝ (Module.End.eigenspace B a) : ℝ) ≤ t := by
  have e : ∀ a, Module.End.eigenspace B a ⊓ locals univ = Module.End.eigenspace B a := fun a => by
    rw [locals_univ, inf_top_eq]
  refine (le_of_eq (sum_congr rfl fun a _ => ?_)).trans (h s)
  exact congrArg (fun V : Submodule ℝ (Perm (Fin N) → ℝ) => a ^ 2 * (Module.finrank ℝ V : ℝ)) (e a).symm

/-- No card: only constants, which `B` kills. -/
lemma Fair.no_card (h : Fair B) {a : ℝ} (ha : a ≠ 0) :
    Module.End.eigenspace B a ⊓ cleans ∅ = ⊥ := by
  rw [eq_bot_iff]
  rintro f ⟨hf, hc⟩
  have all : ∀ σ : Perm (Fin N), f σ = f 1 := fun σ => by
    induction σ using Perm.swap_induction_on' with
    | one => rfl
    | mul_swap σ x y _ ih => rw [hc.other x (by simp) y (by simp), ih]
  have e : f = f 1 • fun _ => (1 : ℝ) := by funext σ; simp [all σ]
  have hf := Module.End.mem_eigenspace_iff.mp hf
  have z : B f = 0 := by rw [e, map_smul, h.const, smul_zero]
  rw [z] at hf
  exact (Submodule.mem_bot ℝ).mpr ((smul_eq_zero.mp hf.symm).resolve_left ha)

/-- All eigenvalues: up to `K` cards by the trace for that many cards, beyond by the trace of
everything. -/
theorem Fair.modes_le (h : Fair B) {t c : ℕ → ℝ} {cH tN : ℝ} (K R : ℕ)
    (hc : ∀ k, 0 ≤ c k) (hH : 0 ≤ cH)
    (tr : ∀ S : Finset (Fin N), #S ∈ Icc 1 K → TraceLe B S (t #S)) (trN : TraceLe B univ tN)
    (low : ∀ a, ∀ S : Finset (Fin N), #S ∈ Icc 1 K → Module.End.eigenspace B a ⊓ cleans S ≠ ⊥ →
      a ^ 2 ≤ c #S)
    (high : ∀ a, ∀ S : Finset (Fin N), K < #S → Module.End.eigenspace B a ⊓ cleans S ≠ ⊥ →
      a ^ 2 ≤ cH) :
    powers h.symmetric (2 * (R + 1)) ≤
      ∑ k ∈ Icc 1 K, N.choose k * (c k ^ R * t k) + cH ^ R * tN := by
  classical
  set evs := univ.image (h.symmetric.eigenvalues rfl)
  let M : ℝ → Submodule ℝ (Perm (Fin N) → ℝ) := fun a => Module.End.eigenspace B a
  let d : ℝ → Finset (Fin N) → ℝ := fun a S => Module.finrank ℝ (M a ⊓ cleans S : Submodule ℝ _)
  have d0 : ∀ a S, 0 ≤ d a S := fun _ _ => Nat.cast_nonneg _
  let Hi : ℝ → Prop := fun a => ∃ S, K < #S ∧ M a ⊓ cleans S ≠ ⊥
  have rank : ∀ a, Module.finrank ℝ (Module.End.eigenspace (onVec B) a) = Module.finrank ℝ (M a) :=
    fun a => by rw [eigen_map]; exact (vec.submoduleMap (M a)).finrank_eq.symm
  have pw : ∀ a : ℝ, a ^ (2 * (R + 1)) = (a ^ 2) ^ R * a ^ 2 := fun a => by ring
  rw [powers_eq, ← sum_filter_add_sum_filter_not evs Hi, add_comm]
  refine add_le_add ?_ ?_
  · -- only clean statistics of at most `K` cards
    have one : ∀ a ∈ evs.filter fun a => ¬Hi a, a ^ (2 * (R + 1)) *
        (Module.finrank ℝ (Module.End.eigenspace (onVec B) a) : ℝ) ≤
        ∑ S ∈ univ.filter fun S : Finset (Fin N) => #S ∈ Icc 1 K, c #S ^ R * (a ^ 2 * d a S) := by
      intro a ha
      by_cases a0 : a = 0
      · subst a0
        simp
      have none : ∀ S, #S ∉ Icc 1 K → d a S = 0 := by
        intro S hS
        have : M a ⊓ cleans S = ⊥ := by
          by_cases big : K < #S
          · by_contra ne; exact (mem_filter.mp ha).2 ⟨S, big, ne⟩
          · have : S = ∅ := card_eq_zero.mp (by rw [mem_Icc] at hS; omega)
            rw [this]; exact h.no_card a0
        exact dim_bot this
      have dim : (Module.finrank ℝ (M a) : ℝ) ≤ ∑ S, d a S :=
        (Nat.cast_le.mpr (h.dim_le a)).trans (le_of_eq (Nat.cast_sum _ _))
      rw [rank, pw]
      refine (mul_le_mul_of_nonneg_left dim (by positivity)).trans ?_
      rw [← sum_filter_add_sum_filter_not univ fun S : Finset (Fin N) => #S ∈ Icc 1 K,
        sum_eq_zero (s := univ.filter fun S : Finset (Fin N) => ¬#S ∈ Icc 1 K)
          fun S hS => none S (mem_filter.mp hS).2, add_zero, mul_sum]
      refine sum_le_sum fun S hS => ?_
      by_cases z : M a ⊓ cleans S = ⊥
      · have : d a S = 0 := dim_bot z
        rw [this]; simp
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sq_nonneg a) (low a S (mem_filter.mp hS).2 z) R)
          (mul_nonneg (sq_nonneg a) (d0 a S))
    refine (sum_le_sum one).trans ?_
    rw [sum_comm]
    have c0 : ∀ S : Finset (Fin N), #S ∈ Icc 1 K → ∑ a ∈ evs.filter (fun a => ¬Hi a),
        c #S ^ R * (a ^ 2 * d a S) ≤ c #S ^ R * t #S := by
      intro S hS
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hc _) R)
      refine (sum_le_sum fun a _ => ?_).trans (tr S hS (evs.filter fun a => ¬Hi a))
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Submodule.finrank_mono
        (inf_le_inf le_rfl (cleans_le subset_rfl)))) (sq_nonneg a)
    refine (sum_le_sum fun S hS => c0 S (mem_filter.mp hS).2).trans (le_of_eq ?_)
    rw [← sum_fiberwise_of_maps_to (g := card) (t := Icc 1 K) fun S hS => (mem_filter.mp hS).2]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2], sum_const, nsmul_eq_mul]
    congr 2
    have : ((univ.filter fun S : Finset (Fin N) => #S ∈ Icc 1 K).filter fun S => #S = k) =
        (univ : Finset (Fin N)).powersetCard k := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hk, h⟩⟩
    rw [this, card_powersetCard, card_univ, Fintype.card_fin]
  · have := trN.all (evs.filter Hi)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (pow_nonneg hH R))
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    obtain ⟨S, big, ne⟩ := (mem_filter.mp ha).2
    rw [rank, pw, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg a) (high a S big ne) R)
      (by positivity)

/-- Distance from uniform after `n` steps. -/
theorem Fair.far_le (h : Fair B) (n : ℕ) (hn : 0 < n) {f : Perm (Fin N) → ℝ} {w : ℝ}
    (hf : Within w f) (σ : Perm (Fin N)) :
    |(B ^ n) f σ| ≤ w * (Real.sqrt (powers h.symmetric (2 * n)) / 2) := by
  classical
  obtain ⟨lo, hlo⟩ := hf
  set g : Perm (Fin N) → ℝ := fun x => f x - (lo + w / 2)
  have hg : ∀ x, g x ^ 2 ≤ (w / 2) ^ 2 := fun x => sq_le_sq.mpr (by
    have := hlo x
    have w0 : 0 ≤ w := by linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ w / 2)]
    exact abs_le.mpr ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩)
  have w0 : 0 ≤ w := by linarith [hlo σ]
  have fg : (B ^ n) f = (B ^ n) g := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have e : f = g + (lo + w / 2) • fun _ => (1 : ℝ) := by funext x; simp [g]
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
    conv_lhs => rw [e, map_add, map_smul, h.const, smul_zero, add_zero]
  let δ : Perm (Fin N) → Perm (Fin N) → ℝ := fun τ => Pi.single τ 1
  have symm : ∀ n (f g : Perm (Fin N) → ℝ), ∑ x, (B ^ n) f x * g x = ∑ x, f x * (B ^ n) g x := by
    intro n f g
    have := h.symmetric.pow n (vec f) (vec g)
    rwa [onVec_pow, onVec_pow, inner_vec, inner_vec] at this
  have ren : ∀ n (f : Perm (Fin N) → ℝ) (π : Perm (Fin N)),
      (B ^ n) (fun σ => f (σ * π)) = fun σ => (B ^ n) f (σ * π) := by
    intro n f π
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, h.rename]; rfl
  -- all rows have the same norm
  have rows : ∀ τ, ∑ x, (B ^ n) (δ τ) x ^ 2 = ∑ x, (B ^ n) (δ σ) x ^ 2 := by
    intro τ
    have e : δ σ = fun x => δ τ (x * (σ⁻¹ * τ)) := by
      funext x
      simp only [δ, Pi.single_apply]
      refine if_congr ⟨fun h => by rw [h]; group, fun h => ?_⟩ rfl rfl
      have := congrArg (· * (σ⁻¹ * τ)⁻¹) h
      simpa [mul_assoc] using this
    rw [e, ren]
    exact (Equiv.sum_comp (Equiv.mulRight (σ⁻¹ * τ)) fun x => (B ^ n) (δ τ) x ^ 2).symm
  have card : (Fintype.card (Perm (Fin N)) : ℝ) * ∑ x, (B ^ n) (δ σ) x ^ 2 =
      powers h.symmetric (2 * n) := by
    rw [← sum_norm_pow h.symmetric (EuclideanSpace.basisFun _ ℝ) n]
    have : ∀ τ, ‖(onVec B ^ n) (EuclideanSpace.basisFun _ ℝ τ)‖ ^ 2 = ∑ x, (B ^ n) (δ σ) x ^ 2 := by
      intro τ
      rw [← rows τ, EuclideanSpace.basisFun_apply]
      change ‖(onVec B ^ n) (vec (δ τ))‖ ^ 2 = _
      rw [onVec_pow, ← real_inner_self_eq_norm_sq, inner_vec]
      exact sum_congr rfl fun x _ => (sq _).symm
    rw [sum_congr rfl fun τ _ => this τ, sum_const, card_univ, nsmul_eq_mul]
  have value : (B ^ n) g σ = ∑ x, (B ^ n) (δ σ) x * g x := by
    rw [symm]; simp [δ, Pi.single_apply]
  have cs := sum_mul_sq_le_sq_mul_sq univ ((B ^ n) (δ σ)) g
  have size : ∑ x, g x ^ 2 ≤ Fintype.card (Perm (Fin N)) * (w / 2) ^ 2 := by
    refine (sum_le_sum fun x _ => hg x).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have p0 : 0 ≤ powers h.symmetric (2 * n) := by
    rw [← card]; exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [fg, value]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ _ := cs
    _ ≤ (∑ x, (B ^ n) (δ σ) x ^ 2) * (Fintype.card (Perm (Fin N)) * (w / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left size (sum_nonneg fun _ _ => sq_nonneg _)
    _ = powers h.symmetric (2 * n) * (w / 2) ^ 2 := by rw [← card]; ring
    _ = _ := by rw [mul_pow w, div_pow _ (2 : ℝ), div_pow _ (2 : ℝ), Real.sq_sqrt p0]; ring

end Shufflemath.HumanTime
