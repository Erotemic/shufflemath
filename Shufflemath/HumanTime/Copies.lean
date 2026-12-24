module

public import Shufflemath.HumanTime.Clean

@[expose] public section

/-!
# How many dimensions the copies of a clean statistic span

`copies_dim`: let `g ≠ 0` be a clean statistic of the cards `F ∪ Q`.  Keep the cards `F` and
rename the cards `Q` into a set `J` in every way.  A space that contains all these copies has
at least `(#J).choose q / overlap` dimensions, where `overlap` is close to 1 if `J` is large.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ}

/-- `rank_bound` without coordinates. -/
lemma rank_inner {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (w : ι → W) (unit : ∀ i, inner ℝ (w i) (w i) = 1) :
    (Fintype.card ι : ℝ) ^ 2 ≤ Module.finrank ℝ W * ∑ i, ∑ j, inner ℝ (w i) (w j) ^ 2 := by
  let b := stdOrthonormalBasis ℝ W
  have prod : ∀ i j, ∑ a, b.repr (w i) a * b.repr (w j) a = inner ℝ (w i) (w j) := by
    intro i j
    rw [← b.repr.inner_map_map (w i) (w j), PiLp.inner_apply]
    exact sum_congr rfl fun a _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have := rank_bound (fun i a => b.repr (w i) a) fun i => by
    simp only [sq]; exact (prod i i).trans (unit i)
  simpa only [prod, Fintype.card_fin] using this

/-- The same for functions on a finite type. -/
lemma rank_bound' {ι α : Type*} [Fintype ι] [Fintype α] (V : Submodule ℝ (α → ℝ)) (v : ι → α → ℝ)
    (mem : ∀ i, v i ∈ V) (unit : ∀ i, ∑ a, v i a * v i a = 1) :
    (Fintype.card ι : ℝ) ^ 2 ≤ Module.finrank ℝ V * ∑ i, ∑ j, (∑ a, v i a * v j a) ^ 2 := by
  let L := (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm
  let w : ι → V.map L.toLinearMap := fun i => ⟨L (v i), v i, mem i, rfl⟩
  have prod : ∀ i j, inner ℝ (w i) (w j) = ∑ a, v i a * v j a := by
    intro i j
    rw [Submodule.coe_inner, PiLp.inner_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl
  have := rank_inner w fun i => (prod i i).trans (unit i)
  simp only [prod] at this
  rwa [← (L.submoduleMap V).finrank_eq] at this

/-- A renaming that fixes the cards outside `U` and takes `Q` to `T`. -/
lemma exists_rename {U Q T : Finset (Fin N)} (hQ : Q ⊆ U) (hT : T ⊆ U) (h : #Q = #T) :
    ∃ π : Perm (Fin N), (∀ c ∉ U, π c = c) ∧ Q.map π.toEmbedding = T := by
  have card : ∀ {X : Finset (Fin N)}, X ⊆ U → Fintype.card {x : U // x.1 ∈ X} = #X := by
    intro X hX
    rw [Fintype.card_subtype, ← card_map (Function.Embedding.subtype _)]
    congr 1; ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, hX hx⟩, hx, rfl⟩⟩
  let e : {x : U // x.1 ∈ Q} ≃ {x : U // x.1 ∈ T} :=
    Fintype.equivOfCardEq (by rw [card hQ, card hT, h])
  refine ⟨Perm.ofSubtype e.extendSubtype, fun c hc =>
    Perm.ofSubtype_apply_of_not_mem _ hc, eq_of_subset_of_card_le (fun x hx => ?_)
      (by rw [card_map, h])⟩
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  change Perm.ofSubtype e.extendSubtype y ∈ T
  rw [Perm.ofSubtype_apply_of_mem _ (hQ hy)]
  exact e.extendSubtype_mem ⟨y, hQ hy⟩ hy

/-- Sum of the squared correlations of one copy with all others. -/
noncomputable def overlap (u J q : ℕ) : ℝ :=
  ∑ j ∈ range (min q (J - q) + 1), (q.choose j * (J - q).choose j : ℝ) / (u - q).choose j ^ 2

/-- Sets of `q` cards of `J` that miss `j` cards of `T`. -/
lemma card_far {J T : Finset (Fin N)} (hT : T ⊆ J) {q : ℕ} (hq : #T = q) (j : ℕ) (hj : j ≤ q) :
    #((J.powersetCard q).filter fun T' => #(T' \ T) = j) = q.choose j * (#J - q).choose j := by
  have e : q.choose j = #(T.powersetCard (q - j)) := by
    rw [card_powersetCard, hq, Nat.choose_symm hj]
  rw [e, ← hq, ← card_sdiff_of_subset hT, ← card_powersetCard j (J \ T), ← card_product]
  refine card_nbij' (fun T' => (T' ∩ T, T' \ T)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro T' h
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at h
    have := card_inter_add_card_sdiff T' T
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    exact ⟨⟨inter_subset_right, by omega⟩, sdiff_subset_sdiff h.1.1 le_rfl, h.2⟩
  · intro p h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    have dis : Disjoint p.1 p.2 := disjoint_of_subset_left h.1.1
      (disjoint_of_subset_right h.2.1 disjoint_sdiff)
    have e : (p.1 ∪ p.2) \ T = p.2 := by
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr h.1.1, empty_union,
        sdiff_eq_self_of_disjoint (disjoint_of_subset_left h.2.1 sdiff_disjoint)]
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨union_subset (h.1.1.trans hT) (h.2.1.trans sdiff_subset), ?_⟩, by rw [e, h.2.2]⟩
    rw [card_union_of_disjoint dis, h.1.2, h.2.2]; omega
  · intro T' _
    exact (union_comm _ _).trans (sdiff_union_inter T' T)
  · intro p h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    have d : p.2 ∩ T = ∅ := disjoint_iff_inter_eq_empty.mp
      (disjoint_of_subset_left h.2.1 sdiff_disjoint)
    refine Prod.ext ?_ ?_
    · change (p.1 ∪ p.2) ∩ T = p.1
      rw [union_inter_distrib_right, d, union_empty, inter_eq_left.mpr h.1.1]
    · change (p.1 ∪ p.2) \ T = p.2
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr h.1.1, empty_union,
        Finset.sdiff_eq_self_iff_disjoint, disjoint_iff_inter_eq_empty, d]

/-- The squared correlations of the copy on `T` with the copies on all sets of `J`. -/
lemma sum_far {J T : Finset (Fin N)} (hT : T ⊆ J) {q u : ℕ} (hq : #T = q) :
    ∑ T' : J.powersetCard q, 1 / ((u - q).choose #(T'.1 \ T) : ℝ) ^ 2 = overlap u #J q := by
  calc _ = ∑ T' ∈ J.powersetCard q, 1 / ((u - q).choose #(T' \ T) : ℝ) ^ 2 :=
          sum_coe_sort (J.powersetCard q) fun T' => 1 / ((u - q).choose #(T' \ T) : ℝ) ^ 2
      _ = ∑ j ∈ range (min q (#J - q) + 1), ∑ T' ∈ (J.powersetCard q).filter
            (fun T' => #(T' \ T) = j), 1 / ((u - q).choose #(T' \ T) : ℝ) ^ 2 := by
          refine (sum_fiberwise_of_maps_to (fun T' hT' => ?_) _).symm
          have h' := mem_powersetCard.mp hT'
          have a := card_le_card (sdiff_subset : T' \ T ⊆ T')
          have b := card_le_card (sdiff_subset_sdiff h'.1 (le_refl T))
          rw [card_sdiff_of_subset hT] at b
          rw [mem_range]; omega
      _ = overlap u #J q := by
          refine sum_congr rfl fun j hj => ?_
          have hj' : j ≤ q := by rw [mem_range] at hj; omega
          rw [sum_congr rfl fun T' hT' => by rw [(mem_filter.mp hT').2], sum_const,
            card_far hT hq j hj', nsmul_eq_mul]
          push_cast; ring

theorem copies_dim {F Q J : Finset (Fin N)} {g : Perm (Fin N) → ℝ} (hg : g ∈ cleans (F ∪ Q))
    (g0 : g ≠ 0) (hQ : Disjoint F Q) (hJ : Disjoint F J) (hq : #Q ≤ #J)
    {V : Submodule ℝ (Perm (Fin N) → ℝ)}
    (hV : ∀ π : Perm (Fin N), (∀ c ∈ F, π c = c) → Q.map π.toEmbedding ⊆ J →
      (fun σ => g (σ * π)) ∈ V) :
    ((#J).choose #Q : ℝ) ≤ Module.finrank ℝ V * overlap (N - #F) #J #Q := by
  classical
  obtain ⟨σ₀, h0⟩ := Function.ne_iff.mp g0
  set U := Fᶜ
  have QU : Q ⊆ U := fun x hx => mem_compl.mpr fun h => disjoint_left.mp hQ h hx
  have JU : J ⊆ U := fun x hx => mem_compl.mpr fun h => disjoint_left.mp hJ h hx
  have cardU : #U = N - #F := by rw [card_compl, Fintype.card_fin]
  -- put the cards `F` where `g` is not 0
  let at0 : Perm (Fin N) → Prop := fun σ => ∀ c ∈ F, σ c = σ₀ c
  let cut : (Perm (Fin N) → ℝ) →ₗ[ℝ] (Perm (Fin N) → ℝ) :=
    LinearMap.pi fun σ => (if at0 σ then (1 : ℝ) else 0) • LinearMap.proj σ
  have cut_apply : ∀ f σ, cut f σ = if at0 σ then f σ else 0 := by
    intro f σ; simp only [cut, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply]
    split_ifs <;> simp
  have at0_mul : ∀ (π : Perm (Fin N)), (∀ c ∈ F, π c = c) → ∀ σ, at0 (σ * π) ↔ at0 σ := by
    intro π hπ σ
    exact forall₂_congr fun c hc => by rw [Perm.mul_apply, hπ c hc]
  have swap_fix : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ F, swap a b c = c := fun a ha b hb c hc =>
    swap_apply_of_ne_of_ne (fun e => mem_compl.mp ha (e ▸ hc)) fun e => mem_compl.mp hb (e ▸ hc)
  have out : U \ Q = univ \ (F ∪ Q) := by ext x; simp [U, not_or]
  have clean : Clean U Q (cut g) := by
    refine ⟨fun a ha b hb σ => ?_, fun i hi σ => ?_⟩
    · simp only [cut_apply, at0_mul _ (swap_fix a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)]
      rw [out] at ha hb
      rw [hg.other a ha b hb]
    · have := hg.mean i (mem_union_right _ hi) σ
      rw [← out] at this
      rw [cut_apply]
      by_cases h : at0 σ
      · rw [ite_eq_left h, ← this]
        refine sum_congr rfl fun c hc => ?_
        rw [cut_apply, ite_eq_left ((at0_mul _ (swap_fix i (QU hi) c (mem_sdiff.mp hc).1) σ).mpr h)]
      · rw [ite_eq_right h, neg_zero]
        refine sum_eq_zero fun c hc => ?_
        rw [cut_apply,
          ite_eq_right fun h' => h ((at0_mul _ (swap_fix i (QU hi) c (mem_sdiff.mp hc).1) σ).mp h')]
  set B := ∑ σ, cut g σ * cut g σ
  have hB : 0 < B := sum_pos' (fun _ _ => mul_self_nonneg _) ⟨σ₀, mem_univ _, by
    rw [cut_apply, ite_eq_left fun _ _ => rfl]; exact mul_self_pos.mpr h0⟩
  -- the copies
  have pick : ∀ T : J.powersetCard #Q, ∃ π : Perm (Fin N), (∀ c ∉ U, π c = c) ∧
      Q.map π.toEmbedding = T.1 := fun T =>
    have h := mem_powersetCard.mp T.2
    exists_rename QU (h.1.trans JU) h.2.symm
  choose π fix image using pick
  have fix' : ∀ T, ∀ c ∈ F, π T c = c := fun T c hc => fix T c (by simp [U, hc])
  have keep : ∀ T, U.map (π T).toEmbedding = U := fun T => by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map])
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    refine mem_compl.mpr fun h => mem_compl.mp hy ?_
    have : π T y = y := (π T).injective (fix' T _ h)
    exact this ▸ h
  let v : J.powersetCard #Q → Perm (Fin N) → ℝ := fun T σ => cut g (σ * π T)
  have norm : ∀ T, ∑ σ, v T σ * v T σ = B := fun T =>
    Equiv.sum_comp (Equiv.mulRight (π T)) fun σ => cut g σ * cut g σ
  have inV : ∀ T, v T ∈ V.map cut := fun T =>
    ⟨_, hV (π T) (fix' T) ((image T).subset.trans (mem_powersetCard.mp T.2).1), by
      funext σ
      change _ = cut g (σ * π T)
      rw [cut_apply, cut_apply]
      exact if_congr (at0_mul (π T) (fix' T) σ).symm rfl rfl⟩
  have fact : (0 : ℝ) < Fintype.card (Perm (Fin N)) := by exact_mod_cast Fintype.card_pos
  have near : ∀ T T' : J.powersetCard #Q, (∑ σ, v T σ * v T' σ) ^ 2 ≤
      B ^ 2 / (#U - #Q).choose #(T'.1 \ T.1) ^ 2 := by
    intro T T'
    have h := mem_powersetCard.mp T.2
    have h' := mem_powersetCard.mp T'.2
    have small : #(T'.1 \ T.1) + #Q ≤ #U := by
      have := card_union_of_disjoint (sdiff_disjoint : Disjoint (T'.1 \ T.1) T.1)
      rw [h.2] at this
      rw [← this]
      exact card_le_card (union_subset (sdiff_subset.trans (h'.1.trans JU)) (h.1.trans JU))
    have c1 := clean.rename (π T) (keep T)
    have c2 := clean.rename (π T') (keep T')
    rw [image] at c1 c2
    have c := clean_corr (B := B / Fintype.card (Perm (Fin N))) _ small c1 c2 (h.1.trans JU)
      (h'.1.trans JU) h.2 h'.2 rfl (by rw [corr, avg]; exact (congrArg (· / _) (norm T)).le)
      (by rw [corr, avg]; exact (congrArg (· / _) (norm T')).le)
    rw [corr, avg, abs_div, abs_of_pos fact, div_mul_eq_mul_div, div_le_div_iff_of_pos_right fact]
      at c
    have pos : (0 : ℝ) < (#U - #Q).choose #(T'.1 \ T.1) := by
      exact_mod_cast Nat.choose_pos (by omega)
    rw [← div_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀ pos).mpr c) 2
  -- unit vectors
  set s := (Real.sqrt B)⁻¹
  have ss : s * s = B⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hB.le]
  have scaled : ∀ T T', ∑ σ, (s • v T) σ * (s • v T') σ = B⁻¹ * ∑ σ, v T σ * v T' σ := by
    intro T T'
    rw [mul_sum, ← ss]
    exact sum_congr rfl fun σ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have rank := rank_bound' (V.map cut) (fun T => s • v T) (fun T => Submodule.smul_mem _ _ (inV T))
    fun T => by rw [scaled, norm, inv_mul_cancel₀ hB.ne']
  have row : ∀ T : J.powersetCard #Q, ∑ T', (∑ σ, (s • v T) σ * (s • v T') σ) ^ 2 ≤
      overlap (N - #F) #J #Q := by
    intro T
    have h := mem_powersetCard.mp T.2
    calc _ ≤ ∑ T' : J.powersetCard #Q, 1 / ((#U - #Q).choose #(T'.1 \ T.1) : ℝ) ^ 2 := by
          refine sum_le_sum fun T' _ => ?_
          rw [scaled, mul_pow, inv_pow]
          refine (mul_le_mul_of_nonneg_left (near T T') (by positivity)).trans (le_of_eq ?_)
          field_simp
      _ = overlap (N - #F) #J #Q := by rw [cardU]; exact sum_far h.1 h.2
  have cardJ : Fintype.card (J.powersetCard #Q) = (#J).choose #Q := by
    rw [Fintype.card_coe, card_powersetCard]
  have total := sum_le_sum fun T (_ : T ∈ (univ : Finset (J.powersetCard #Q))) => row T
  rw [sum_const, card_univ, nsmul_eq_mul] at total
  rw [cardJ] at rank total
  have pos : (0 : ℝ) < (#J).choose #Q := by exact_mod_cast Nat.choose_pos hq
  have dim : (Module.finrank ℝ (V.map cut) : ℝ) ≤ Module.finrank ℝ V := by
    exact_mod_cast Submodule.finrank_map_le cut V
  have ov : 0 ≤ overlap (N - #F) #J #Q := sum_nonneg fun _ _ => by positivity
  have := rank.trans (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _))
  have := this.trans (mul_le_mul_of_nonneg_right dim (mul_nonneg pos.le ov))
  refine le_of_mul_le_mul_left ?_ pos
  linarith

end Shufflemath.HumanTime
