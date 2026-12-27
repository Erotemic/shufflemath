module

public import Shufflemath.Laws
public import Shufflemath.Eulerian
public import TauCeti.Combinatorics.Enumerative.PPartition.Chain
public import TauCeti.Data.Fin.ProdLex

@[expose] public section

/-!
# The law of a riffle

Give every card a random letter and sort the cards by their letters, equal letters in the old order (`Tuple.standardize` of TauCeti).  With two letters
this is one riffle (`singleRiffleLaw`), with `a` letters an `a`-shuffle.  Two shuffles in a row are one shuffle with pairs of letters (`shuffle_conv`), so
`r` riffles are a `2 ^ r`-shuffle (`riffles_eq`).  How many words sort to a given order depends only on its descents (Bayer and Diaconis 1992), which gives
the law (`riffles_mass`) and the distance from uniform (`rifflePassTV_eq_tv`).
-/

namespace Shufflemath.FiniteDeck

open Finset Equiv

variable {n : ℕ}

/-- The `a`-shuffle: sort by uniform letters. -/
noncomputable def shuffle (n a : ℕ) [NeZero a] : Dist (Perm (Fin n)) :=
  (GSR.uniformDist (Fin n → Fin a)).map Tuple.standardize

/-- One riffle. -/
noncomputable def singleRiffleLaw (n : ℕ) : Dist (Perm (Fin n)) := (GSR.uniformDist (Fin n → Bool)).map Tuple.standardize

lemma singleRiffleLaw_eq (n : ℕ) : singleRiffleLaw n = shuffle n 2 := by
  refine dist_ext fun σ => ?_
  have mono : StrictMono finTwoEquiv := by decide
  rw [singleRiffleLaw, shuffle, uniform_map, uniform_map]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  refine congrArg (fun k : ℕ => (k : ℚ) / _) (card_equiv (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm) fun w => ?_)
  simp only [mem_filter, mem_univ, true_and]
  rw [← Tuple.standardize_comp_of_strictMono mono]
  refine iff_of_eq (congrArg (Tuple.standardize · = σ) (funext fun i => ?_))
  simp

/-- Cards are sorted by letter, then by place. -/
lemma standardize_lt {α : Type*} [LinearOrder α] (w : Fin n → α) (x y : Fin n) :
    Tuple.standardize w x < Tuple.standardize w y ↔ w x < w y ∨ w x = w y ∧ x < y := by
  rw [Tuple.standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex]

/-- Where the card at `x` goes: behind all smaller letters, and equal ones before it. -/
lemma standardize_val {α : Type*} [LinearOrder α] (w : Fin n → α) (x : Fin n) :
    (Tuple.standardize w x : ℕ) = #{j | w j < w x ∨ w j = w x ∧ j < x} := by
  rw [← Fin.card_Iio]
  symm
  refine card_equiv (Tuple.standardize w) fun j => ?_
  rw [mem_filter, mem_Iio, standardize_lt]; simp

/-- **The Bayer-Diaconis formula.** -/
theorem shuffle_mass (a : ℕ) [NeZero a] (σ : Perm (Fin n)) : Dist.mass (shuffle n a) σ = (a + n - 1 - σ⁻¹.descentCount).choose n / (a : ℚ) ^ n := by
  rw [shuffle, uniform_map, Tuple.card_filter_standardize_eq, Perm.card_descentSet]
  simp

/-- Two words, read as one word of pairs. -/
def join (a b n : ℕ) : (Fin n → Fin a) × (Fin n → Fin b) ≃ (Fin n → Fin (a * b)) :=
  (Equiv.prodCongrLeft fun j => Equiv.arrowCongr (Tuple.standardize j).symm (Equiv.refl (Fin a))).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv))

lemma standardize_join (a b : ℕ) (p : (Fin n → Fin a) × (Fin n → Fin b)) :
    Tuple.standardize (join a b n p) = Tuple.standardize p.1 * Tuple.standardize p.2 := by
  rw [Tuple.standardize_mul_standardize, ← Tuple.standardize_comp_of_strictMono TauCeti.strictMono_finProdFinEquiv_ofLex]
  rfl

/-- **An `a`-shuffle and a `b`-shuffle are an `ab`-shuffle.** -/
theorem shuffle_conv (a b : ℕ) [NeZero a] [NeZero b] : conv (shuffle n a) (shuffle n b) = shuffle n (a * b) := by
  classical
  refine dist_ext fun σ => ?_
  rw [conv, Dist.map_mass_eq_univ_fiber]
  have pair : ∀ z : Perm (Fin n) × Perm (Fin n), Dist.mass (distProductFinsupp (shuffle n a) (shuffle n b)) z =
      #{p : (Fin n → Fin a) × (Fin n → Fin b) | (Tuple.standardize p.1, Tuple.standardize p.2) = z} / ((a : ℚ) ^ n * b ^ n) := fun z => by
    rw [Dist.mass, distProductFinsupp_mass]
    change Dist.mass (shuffle n a) z.1 * Dist.mass (shuffle n b) z.2 = _
    rw [shuffle, shuffle, uniform_map, uniform_map, div_mul_div_comm, ← Nat.cast_mul, ← card_product]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    congr 3; ext p; simp [Prod.ext_iff]
  simp only [pair]
  rw [← sum_filter, ← sum_div, ← Nat.cast_sum, shuffle, uniform_map]
  have count : ∑ z : Perm (Fin n) × Perm (Fin n) with z.1 * z.2 = σ,
      #{p : (Fin n → Fin a) × (Fin n → Fin b) | (Tuple.standardize p.1, Tuple.standardize p.2) = z} = #{w : Fin n → Fin (a * b) | Tuple.standardize w = σ} := by
    rw [← card_map (join a b n).symm.toEmbedding, card_eq_sum_card_fiberwise (f := fun p => (Tuple.standardize p.1, Tuple.standardize p.2))
      (t := {z : Perm (Fin n) × Perm (Fin n) | z.1 * z.2 = σ})]
    · refine sum_congr rfl fun z hz => congrArg card (ext fun p => ?_)
      simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_symm, standardize_join] at hz ⊢
      exact ⟨fun h => ⟨by rw [← hz, ← h], h⟩, And.right⟩
    · intro p hp
      simpa [mem_map_equiv, standardize_join] using hp
  rw [count]
  simp [mul_pow]

/-- **`r` riffles are a `2 ^ r`-shuffle.** -/
theorem riffles_eq (r : ℕ) : powConv (singleRiffleLaw n) r = shuffle n (2 ^ r) := by
  induction r with
  | zero =>
    refine dist_ext fun σ => ?_
    change Dist.mass (Dist.pointMass 1) σ = _
    rw [Dist.mass_pointMass, shuffle, uniform_map]
    have one : ∀ w : Fin n → Fin (2 ^ 0), Tuple.standardize w = 1 := fun w => Tuple.standardize_eq_one_iff.2 fun _ _ _ => (Subsingleton.elim (α := Fin 1) _ _).le
    by_cases h : σ = 1
    · simp [h, one]
    · simp [h, one, Ne.symm h]
  | succ r ih =>
    rw [powConv_succ', ih, singleRiffleLaw_eq, shuffle_conv]
    exact dist_ext fun σ => by simp only [shuffle_mass, pow_succ]

/-- **The distance from uniform.** -/
theorem shuffle_tv (a : ℕ) [NeZero a] : Dist.tv (shuffle n a) (GSR.uniformDist (Perm (Fin n))) =
    (∑ d ∈ range (n + 1), TauCeti.eulerianNumber n d * |((a + n - 1 - d).choose n : ℚ) / a ^ n - 1 / n.factorial|) / 2 := by
  set far : ℕ → ℚ := fun d => |((a + n - 1 - d).choose n : ℚ) / a ^ n - 1 / n.factorial|
  have e : ∀ σ : Perm (Fin n), |Dist.mass (shuffle n a) σ - Dist.mass (GSR.uniformDist (Perm (Fin n))) σ| = far σ⁻¹.descentCount := fun σ => by
    rw [shuffle_mass, GSR.mass_uniformDist, Fintype.card_perm, Fintype.card_fin, inv_eq_one_div (n.factorial : ℚ)]
  have inv : ∑ σ : Perm (Fin n), far σ⁻¹.descentCount = ∑ σ : Perm (Fin n), far σ.descentCount := Equiv.sum_comp (Equiv.inv (Perm (Fin n))) fun σ => far σ.descentCount
  rw [Dist.tv, sum_congr rfl fun σ _ => e σ, inv, one_div_mul_eq_div,
    ← sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin n) => σ.descentCount) (t := range (n + 1)) fun σ _ => mem_range.2 (by have := σ.descentCount_le; omega)]
  refine congrArg (· / 2) (sum_congr rfl fun d _ => ?_)
  rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, nsmul_eq_mul, TauCeti.eulerianNumber_def]

/-! ### Descents -/

/-- 1 if the cards at `i` and `i + 1` are in falling order. -/
def descentMask (n : ℕ) (p : Perm (Fin n)) : ℕ → ℕ := fun i =>
  if h : i + 1 < n then if (p ⟨i, by omega⟩).val > (p ⟨i + 1, by omega⟩).val then 1 else 0 else 0

/-- How often a card is followed by a smaller one. -/
def descentCount (n : ℕ) (p : Perm (Fin n)) : ℕ := ∑ i ∈ range (n - 1), descentMask n p i

lemma descentMask_le_one (n : ℕ) (p : Perm (Fin n)) (i : ℕ) : descentMask n p i ≤ 1 := by unfold descentMask; split_ifs <;> simp

lemma descentCount_eq_perm : ∀ {n : ℕ} (p : Perm (Fin n)), p.descentCount = descentCount n p
  | 0, p => by rw [Perm.descentCount_zero]; rfl
  | n + 1, p => by
    rw [Perm.descentCount_succ, card_filter, descentCount, Nat.add_sub_cancel, sum_range]
    refine sum_congr rfl fun i _ => ?_
    simp only [descentMask, Nat.add_lt_add_iff_right, i.isLt, dite_true]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl

lemma descentCount_lt (n : ℕ) (hn : 0 < n) (p : Perm (Fin n)) : descentCount n p < n := by
  have := p.descentCount_le; rw [descentCount_eq_perm] at this; omega

/-- **The law of `r` riffles** (Bayer and Diaconis). -/
theorem riffles_mass (n r : ℕ) (σ : Perm (Fin n)) :
    Dist.mass (powConv (singleRiffleLaw n) r) σ = ((2 ^ r + n - 1 - descentCount n σ.symm).choose n : ℚ) / ((2 ^ r : ℕ) : ℚ) ^ n := by
  rw [riffles_eq, shuffle_mass, descentCount_eq_perm]; rfl

/-- Sums over all orders of what depends on the descents. -/
lemma sum_descents {R : Type*} [Semiring R] {n : ℕ} (hn : 0 < n) (f : ℕ → R) : ∑ p : Perm (Fin n), f (descentCount n p) =
    ∑ d ∈ range n, ((eulerRow n).getD d 0 : R) * f d := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : Perm (Fin n) => descentCount n p) (t := range n) fun p _ => mem_range.2 (descentCount_lt n hn p)]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, nsmul_eq_mul, eulerRow_getD (by have := mem_range.1 hd; omega), ← eulerianNumber_eq,
    TauCeti.eulerianNumber_def]
  simp only [descentCount_eq_perm]

/-- **`rifflePassTV` is the distance from uniform.** -/
theorem rifflePassTV_eq_tv (n : ℕ) (hn : 0 < n) (r : ℕ) :
    rifflePassTV n r = Dist.tv (powConv (singleRiffleLaw n) r) (GSR.uniformDist (Perm (Fin n))) := by
  rw [riffles_eq, shuffle_tv, rifflePassTV_eq_sum hn]
  refine congrArg (· / 2) (sum_congr rfl fun d _ => ?_)
  have := Nat.one_le_two_pow (n := r)
  rw [eulerianNumber_eq, show 2 ^ r - 1 + n - d = 2 ^ r + n - 1 - d by omega]; push_cast; rfl

/-! ### One card -/

/-- The chance that the card at place `x` of the new deck was at place `y`. -/
noncomputable def posMatrix (μ : Dist (Perm (Fin n))) : Matrix (Fin n) (Fin n) ℚ := fun x y => Dist.mass (μ.map fun σ => σ x) y

theorem posMatrix_row_sum (μ : Dist (Perm (Fin n))) (x : Fin n) : ∑ y, posMatrix μ x y = 1 := Dist.sum_mass _

lemma posMatrix_conv (μ ν : Dist (Perm (Fin n))) : posMatrix (conv μ ν) = posMatrix ν * posMatrix μ := by
  classical
  ext x y
  have one : ∀ (ρ : Dist (Perm (Fin n))) (x y : Fin n), posMatrix ρ x y = ∑ σ, if σ x = y then Dist.mass ρ σ else 0 := fun ρ x y => by
    rw [posMatrix, Dist.map_mass_eq_univ_fiber]
  have pair : posMatrix (conv μ ν) x y = ∑ b, ∑ a, if a (b x) = y then Dist.mass μ a * Dist.mass ν b else 0 := by
    rw [posMatrix, conv, Convexity.StdSimplex.map_map, Dist.map_mass_eq_univ_fiber, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [Dist.mass, distProductFinsupp_mass]; rfl
  rw [pair, Matrix.mul_apply]
  simp only [one, sum_mul, ite_mul, zero_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _), mul_sum]
  exact sum_congr rfl fun a _ => by split_ifs <;> ring

theorem posMatrix_powConv (μ : Dist (Perm (Fin n))) (t : ℕ) : posMatrix (powConv μ t) = posMatrix μ ^ t := by
  classical
  induction t with
  | zero =>
    ext x y
    rw [posMatrix, Dist.map_mass_eq_univ_fiber, pow_zero, Matrix.one_apply]
    change (∑ σ, if σ x = y then Dist.mass (Dist.pointMass (Equiv.refl _)) σ else 0) = _
    rw [sum_eq_single (Equiv.refl _) (fun σ _ h => by rw [Dist.mass_pointMass]; simp [h]) (by simp), Dist.mass_pointMass]; simp
  | succ t ih => rw [powConv_succ', posMatrix_conv, ih, pow_succ']

end Shufflemath.FiniteDeck
