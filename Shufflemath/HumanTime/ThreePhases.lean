module

public import Shufflemath.HumanTime.SlicesAhead
public import Shufflemath.HumanTime.Uneven
public import Shufflemath.HumanTime.Sweep
public import Shufflemath.HumanTime.TwoPiles

@[expose] public section

/-!
# Two piles, two exchanges: the ends in mean square

Riffle two piles, exchange, riffle, exchange, riffle.
`three_phases_after_last` only charges the error that survives the last batch.
`three_phases`: replace the middle phase by a perfect mix, which costs its distance from
uniform.  Of the last phase and the exchange before it, a mix leaves at most the share `l + ν` of the mean square of a statistic
(`l` for the exchange, `ν` for the riffles).  And after the first phase and its exchange, a statistic that does not see the order inside the piles is at most
`√(X - 1)` times its root mean square.  So the error is at most the middle one and `√((X - 1) (l + ν)) / 2`.
-/

namespace Shufflemath.HumanTime

open Finset Equiv Function FiniteDeck

variable {N m k : ℕ} (hs : ∑ i, caps N m i = N)

/-- Reordering pile `i`. -/
noncomputable def pile (i : Fin 2) : Perm (Fin (caps N m i)) →* Perm (Fin N) where
  toFun q := embedOneDeck N 2 (caps N m) hs i q
  map_one' := mul_left_cancel (a := embedOneDeck N 2 (caps N m) hs i 1) (by rw [← embedOneDeck_mul, one_mul, mul_one])
  map_mul' a b := embedOneDeck_mul N 2 (caps N m) hs i a b

/-- The pile of a place. -/
def half (N m : ℕ) (x : Fin N) : Fin 2 := if (x : ℕ) < m then 0 else 1

lemma half_posn (hm : m ≤ N) (v : Fin 2) (j : Fin (caps N m v)) : half N m (posn hs v j) = v := by
  have : (posn hs v j : ℕ) = prefixCap 2 (caps N m) v + j := rfl
  have lt := j.isLt
  fin_cases v
  · have p : prefixCap 2 (caps N m) 0 = 0 := by simp [prefixCap]
    have lt : (j : ℕ) < m := lt
    simp only [half]; simp_all
  · have p : prefixCap 2 (caps N m) 1 = m := by simp [prefixCap]
    simp only [half]; simp_all

/-- A phase of riffles, as weights. -/
lemma phase_reorder (r : ℕ × ℕ) (G : Deck N → ℝ) (σ : Deck N) :
    ex (phaseKernel hs r σ) G = reorder (pile hs 0) (dens _ r.1) (reorder (pile hs 1) (dens _ r.2) G) σ := by
  simp only [phaseKernel, ex_comp, passes, ex_map, ex_dens]; rfl

lemma ideal_evenly (G : Deck N → ℝ) (σ : Deck N) :
    ex (pileIdealProtocol N 2 (caps N m) hs σ) G = mixPile (pile hs 0) (mixPile (pile hs 1) G) σ := by
  rw [ideal_eq_mix]; simp only [mix, mixPile, reorder, one_mul]; rfl

/-- The same by permutations that keep the piles. -/
lemma ideal_mean (hm : m ≤ N) (G : Deck N → ℝ) (σ : Deck N) :
    mixPile (pile hs 0) (mixPile (pile hs 1) G) σ = mean (half N m) (fun σ => G σ⁻¹) σ⁻¹ := by
  rw [← ideal_evenly, ← ideal_eq hs (half_posn hs hm) G σ, ex_protocol]
  change _ = ex (sweep _ [0, 1] σ) _
  simp only [sweep, ex_comp, FiniteKernel.comp_id_right]

/-- It does not see how the piles are ordered. -/
def Blind (m : ℕ) (F : Deck N → ℝ) : Prop := ∀ τ : Perm (Fin N), (∀ x : Fin N, m ≤ x → m ≤ (τ x : ℕ)) → ∀ σ, F (σ * τ) = F σ

lemma blind_ideal (hm : m ≤ N) (G : Deck N → ℝ) : Blind m (mixPile (pile hs 0) (mixPile (pile hs 1) G)) := fun τ hτ σ => by
  obtain ⟨a, b, rfl⟩ := exists_both hs hm τ hτ
  have comm : ∀ p q, pile hs 0 p * pile hs 1 q = pile hs 1 q * pile hs 0 p := embed_comm hs hm
  change mixPile _ _ (σ * (pile hs 0 a * pile hs 1 b)) = _
  rw [comm, ← mul_assoc, even_turn, mixPile, mixPile, reorder_comm comm]
  exact even_turn _ σ b

/-- Bounds for the three parts of the certificate: `X` for the first phase and its exchange `T₁`, `l` for the second exchange `T₂`, `ν` for the last phase.
The piles have `m₀`, `m₁` and `m₂` cards on top in the three phases; `t₀` and `t₁` say where the first exchange cuts them. -/
structure Ends (N m₀ m₁ m₂ t₀ t₁ a c : ℕ) (h₀ : m₀ ≤ N) (h₂ : m₂ ≤ N) (T₁ T₂ : Perm (Fin N)) (X l ν : ℝ) : Prop where
  first : (avg fun p => folded (slices m₀ t₀) (dens m₀ a) p ^ 2) * (avg fun p => folded (slices (N - m₀) t₁) (dens (N - m₀) a) p ^ 2) *
    crowd (half N m₀) (half N m₁) T₁⁻¹ ≤ X
  X1 : 1 < X
  part₀ : ∀ q ∈ slices m₀ t₀, ∀ x : Fin N, m₁ ≤ x → m₁ ≤ (T₁⁻¹ (pile (twoPilePartition_sum N m₀ h₀) 0 q (T₁ x)) : ℕ)
  part₁ : ∀ q ∈ slices (N - m₀) t₁, ∀ x : Fin N, m₁ ≤ x → m₁ ≤ (T₁⁻¹ (pile (twoPilePartition_sum N m₀ h₀) 1 q (T₁ x)) : ℕ)
  route : ∀ f, size (passOver (half N m₁) (half N m₂) T₂⁻¹ f) ^ 2 ≤ l * size f ^ 2
  l0 : 0 ≤ l
  ν0 : 0 ≤ ν
  ν1 : ν ≤ 1
  last : ∀ i, Keeps (pile (N := N) (m := m₂) (twoPilePartition_sum N m₂ h₂) i) (dens _ c) ν

variable {m₀ m₁ m₂ t₀ t₁ a c : ℕ} {h₀ : m₀ ≤ N} {h₂ : m₂ ≤ N} {T₁ T₂ : Perm (Fin N)} {X l ν : ℝ}

lemma size_inv (G : Deck N → ℝ) : size (fun σ => G σ⁻¹) = size G := by
  unfold size; exact congrArg _ (avg_equiv (Equiv.inv _) fun σ => G σ ^ 2)

lemma avg_turn (T : Perm (Fin N)) (G : Deck N → ℝ) : (avg fun σ => G (σ * T)) = avg G := avg_equiv (Equiv.mulRight T) G

/-- **The first phase and its exchange**, for statistics that do not see the order inside the piles. -/
lemma Ends.front (E : Ends N m₀ m₁ m₂ t₀ t₁ a c h₀ h₂ T₁ T₂ X l ν) {F : Deck N → ℝ} (hF : Blind m₁ F) (σ : Deck N) :
    ex (phaseKernel (twoPilePartition_sum N m₀ h₀) (a, a) σ) (fun y => F (y * T₁)) ^ 2 ≤ X * size F ^ 2 := by
  have hs := twoPilePartition_sum N m₀ h₀
  have through : ∀ (σ : Deck N) (π : Perm (Fin N)), (∀ x : Fin N, m₁ ≤ x → m₁ ≤ (T₁⁻¹ (π (T₁ x)) : ℕ)) → F (σ * π * T₁) = F (σ * T₁) := fun σ π h => by
    have := hF (T₁⁻¹ * π * T₁) h (σ * T₁)
    rwa [show σ * T₁ * (T₁⁻¹ * π * T₁) = σ * π * T₁ by group] at this
  have fold := fold_sq (ι₀ := pile hs 0) (ι₁ := pile hs 1) (embed_comm hs h₀) (W₀ := slices m₀ t₀) (W₁ := slices (N - m₀) t₁) (f := fun y => F (y * T₁))
    (fun σ x hx => through σ _ (E.part₀ x hx)) (fun σ x hx => through σ _ (E.part₁ x hx)) (dens _ a) (dens _ a) σ
  rw [phase_reorder]
  refine fold.trans ?_
  have sq : mixPile (pile hs 0) (mixPile (pile hs 1) fun y => F (y * T₁) ^ 2) σ ≤ crowd (half N m₀) (half N m₁) T₁⁻¹ * size F ^ 2 := by
    rw [ideal_mean hs h₀]
    have col : Coloured (half N m₁) fun σ => F σ⁻¹ ^ 2 := fun π hπ σ => by
      have := hF π⁻¹ (fun x hx => by
        have h := hπ (π⁻¹ x)
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h
        by_contra c
        simp only [half] at h
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h
        exact absurd h (by decide)) σ⁻¹
      change F (π * σ)⁻¹ ^ 2 = _
      rw [mul_inv_rev, this]
    have := carry_le_two (u := half N m₀) (κ := T₁⁻¹) col (fun _ => sq_nonneg _) σ⁻¹
    rw [size_sq, ← avg_equiv (Equiv.inv _) fun σ => F σ ^ 2]
    refine le_trans (le_of_eq ?_) this
    refine congrArg (fun G => mean (half N m₀) G σ⁻¹) (funext fun σ => ?_)
    change F (σ⁻¹ * T₁) ^ 2 = F (T₁⁻¹ * σ)⁻¹ ^ 2
    rw [mul_inv_rev, inv_inv]
  refine (mul_le_mul_of_nonneg_left sq (mul_nonneg (avg_sq_nonneg _) (avg_sq_nonneg _))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right E.first (sq_nonneg _)

/-- For a statistic of mean 0 the uniform part drops out. -/
lemma Ends.front_zero (E : Ends N m₀ m₁ m₂ t₀ t₁ a c h₀ h₂ T₁ T₂ X l ν) {F : Deck N → ℝ} (hF : Blind m₁ F) (F0 : avg F = 0) (σ : Deck N) :
    ex (phaseKernel (twoPilePartition_sum N m₀ h₀) (a, a) σ) (fun y => F (y * T₁)) ^ 2 ≤ (X - 1) * size F ^ 2 := by
  set L := ex (phaseKernel (twoPilePartition_sum N m₀ h₀) (a, a) σ) fun y => F (y * T₁) with hL
  have X1 := E.X1
  set s := L / (X - 1) with hsd
  have main := E.front (F := fun σ => F σ + s) (fun τ hτ σ => by simp only [hF τ hτ σ]) σ
  rw [ex_add, ex_const, ← hL] at main
  have sz : size (fun σ => F σ + s) ^ 2 = size F ^ 2 + s ^ 2 := by
    rw [size_sq, size_sq]
    have : ∀ σ, (F σ + s) ^ 2 = F σ ^ 2 + (2 * s * F σ + s ^ 2) := fun σ => by ring
    simp only [this, avg_add, avg_mul, F0, avg_same]; ring
  rw [sz] at main
  have e : L = s * (X - 1) := by rw [hsd]; field_simp [(sub_pos.mpr X1).ne']
  have Xp : 0 < X := by linarith
  refine le_of_mul_le_mul_left ?_ Xp
  rw [e] at main ⊢
  have := mul_le_mul_of_nonneg_left main (sub_nonneg.mpr X1.le)
  nlinarith

/-- **What the last phase and its exchange leave** behind a perfect mix. -/
lemma Ends.back (E : Ends N m₀ m₁ m₂ t₀ t₁ a c h₀ h₂ T₁ T₂ X l ν) (h₁ : m₁ ≤ N) {g : Deck N → ℝ} (g0 : avg g = 0) :
    size (mixPile (pile (twoPilePartition_sum N m₁ h₁) 0) (mixPile (pile (twoPilePartition_sum N m₁ h₁) 1) fun y =>
      ex (phaseKernel (twoPilePartition_sum N m₂ h₂) (c, c) (y * T₂)) g)) ^ 2 ≤ (l + ν) * size g ^ 2 := by
  have hs' := twoPilePartition_sum N m₁ h₁
  have hs := twoPilePartition_sum N m₂ h₂
  let P' : (Deck N → ℝ) → Deck N → ℝ := fun G => mixPile (pile hs' 0) (mixPile (pile hs' 1) G)
  let P : (Deck N → ℝ) → Deck N → ℝ := fun G => mixPile (pile hs 0) (mixPile (pile hs 1) G)
  have comm : ∀ p q, pile hs 0 p * pile hs 1 q = pile hs 1 q * pile hs 0 p := embed_comm hs h₂
  have smaller : ∀ G, size (P' G) ^ 2 ≤ size G ^ 2 := fun G => by
    have a := size_even (ι := pile hs' 0) (mixPile (pile hs' 1) G)
    have b := size_even (ι := pile hs' 1) G
    have := sq_nonneg (size fun σ => mixPile (pile hs' 1) G σ - mixPile (pile hs' 0) (mixPile (pile hs' 1) G) σ)
    have := sq_nonneg (size fun σ => G σ - mixPile (pile hs' 1) G σ)
    change size (mixPile _ _) ^ 2 ≤ _
    linarith
  let A : Deck N → ℝ := reorder (pile hs 0) (dens _ c) (reorder (pile hs 1) (dens _ c) g)
  have err := two_norm comm E.ν1 (E.last 0) (E.last 1) g
  have parts : size g ^ 2 = size (P g) ^ 2 + size (fun σ => g σ - P g σ) ^ 2 := by
    have o : (avg fun σ => P g σ * (g σ - P g σ)) = 0 := by
      have e₁ : mixPile (pile hs 0) (fun σ => g σ - P g σ) = fun σ => mixPile (pile hs 0) g σ - P g σ := by
        refine (reorder_sub _ _ _).trans (funext fun σ => congrArg _ ?_)
        exact (reorder_even _ _ σ).trans (by rw [avg_same, one_mul])
      have x := even_symm (ι := pile hs 0) (mixPile (pile hs 1) g) fun σ => g σ - P g σ
      rw [e₁] at x
      have turn : P g = mixPile (pile hs 1) (mixPile (pile hs 0) g) := reorder_comm comm _ _ g
      have y := even_symm (ι := pile hs 1) (mixPile (pile hs 0) g) fun σ => mixPile (pile hs 0) g σ - P g σ
      have z : mixPile (pile hs 1) (fun σ => mixPile (pile hs 0) g σ - P g σ) = fun _ => 0 := by
        refine (reorder_sub _ _ _).trans (funext fun σ => sub_eq_zero.mpr ?_)
        rw [turn]; exact ((reorder_even _ _ σ).trans (by rw [avg_same, one_mul])).symm
      rw [z] at y
      change (avg fun σ => P g σ * _) = avg fun σ => P g σ * _ at x
      rw [x]
      conv_lhs => rw [turn]
      rw [turn] at y
      refine y.trans ?_
      simp only [mul_zero, avg_same]
    have : ∀ σ, g σ ^ 2 = P g σ ^ 2 + (g σ - P g σ) ^ 2 + 2 * (P g σ * (g σ - P g σ)) := fun σ => by ring
    simp only [size_sq]
    rw [show (avg fun σ => g σ ^ 2) = avg fun σ => P g σ ^ 2 + (g σ - P g σ) ^ 2 + 2 * (P g σ * (g σ - P g σ)) from congrArg avg (funext this),
      avg_add, avg_add, avg_mul, o]
    ring
  -- the part that a perfect last phase leaves
  have ideal : size (P' fun y => P g (y * T₂)) ^ 2 ≤ l * size (P g) ^ 2 := by
    let f : Perm (Fin N) → ℝ := fun σ => P g σ⁻¹
    have fe : f = mean (half N m₂) fun σ => g σ⁻¹ := funext fun σ => by
      have := ideal_mean hs h₂ g σ⁻¹; rwa [inv_inv] at this
    have f0 : avg f = 0 := by rw [fe, avg_mean, ← g0]; exact avg_equiv (Equiv.inv _) g
    have e : (fun σ => (P' fun y => P g (y * T₂)) σ⁻¹) = passOver (half N m₁) (half N m₂) T₂⁻¹ f := funext fun σ => by
      have a := ideal_mean hs' h₁ (fun y => P g (y * T₂)) σ⁻¹
      rw [inv_inv] at a
      change mixPile _ _ σ⁻¹ = _
      rw [a, passOver_apply, f0, sub_zero, mean_of_coloured (f := f) (fe ▸ mean_coloured _)]
      refine congrArg (fun G => mean (half N m₁) G σ) (funext fun σ => ?_)
      change P g (σ⁻¹ * T₂) = P g (T₂⁻¹ * σ)⁻¹
      rw [mul_inv_rev, inv_inv]
    rw [← size_inv, e, ← size_inv (P g)]
    exact E.route f
  have rest : size (P' fun y => A (y * T₂) - P g (y * T₂)) ^ 2 ≤ ν * size (fun σ => g σ - P g σ) ^ 2 := by
    refine (smaller _).trans ?_
    rw [size_turn (fun σ => A σ - P g σ) T₂]
    exact err
  have sum : ∀ σ, (P' fun y => ex (phaseKernel hs (c, c) (y * T₂)) g) σ = (P' fun y => P g (y * T₂)) σ + (P' fun y => A (y * T₂) - P g (y * T₂)) σ := fun σ => by
    simp only [phase_reorder, P']
    rw [← congrFun (reorder_add (ι := pile hs' 0) _ _ _) σ]
    refine congrFun (congrArg _ (funext fun τ => ?_)) σ
    rw [← congrFun (reorder_add (ι := pile hs' 1) _ _ _) τ]
    refine congrFun (congrArg _ (funext fun υ => ?_)) τ
    change A (υ * T₂) = _
    ring
  have tri := pow_le_pow_left₀ (size_nonneg _) (size_tri sum) 2
  refine tri.trans ((add_sq_le_mul ideal rest E.l0 E.ν0 (sq_nonneg _) (sq_nonneg _)).trans ?_)
  rw [← parts]

/-- It suffices to compare actual and uniform middle orders as observed
after the last exchange and riffles. The exchanges may change pile sizes. -/
theorem three_phases_after_last (E : Ends N m₀ m₁ m₂ t₀ t₁ a c h₀ h₂ T₁ T₂ X l ν) (h₁ : m₁ < N) {b : ℕ × ℕ}
    {M : ℝ} (middle : ∀ {g : Deck N → ℝ}, Within 1 g → ∀ σ,
      let G := fun τ => ex (phaseKernel (twoPilePartition_sum N m₂ h₂) (c, c) (τ * T₂)) g
      |ex (phaseKernel (twoPilePartition_sum N m₁ h₁.le) b σ) G -
        ex (pileIdealProtocol N 2 (caps N m₁) (twoPilePartition_sum N m₁ h₁.le) σ) G| ≤ M)
    {y : ℝ}
    (y0 : 0 ≤ y) (hy : (X - 1) * (l + ν) ≤ (2 * y) ^ 2) {g : Deck N → ℝ} (hg : Within 1 g) (σ : Deck N) :
    |ex (phaseKernel (twoPilePartition_sum N m₀ h₀) (a, a) σ) (fun σ => ex (phaseKernel (twoPilePartition_sum N m₁ h₁.le) b (σ * T₁)) fun σ =>
      ex (phaseKernel (twoPilePartition_sum N m₂ h₂) (c, c) (σ * T₂)) g) - avg g| ≤ M + y := by
  have hs := twoPilePartition_sum N m₁ h₁.le
  have hs₂ := twoPilePartition_sum N m₂ h₂
  let G : Deck N → ℝ := fun σ => ex (phaseKernel hs₂ (c, c) (σ * T₂)) g
  let I : Deck N → ℝ := fun σ => ex (pileIdealProtocol N 2 (caps N m₁) hs σ) G
  have mid : ∀ σ, |ex (phaseKernel hs b σ) G - I σ| ≤ M := middle hg
  -- the rest has mean 0
  let g₁ : Deck N → ℝ := fun σ => g σ - avg g
  have g₁0 : avg g₁ = 0 := by simp only [g₁]; rw [avg_sub, avg_same, sub_self]
  let F : Deck N → ℝ := mixPile (pile hs 0) (mixPile (pile hs 1) fun y => ex (phaseKernel hs₂ (c, c) (y * T₂)) g₁)
  have FI : ∀ σ, F σ = I σ - avg g := fun σ => by
    have p : ∀ y, ex (phaseKernel hs₂ (c, c) (y * T₂)) g₁ = G y - avg g := fun y =>
      (ex_sub _ g fun _ => avg g).symm.trans (by rw [ex_const])
    simp only [F, I, p]
    rw [← ideal_evenly]
    exact (ex_sub _ G fun _ => avg g).symm.trans (by rw [ex_const])
  have F0 : avg F = 0 := by
    simp only [funext FI]
    rw [avg_sub, avg_same]
    have a : avg I = avg G := by simp only [I, ex_protocol]; exact (avg_ideal hs 0 _).trans (avg_ideal hs 1 G)
    have b : avg G = avg g := by
      simp only [G]
      rw [avg_turn T₂ fun σ => ex (phaseKernel hs₂ (c, c) σ) g]
      simp only [phaseKernel, ex_comp]
      exact (avg_passes hs₂ 0 c _).trans (avg_passes hs₂ 1 c _)
    rw [a, b, sub_self]
  have size₁ : size g₁ ^ 2 ≤ 1 / 4 := by
    obtain ⟨lo, h⟩ := hg
    have e : size g₁ ^ 2 = (avg fun σ => g σ ^ 2) - avg g ^ 2 := by
      rw [size_sq]
      have : ∀ σ, g₁ σ ^ 2 = g σ ^ 2 + (-(2 * avg g) * g σ + avg g ^ 2) := fun σ => by simp only [g₁]; ring
      simp only [this]
      rw [avg_add, avg_add, avg_mul, avg_same]; ring
    have a := avg_le_avg fun σ => show g σ ^ 2 ≤ (2 * lo + 1) * g σ + -(lo * (lo + 1)) by
      nlinarith [mul_nonneg (sub_nonneg.mpr (h σ).1) (sub_nonneg.mpr (h σ).2)]
    rw [avg_add, avg_mul, avg_same] at a
    rw [e]; nlinarith [sq_nonneg (avg g - lo - 1 / 2)]
  set first := phaseKernel (twoPilePartition_sum N m₀ h₀) (a, a) σ
  have ends : |ex first fun y => F (y * T₁)| ≤ y := by
    refine abs_le_of_sq_le_sq ?_ y0
    refine (E.front_zero (blind_ideal hs h₁.le _) F0 σ).trans ?_
    have s := (E.back h₁.le g₁0).trans (mul_le_mul_of_nonneg_left size₁ (add_nonneg E.l0 E.ν0))
    have := mul_le_mul_of_nonneg_left s (sub_nonneg.mpr E.X1.le)
    linarith
  have split : ex first (fun y => ex (phaseKernel hs b (y * T₁)) G) - avg g =
      ex first (fun y => ex (phaseKernel hs b (y * T₁)) G - I (y * T₁)) + ex first fun y => F (y * T₁) := by
    rw [← ex_add]
    conv_lhs => rw [← ex_const first (avg g)]
    rw [ex_sub]
    refine congrArg _ (funext fun y => ?_)
    rw [FI]; ring
  change |ex first (fun y => ex (phaseKernel hs b (y * T₁)) G) - avg g| ≤ _
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add (abs_ex_le _ fun y => mid (y * T₁)) ends)

/-- **Riffle two piles, exchange, riffle, exchange, riffle**: the distance from uniform.  The exchanges may be uneven and change the sizes of the piles. -/
theorem three_phases_of_middle (E : Ends N m₀ m₁ m₂ t₀ t₁ a c h₀ h₂ T₁ T₂ X l ν) (h₁ : m₁ < N) {b : ℕ × ℕ}
    {M : ℝ} (middle : ∀ {G : Deck N → ℝ}, Within 1 G → ∀ σ,
      |ex (phaseKernel (twoPilePartition_sum N m₁ h₁.le) b σ) G -
        ex (pileIdealProtocol N 2 (caps N m₁) (twoPilePartition_sum N m₁ h₁.le) σ) G| ≤ M)
    {y : ℝ}
    (y0 : 0 ≤ y) (hy : (X - 1) * (l + ν) ≤ (2 * y) ^ 2) {g : Deck N → ℝ} (hg : Within 1 g) (σ : Deck N) :
    |ex (phaseKernel (twoPilePartition_sum N m₀ h₀) (a, a) σ) (fun σ => ex (phaseKernel (twoPilePartition_sum N m₁ h₁.le) b (σ * T₁)) fun σ =>
      ex (phaseKernel (twoPilePartition_sum N m₂ h₂) (c, c) (σ * T₂)) g) - avg g| ≤ M + y := by
  refine three_phases_after_last E h₁ (b := b) ?_ y0 hy hg σ
  intro f hf τ
  exact middle ((hf.ex (phaseKernel (twoPilePartition_sum N m₂ h₂) (c, c))).comp
    fun ρ => ρ * T₂) τ

/-- The sum of the two local distances always suffices for the middle. -/
theorem three_phases (E : Ends N m₀ m₁ m₂ t₀ t₁ a c h₀ h₂ T₁ T₂ X l ν) (h₁ : m₁ < N) (h₁' : 0 < m₁) {b : ℕ × ℕ} {y : ℝ}
    (y0 : 0 ≤ y) (hy : (X - 1) * (l + ν) ≤ (2 * y) ^ 2) {g : Deck N → ℝ} (hg : Within 1 g) (σ : Deck N) :
    |ex (phaseKernel (twoPilePartition_sum N m₀ h₀) (a, a) σ) (fun σ => ex (phaseKernel (twoPilePartition_sum N m₁ h₁.le) b (σ * T₁)) fun σ =>
      ex (phaseKernel (twoPilePartition_sum N m₂ h₂) (c, c) (σ * T₂)) g) - avg g| ≤ (phaseTV N m₁ b : ℚ) + y := by
  refine three_phases_of_middle E h₁ (b := b) ?_ y0 hy hg σ
  intro G hG τ
  simpa using phase_near h₁ h₁' (twoPilePartition_sum N m₁ h₁.le) b G 1 hG τ

end Shufflemath.HumanTime
