module

public import Shufflemath.HumanTime.Damping
public import Shufflemath.HumanTime.Reversal
public import Shufflemath.FiniteDeck.TwoPileIdealLeg

@[expose] public section

/-!
# A deck in two piles

`halves` is a deck of `N` cards in piles of `m` and `N - m`.  A phase riffles both piles;
it is close to making both uniform (`phase_near`), and closer still behind an ideal round
(`phase_turned`): the slices such a round leaves may be turned around, so the riffle errors
mostly cancel.
-/

namespace Shufflemath.HumanTime

open Function Equiv FiniteDeck

/-! ### Expectations through kernels -/

section Kernels

variable {α β : Type*} [Fintype α] [Fintype β]

lemma ex_apply (μ : Dist α) (K : FiniteKernel α β) (g : β → ℝ) :
    ex (FiniteKernel.apply μ K) g = ex μ fun x => ex (K x) g := by
  classical
  simp only [ex, FiniteKernel.apply_mass, Finset.mul_sum]
  push_cast
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma ex_pointMass (x : α) (g : α → ℝ) : ex (Dist.pointMass x) g = g x := by
  classical
  rw [ex, Finset.sum_eq_single x] <;> simp +contextual [Dist.mass_pointMass]

lemma ex_comp (K L : FiniteKernel α α) (x : α) (g : α → ℝ) :
    ex (FiniteKernel.comp K L x) g = ex (K x) fun y => ex (L y) g :=
  ex_apply (K x) L g

end Kernels

/-! ### Two piles holding a deck -/

variable {ι : Type*} [DecidableEq ι] {N m k : ℕ} {a b c d : ι}

/-- The top `m` cards of the deck in slot `a`, the others in slot `b`. -/
def halves (hm : m ≤ N) (a b : ι) (σ : Deck N) : ι → List ℕ :=
  update (onePile a (List.ofFn fun i : Fin m => (σ (Fin.castLE hm i) : ℕ))) b
    (List.ofFn fun j : Fin (N - m) => (σ ⟨m + j, by omega⟩ : ℕ))

/-- The two pile sizes. -/
abbrev caps (N m : ℕ) : Fin 2 → ℕ := fun i => if i = 0 then m else N - m

lemma embed_left (hs : ∑ i, caps N m i = N) (σ : Perm (Fin (caps N m 0))) (i : Fin m) (hm : m ≤ N) :
    embedOneDeck N 2 (caps N m) hs 0 σ (Fin.castLE hm i) = Fin.castLE hm (σ i) := by
  have e : ∀ y : Fin (caps N m 0),
      (blockEnumeration N 2 (caps N m) hs 0 y).val = Fin.castLE hm y := fun y =>
    Fin.ext (show prefixCap 2 (caps N m) 0 + y.val = y.val by simp [prefixCap])
  have := embedOneDeck_eval_subtype N 2 (caps N m) hs 0 σ i
  rwa [e, e] at this

lemma embed_right (hs : ∑ i, caps N m i = N) (σ : Perm (Fin (N - m))) (j : Fin (N - m)) (hm : m ≤ N) :
    embedOneDeck N 2 (caps N m) hs 1 σ ⟨m + j, by omega⟩ = ⟨m + σ j, by omega⟩ := by
  have e : ∀ y : Fin (N - m), (blockEnumeration N 2 (caps N m) hs 1 y).val =
      ⟨m + y, by omega⟩ := fun y =>
    Fin.ext (show prefixCap 2 (caps N m) 1 + y.val = m + y.val by simp [prefixCap])
  have := embedOneDeck_eval_subtype N 2 (caps N m) hs 1 σ j
  rwa [e, e] at this

lemma embed_left_right (hs : ∑ i, caps N m i = N) (σ : Perm (Fin (caps N m 0))) (j : Fin (N - m)) (hm : m ≤ N) :
    embedOneDeck N 2 (caps N m) hs 0 σ ⟨m + j, by omega⟩ = ⟨m + j, by omega⟩ :=
  embedOneDeck_not_block N 2 (caps N m) hs 0 σ _ 1 (by decide)
    ((memBlockCap_iff ..).2 (by
      simp only [prefixCap]; simp; show m ≤ m + j.val ∧ m + j.val < m + (N - m); omega))

lemma embed_right_left (hs : ∑ i, caps N m i = N) (σ : Perm (Fin (caps N m 1))) (i : Fin m) (hm : m ≤ N) :
    embedOneDeck N 2 (caps N m) hs 1 σ (Fin.castLE hm i) = Fin.castLE hm i :=
  embedOneDeck_not_block N 2 (caps N m) hs 1 σ _ 0 (by decide)
    ((memBlockCap_iff ..).2 (by simp [prefixCap]; exact i.isLt))

/-! ### One phase -/

variable {f : (ι → List ℕ) → ℝ}

lemma ex_ideal {p : ℕ} {n : Fin p → ℕ} (hs) (i : Fin p) (σ : Deck N) (G : Deck N → ℝ) :
    ex (pileIdealKernel N p n hs i σ) G = avg fun q => G ((embedOneDeck N p n hs i q).trans σ) := by
  rw [pileIdealKernel, permutationActionKernel_eq_map, ex_map, pileIdealNoise, ex_map, ex_uniform,
    avg]

/-- `r` passes over pile `i`, as a move on decks. -/
noncomputable def passes (hs : ∑ i, caps N m i = N) (i : Fin 2) (r : ℕ) :
    FiniteKernel (Deck N) (Deck N) := fun σ =>
  (powConv (singleRiffleLaw (caps N m i)) r).map fun q =>
    (embedOneDeck N 2 (caps N m) hs i q).trans σ

lemma left_eq (hab : a ≠ b) (hm : m ≤ N) (hs : ∑ i, caps N m i = N) (r : ℕ) (σ : Deck N) :
    Script.expect (List.replicate r (.riffle a)) f (halves hm a b σ) =
      ex (passes hs 0 r σ) fun τ => f (halves hm a b τ) := by
  rw [expect_passes a r f (halves hm a b σ) (fun i : Fin m => (σ (Fin.castLE hm i) : ℕ))
    (by rw [halves, update_of_ne hab, onePile_same]), passes, ex_map]
  congr 1; funext q; congr 1
  rw [halves, halves, onePile, onePile, update_comm hab.symm, update_idem]
  congr 1
  · congr 1; congr 1; funext i
    exact (congrArg (fun x => (σ x : ℕ)) (embed_left hs q i hm)).symm
  · congr 1; funext j
    exact (congrArg (fun x => (σ x : ℕ)) (embed_left_right hs q j hm)).symm

lemma right_eq (hm : m ≤ N) (hs : ∑ i, caps N m i = N) (r : ℕ) (σ : Deck N) :
    Script.expect (List.replicate r (.riffle b)) f (halves hm a b σ) =
      ex (passes hs 1 r σ) fun τ => f (halves hm a b τ) := by
  rw [expect_passes b r f (halves hm a b σ) (fun j : Fin (N - m) => (σ ⟨m + j, by omega⟩ : ℕ))
    (by rw [halves, update_self]), passes, ex_map]
  congr 1; funext q; congr 1
  rw [halves, halves, update_idem]
  congr 1
  · congr 1; congr 1; funext i
    exact (congrArg (fun x => (σ x : ℕ)) (embed_right_left hs q i hm)).symm
  · congr 1; funext j
    exact (congrArg (fun x => (σ x : ℕ)) (embed_right hs q j hm)).symm

lemma passes_near (hs : ∑ i, caps N m i = N) (i : Fin 2) (hi : 0 < caps N m i) (r : ℕ) (G : Deck N → ℝ) (w : ℝ)
    (hG : Within w G) (σ : Deck N) :
    |ex (passes hs i r σ) G - ex (pileIdealKernel N 2 (caps N m) hs i σ) G| ≤
      w * (rifflePassTV (caps N m i) r : ℚ) := by
  rw [passes, ex_map, ex_ideal, rifflePassTV_eq_tv _ hi r]
  exact abs_ex_sub_avg_le _ (hG.comp _)

/-- Reordering positions at random keeps the uniform law. -/
lemma avg_act {β : Type*} [Fintype β] (p : Dist β) (E : β → Perm (Fin N)) (G : Deck N → ℝ) :
    avg (fun σ : Deck N => ex p fun q => G ((E q).trans σ)) = avg G := by
  have one : ∀ q, ∑ σ : Deck N, G ((E q).trans σ) = ∑ σ, G σ := fun q =>
    Equiv.sum_comp (Equiv.mulRight (E q)) G
  simp only [avg, ex]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, one]
  rw [← Finset.sum_mul, sum_mass, one_mul]

lemma avg_passes (hs : ∑ i, caps N m i = N) (i : Fin 2) (r : ℕ) (G : Deck N → ℝ) :
    avg (fun σ => ex (passes (m := m) hs i r σ) G) = avg G := by
  simp only [passes, ex_map]; exact avg_act _ _ G

lemma avg_ideal (hs : ∑ i, caps N m i = N) (i : Fin 2) (G : Deck N → ℝ) :
    avg (fun σ => ex (pileIdealKernel N 2 (caps N m) hs i σ) G) = avg G := by
  simp only [pileIdealKernel, permutationActionKernel_eq_map, ex_map]; exact avg_act _ _ G

/-- Riffle both piles, `r.1` and `r.2` times. -/
def phase (a b : ι) (r : ℕ × ℕ) : Script ι :=
  List.replicate r.1 (.riffle a) ++ List.replicate r.2 (.riffle b)

noncomputable def phaseKernel (hs : ∑ i, caps N m i = N) (r : ℕ × ℕ) :
    FiniteKernel (Deck N) (Deck N) := FiniteKernel.comp (passes hs 0 r.1) (passes hs 1 r.2)

/-- Distance of one phase from uniform piles. -/
def phaseTV (N m : ℕ) (r : ℕ × ℕ) : ℚ := rifflePassTV m r.1 + rifflePassTV (N - m) r.2

lemma phase_eq (hab : a ≠ b) (hm : m ≤ N) (hs : ∑ i, caps N m i = N) (r : ℕ × ℕ) (σ : Deck N) :
    (phase a b r).expect f (halves hm a b σ) =
      ex (phaseKernel hs r σ) fun τ => f (halves hm a b τ) := by
  rw [phase, Script.expect_append, left_eq hab hm hs, phaseKernel, ex_comp]
  congr 1; funext τ
  exact right_eq hm hs r.2 τ

lemma ex_protocol (hs : ∑ i, caps N m i = N) (σ : Deck N) (G : Deck N → ℝ) :
    ex (pileIdealProtocol N 2 (caps N m) hs σ) G =
      ex (pileIdealKernel N 2 (caps N m) hs 0 σ) fun τ =>
        ex (pileIdealKernel N 2 (caps N m) hs 1 τ) G := by
  change ex (FiniteKernel.comp _ (FiniteKernel.comp _ FiniteKernel.identity) σ) _ = _
  rw [FiniteKernel.comp_id_right, ex_comp]; rfl

lemma phase_near (hm : m < N) (h0m : 0 < m) (hs : ∑ i, caps N m i = N) (r : ℕ × ℕ) (G : Deck N → ℝ) (w : ℝ)
    (hG : Within w G) (σ : Deck N) :
    |ex (phaseKernel hs r σ) G - ex (pileIdealProtocol N 2 (caps N m) hs σ) G| ≤
      w * (phaseTV N m r : ℚ) := by
  rw [phaseKernel, ex_comp, ex_protocol, phaseTV]
  have x := abs_ex_sub_le (passes hs 0 r.1 σ)
    (passes_near hs 1 (show 0 < N - m by omega) r.2 G w hG)
  have y := passes_near hs 0 (show 0 < m from h0m) r.1 _ w
    (hG.ex (pileIdealKernel N 2 (caps N m) hs 1)) σ
  push_cast
  refine (abs_sub_le _ _ _).trans ((add_le_add x y).trans (le_of_eq ?_))
  change w * (rifflePassTV (N - m) r.2 : ℚ) + w * (rifflePassTV m r.1 : ℚ) = _
  ring

/-! ### Uniform piles absorb -/

/-- Average over all orders of one pile. -/
noncomputable def mix (hs : ∑ i, caps N m i = N) (i : Fin 2) (G : Deck N → ℝ) (σ : Deck N) : ℝ :=
  avg fun q => G ((embedOneDeck N 2 (caps N m) hs i q).trans σ)

lemma avg_mul_left {s : ℕ} (p : Perm (Fin s)) (g : Perm (Fin s) → ℝ) :
    avg (fun q => g (p * q)) = avg g := by
  rw [avg, avg]; exact congrArg (· / _) (Equiv.sum_comp (Equiv.mulLeft p) g)

lemma avg_mul_right {s : ℕ} (p : Perm (Fin s)) (g : Perm (Fin s) → ℝ) :
    avg (fun q => g (q * p)) = avg g := by
  rw [avg, avg]; exact congrArg (· / _) (Equiv.sum_comp (Equiv.mulRight p) g)

lemma avg_const {s : ℕ} (x : ℝ) : avg (fun _ : Perm (Fin s) => x) = x := by
  have : (Fintype.card (Perm (Fin s)) : ℝ) ≠ 0 := by positivity
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

variable (hs : ∑ i, caps N m i = N)

/-- A permutation that fixes the second pile reorders the first. -/
lemma exists_left (hm : m ≤ N) (π : Perm (Fin N)) (h : ∀ x : Fin N, m ≤ x → π x = x) :
    ∃ q, embedOneDeck N 2 (caps N m) hs 0 q = π := by
  have low : ∀ x : Fin N, (x : ℕ) < m → (π x : ℕ) < m := fun x hx => by
    by_contra c
    have := π.injective (h (π x) (by omega))
    omega
  let f : Fin m → Fin m := fun i => ⟨π (Fin.castLE hm i), low _ i.isLt⟩
  have inj : Injective f := fun i j e => by
    have v : (f i : ℕ) = f j := congrArg Fin.val e
    have : π (Fin.castLE hm i) = π (Fin.castLE hm j) := Fin.ext v
    simpa using π.injective this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  ext x
  by_cases hx : (x : ℕ) < m
  · exact congrArg Fin.val (embed_left hs _ ⟨x, hx⟩ hm)
  · have e : x = ⟨m + (⟨x - m, by omega⟩ : Fin (N - m)), by simp; omega⟩ := by
      ext; simp; omega
    rw [h x (by omega), e, embed_left_right hs _ _ hm]

lemma ideal_eq_mix (G : Deck N → ℝ) (σ : Deck N) :
    ex (pileIdealProtocol N 2 (caps N m) hs σ) G = mix hs 0 (mix hs 1 G) σ := by
  change ex (FiniteKernel.comp _ (FiniteKernel.comp _ FiniteKernel.identity) σ) _ = _
  rw [FiniteKernel.comp_id_right, ex_comp]
  refine (ex_ideal hs 0 σ _).trans (congrArg avg (funext fun q => ex_ideal hs 1 _ G))

lemma mix_idem (i : Fin 2) (G : Deck N → ℝ) : mix hs i (mix hs i G) = mix hs i G := by
  funext σ
  simp only [mix]
  refine (congrArg avg (funext fun p => ?_)).trans (avg_const _)
  refine Eq.trans (congrArg avg (funext fun q => ?_)) (avg_mul_left p _)
  refine congrArg G ?_
  rw [embedOneDeck_mul]; rfl

/-- Reorderings of the two piles commute. -/
lemma embed_comm (hm : m ≤ N) (q p) : embedOneDeck N 2 (caps N m) hs 0 q * embedOneDeck N 2 (caps N m) hs 1 p =
    embedOneDeck N 2 (caps N m) hs 1 p * embedOneDeck N 2 (caps N m) hs 0 q := by
  ext x
  rw [Perm.mul_apply, Perm.mul_apply]
  by_cases hx : (x : ℕ) < m
  · have e : x = Fin.castLE hm ⟨x, hx⟩ := rfl
    rw [e, embed_right_left hs p _ hm, embed_left hs q _ hm, embed_right_left hs p _ hm]
  · have e : x = ⟨m + (⟨x - m, by omega⟩ : Fin (N - m)), by simp; omega⟩ := by
      ext; simp; omega
    rw [e, embed_left_right hs q _ hm, embed_right hs p _ hm, embed_left_right hs q _ hm]

lemma mix_comm (hm : m ≤ N) (G : Deck N → ℝ) : mix hs 0 (mix hs 1 G) = mix hs 1 (mix hs 0 G) := by
  funext σ
  simp only [mix, avg, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]
  congr 2
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  exact congrArg (fun π : Perm (Fin N) => G (σ * π)) (embed_comm hs hm q p)

/-! ### Turning slices -/

lemma exists_right (hm : m ≤ N) (π : Perm (Fin N)) (h : ∀ x : Fin N, m ≤ x → m ≤ (π x : ℕ)) :
    ∃ p, ∀ x : Fin N, m ≤ x → embedOneDeck N 2 (caps N m) hs 1 p x = π x := by
  let f : Fin (N - m) → Fin (N - m) := fun j =>
    ⟨π ⟨m + j, by omega⟩ - m, by have := (π ⟨m + j, by omega⟩).isLt; have := j.isLt; omega⟩
  have val : ∀ j, m + (f j : ℕ) = π ⟨m + j, by omega⟩ := fun j =>
    Nat.add_sub_cancel' (h ⟨m + j, by omega⟩ (Nat.le_add_right m j))
  have inj : Injective f := fun i j e => by
    have : π ⟨m + i, by omega⟩ = π ⟨m + j, by omega⟩ := Fin.ext (by rw [← val, ← val, e])
    have := congrArg Fin.val (π.injective this)
    exact Fin.ext (by simpa using this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun x hx => ?_⟩
  have e : x = ⟨m + (⟨x - m, by omega⟩ : Fin (N - m)), by simp; omega⟩ := by ext; simp; omega
  rw [e, embed_right hs _ _ hm]
  exact Fin.ext (val _)

/-- A permutation that keeps the piles apart reorders each of them. -/
lemma exists_both (hm : m ≤ N) (π : Perm (Fin N)) (h : ∀ x : Fin N, m ≤ x → m ≤ (π x : ℕ)) :
    ∃ q p, π = embedOneDeck N 2 (caps N m) hs 0 q * embedOneDeck N 2 (caps N m) hs 1 p := by
  obtain ⟨p, hp⟩ := exists_right hs hm π h
  obtain ⟨q, hq⟩ := exists_left hs hm (π * (embedOneDeck N 2 (caps N m) hs 1 p)⁻¹) fun x hx => by
    set y := (embedOneDeck N 2 (caps N m) hs 1 p)⁻¹ x with hy
    have xy : embedOneDeck N 2 (caps N m) hs 1 p y = x := by simp [hy]
    have : m ≤ (y : ℕ) := by
      by_contra c
      have low := embed_right_left hs p ⟨y, by omega⟩ hm
      have : x = y := xy.symm.trans low
      omega
    rw [Perm.mul_apply, ← hy, ← hp y this, xy]
  exact ⟨q, p, by rw [hq]; simp⟩

/-- An ideal round hides any reordering that keeps the piles apart. -/
lemma ideal_hides (hm : m ≤ N) {τ : Perm (Fin N)} (h : ∀ x : Fin N, m ≤ x → m ≤ (τ x : ℕ))
    (F : Deck N → ℝ) (σ : Deck N) :
    ex (pileIdealProtocol N 2 (caps N m) hs σ) (fun y => F (y * τ)) =
      ex (pileIdealProtocol N 2 (caps N m) hs σ) F := by
  obtain ⟨a, b, rfl⟩ := exists_both hs hm τ h
  rw [ideal_eq_mix, ideal_eq_mix]
  have inner : ∀ q, avg (fun p => F (σ * embedOneDeck N 2 (caps N m) hs 0 q *
      embedOneDeck N 2 (caps N m) hs 1 p *
        (embedOneDeck N 2 (caps N m) hs 0 a * embedOneDeck N 2 (caps N m) hs 1 b))) =
      avg fun p => F (σ * embedOneDeck N 2 (caps N m) hs 0 (q * a) *
        embedOneDeck N 2 (caps N m) hs 1 p) := fun q => by
    refine Eq.trans (congrArg avg (funext fun p => congrArg F ?_)) (avg_mul_right b
      fun p => F (σ * embedOneDeck N 2 (caps N m) hs 0 (q * a) * embedOneDeck N 2 (caps N m) hs 1 p))
    rw [embedOneDeck_mul, embedOneDeck_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (embedOneDeck N 2 (caps N m) hs 1 p), ← embed_comm hs hm a p]
    simp only [mul_assoc]
  exact (congrArg avg (funext inner)).trans (avg_mul_right a fun q => avg fun p =>
    F (σ * embedOneDeck N 2 (caps N m) hs 0 q * embedOneDeck N 2 (caps N m) hs 1 p))

/-- If a round hides `S E S`, only the average over `E` of an error behind `S` counts. -/
lemma hidden_error {P : Dist (Deck N)} {S E : Perm (Fin N)} (sq : S * S = 1)
    (hide : ∀ F : Deck N → ℝ, ex P (fun y => F (y * (S * E * S))) = ex P F) {d : Deck N → ℝ} {δ : ℝ}
    (h : ∀ σ, |d σ + d (σ * E)| ≤ 2 * δ) : |ex P fun y => d (y * S)| ≤ δ := by
  have two : 2 * ex P (fun y => d (y * S)) = ex P fun y => d (y * S) + d (y * S * E) := by
    have := hide fun y => d (y * S)
    have e : ∀ y : Deck N, y * (S * E * S) * S = y * S * E := fun y => by
      simp only [mul_assoc, sq, mul_one]
    simp only [e] at this
    rw [show (fun y => d (y * S) + d (y * S * E)) = fun y => d (y * S) - -d (y * S * E) from
      funext fun y => by ring, ← ex_sub]
    have neg : ex P (fun y => -d (y * S * E)) = -ex P fun y => d (y * S * E) := by simp [ex]
    rw [neg, this]; ring
  have := abs_ex_le P fun y => h (y * S)
  rw [← two, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  linarith

/-- The error of `r` passes over pile `i`. -/
noncomputable def passError (i : Fin 2) (r : ℕ) (G : Deck N → ℝ) (σ : Deck N) : ℝ :=
  ex (passes hs i r σ) G - ex (pileIdealKernel N 2 (caps N m) hs i σ) G

lemma passError_turned (i : Fin 2) (hi : 0 < caps N m i) {j : ℕ} {ρ : Perm (Fin (caps N m i))}
    (hρ : Involutive ρ) (hj : caps N m i - 1 ≤ (turned ρ).card + j) (r : ℕ) {G : Deck N → ℝ} {w : ℝ}
    (hG : Within w G) (σ : Deck N) :
    |passError hs i r G σ + passError hs i r G (σ * embedOneDeck N 2 (caps N m) hs i ρ)| ≤
      2 * (w * (turnedTV (caps N m i) j r : ℚ)) := by
  have move : ∀ q, (embedOneDeck N 2 (caps N m) hs i q).trans
      (σ * embedOneDeck N 2 (caps N m) hs i ρ) =
        (embedOneDeck N 2 (caps N m) hs i (ρ * q)).trans σ := fun q => by
    rw [embedOneDeck_mul]; rfl
  have := turn_near hi hρ hj r
    (hG.comp fun q => (embedOneDeck N 2 (caps N m) hs i q).trans σ)
  simp only [passError, passes, ex_map, ex_ideal, move]
  rwa [avg_mul_left ρ fun q => G ((embedOneDeck N 2 (caps N m) hs i q).trans σ)]

lemma embed_turn_left (hm : m ≤ N) (both : Bool) (t : ℕ) (ht : t ≤ caps N m 0) (x : Fin N) :
    (embedOneDeck N 2 (caps N m) hs 0 (turn both t ht) x : ℕ) = if (x : ℕ) < m then
      (if (x : ℕ) < t then t - 1 - x else if both then m + t - 1 - x else x) else x := by
  by_cases hx : (x : ℕ) < m
  · have := congrArg Fin.val (embed_left hs (turn both t ht) ⟨x, hx⟩ hm)
    rw [ite_eq_left hx]
    exact this.trans (turnFun_val both t ht ⟨x, hx⟩)
  · have e : x = ⟨m + (⟨x - m, by omega⟩ : Fin (N - m)), by simp; omega⟩ := by ext; simp; omega
    rw [ite_eq_right hx, e, embed_left_right hs _ _ hm]

lemma embed_turn_right (hm : m ≤ N) (t : ℕ) (ht : t ≤ caps N m 1) (x : Fin N) :
    (embedOneDeck N 2 (caps N m) hs 1 (turn true t ht) x : ℕ) = if (x : ℕ) < m then (x : ℕ) else
      m + (if (x : ℕ) - m < t then t - 1 - (x - m) else N - m + t - 1 - (x - m)) := by
  by_cases hx : (x : ℕ) < m
  · rw [ite_eq_left hx]
    exact congrArg Fin.val (embed_right_left hs _ ⟨x, hx⟩ hm)
  · have e : x = ⟨m + (⟨x - m, by omega⟩ : Fin (N - m)), by simp; omega⟩ := by ext; simp; omega
    rw [ite_eq_right hx]
    have := congrArg Fin.val (embed_right hs (turn true t ht) ⟨x - m, by omega⟩ hm)
    rw [← e] at this
    refine this.trans (congrArg (m + ·) ?_)
    exact turnFun_val true t ht ⟨x - m, show (x : ℕ) - m < N - m by omega⟩

lemma swap_val (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (x : Fin N) :
    (twoPileSwap N m k hm hk0 hk1 x : ℕ) = if (x : ℕ) < m - k then (x : ℕ) else
      if (x : ℕ) < m then x + k else if (x : ℕ) < m + k then x - k else x := by
  change (tpSwapCore N m k hm hk0 hk1 x : ℕ) = _
  unfold tpSwapCore
  split_ifs <;> first | rfl | omega

lemma swap_mul_self (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    twoPileSwap N m k hm hk0 hk1 * twoPileSwap N m k hm hk0 hk1 = 1 :=
  Equiv.ext (twoPileSwap_involutive _ _ _ _ _ _)

/-- Distance of one phase from uniform piles, behind an ideal round. -/
def phaseTurnedTV (N m : ℕ) (r : ℕ × ℕ) : ℚ := turnedTV m 1 r.1 + turnedTV (N - m) 1 r.2

/-- Turning the slices of the first pile is a reordering inside the piles before the swap. -/
lemma keeps_left (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (hl : m - k ≤ caps N m 0) (x : Fin N)
    (hx : m ≤ (x : ℕ)) :
    m ≤ (twoPileSwap N m k hm hk0 hk1 (embedOneDeck N 2 (caps N m) hs 0
      (turn true (m - k) hl) (twoPileSwap N m k hm hk0 hk1 x)) : ℕ) := by
  have := x.isLt
  have a := swap_val hm hk0 hk1 x
  have b := embed_turn_left hs hm true (m - k) hl (twoPileSwap N m k hm hk0 hk1 x)
  rw [swap_val]
  generalize (embedOneDeck N 2 (caps N m) hs 0 (turn true (m - k) hl)
    (twoPileSwap N m k hm hk0 hk1 x) : ℕ) = z at b ⊢
  generalize (twoPileSwap N m k hm hk0 hk1 x : ℕ) = y at a b
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at a
  by_cases c : (x : ℕ) < m + k
  · rw [ite_eq_left c] at a
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl] at b
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  · rw [ite_eq_right c] at a
    rw [ite_eq_right (by omega)] at b
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega

section

attribute [local irreducible] turnedTV

variable (hm : m < N) (h0m : 0 < m) (hk0 : k ≤ m) (hk1 : k ≤ N - m) {G : Deck N → ℝ} {w : ℝ}
  (hG : Within w G) (σ : Deck N)

include h0m hG in
lemma left_turned (r : ℕ) :
    |ex (pileIdealProtocol N 2 (caps N m) hs σ) fun y =>
      passError hs 0 r G (y * twoPileSwap N m k hm.le hk0 hk1)| ≤ w * (turnedTV m 1 r : ℚ) := by
  have hl : m - k ≤ caps N m 0 := Nat.sub_le m k
  refine hidden_error (d := passError hs 0 r G) (swap_mul_self _ _ _)
    (E := embedOneDeck N 2 (caps N m) hs 0 (turn true (m - k) hl)) (ideal_hides hs hm.le (fun x hx => ?_) · σ)
    (passError_turned hs 0 h0m (turnFun_involutive true (m - k) hl) (turned_both hl) r hG)
  exact keeps_left hs hm.le hk0 hk1 hl x hx

include hG in
lemma right_turned (r r' : ℕ) :
    |ex (pileIdealProtocol N 2 (caps N m) hs σ) fun y =>
      ex (passes hs 0 r' (y * twoPileSwap N m k hm.le hk0 hk1)) (passError hs 1 r G)| ≤
      w * (turnedTV (N - m) 1 r : ℚ) := by
  have hr : k ≤ caps N m 1 := hk1
  refine hidden_error (d := fun y => ex (passes hs 0 r' y) (passError hs 1 r G))
    (swap_mul_self _ _ _) (E := embedOneDeck N 2 (caps N m) hs 1 (turn true k hr))
    (ideal_hides hs hm.le (fun x hx => ?_) · σ) fun y => ?_
  · have := x.isLt
    change m ≤ ((twoPileSwap N m k hm.le hk0 hk1 (embedOneDeck N 2 (caps N m) hs 1
      (turn true k hr) (twoPileSwap N m k hm.le hk0 hk1 x)) : Fin N) : ℕ)
    rw [swap_val, embed_turn_right hs hm.le, swap_val]
    split_ifs <;> omega
  · have c : ∀ q, (embedOneDeck N 2 (caps N m) hs 0 q).trans
        (y * embedOneDeck N 2 (caps N m) hs 1 (turn true k hr)) =
        (embedOneDeck N 2 (caps N m) hs 0 q).trans y *
          embedOneDeck N 2 (caps N m) hs 1 (turn true k hr) := fun q => by
      change y * _ * _ = y * _ * _
      rw [mul_assoc, mul_assoc, embed_comm hs hm.le]
    have add : ∀ (p : Dist (Perm (Fin (caps N m 0)))) (f g : _ → ℝ),
        ex p f + ex p g = ex p fun x => f x + g x := fun p f g => by
      simp [ex, mul_add, Finset.sum_add_distrib]
    simp only [passes, ex_map, c]
    rw [add]
    exact abs_ex_le _ fun q => passError_turned hs 1 (Nat.sub_pos_of_lt hm)
      (turnFun_involutive true k hr) (turned_both hr) r hG _

/-- An error only sees one phase; the two piles add up. -/
lemma phase_error (r : ℕ × ℕ) (G : Deck N → ℝ) (z : Deck N) :
    ex (phaseKernel hs r z) G - ex (pileIdealProtocol N 2 (caps N m) hs z) G =
      passError hs 0 r.1 (fun z => ex (pileIdealKernel N 2 (caps N m) hs 1 z) G) z +
        ex (passes hs 0 r.1 z) (passError hs 1 r.2 G) := by
  have : ex (passes hs 0 r.1 z) (passError hs 1 r.2 G) =
      ex (passes hs 0 r.1 z) (fun y => ex (passes hs 1 r.2 y) G) -
        ex (passes hs 0 r.1 z) fun y => ex (pileIdealKernel N 2 (caps N m) hs 1 y) G :=
    (ex_sub _ _ _).symm
  rw [this, phaseKernel, ex_comp, ex_protocol, passError]
  ring

include h0m hG in
lemma phase_turned (r : ℕ × ℕ) :
    |idealStep (pileIdealProtocol N 2 (caps N m) hs) (fixedCutDeck hm.le hk0 hk1)
      (fun y => ex (phaseKernel hs r y) G - ex (pileIdealProtocol N 2 (caps N m) hs y) G) σ| ≤
      w * (phaseTurnedTV N m r : ℚ) := by
  have a := left_turned hs hm h0m hk0 hk1 (hG.ex (pileIdealKernel N 2 (caps N m) hs 1)) σ r.1
  have b := right_turned hs hm hk0 hk1 hG σ r.2 r.1
  have split : idealStep (pileIdealProtocol N 2 (caps N m) hs) (fixedCutDeck hm.le hk0 hk1)
      (fun y => ex (phaseKernel hs r y) G - ex (pileIdealProtocol N 2 (caps N m) hs y) G) σ =
      ex (pileIdealProtocol N 2 (caps N m) hs σ) (fun y => passError hs 0 r.1
        (fun z => ex (pileIdealKernel N 2 (caps N m) hs 1 z) G)
          (y * twoPileSwap N m k hm.le hk0 hk1)) +
      ex (pileIdealProtocol N 2 (caps N m) hs σ) (fun y =>
        ex (passes hs 0 r.1 (y * twoPileSwap N m k hm.le hk0 hk1)) (passError hs 1 r.2 G)) := by
    simp only [phase_error]
    rw [idealStep, ex]
    simp only [mul_add, Finset.sum_add_distrib]
    rfl
  rw [split, phaseTurnedTV]
  push_cast
  rw [mul_add]
  exact (abs_add_le _ _).trans (add_le_add a b)

end

lemma ideal_idem (hm : m ≤ N) (G : Deck N → ℝ) (σ : Deck N) :
    ex (pileIdealProtocol N 2 (caps N m) hs σ)
      (fun y => ex (pileIdealProtocol N 2 (caps N m) hs y) G) =
      ex (pileIdealProtocol N 2 (caps N m) hs σ) G := by
  have e : (fun y => ex (pileIdealProtocol N 2 (caps N m) hs y) G) = mix hs 0 (mix hs 1 G) :=
    funext (ideal_eq_mix hs G)
  rw [e, ideal_eq_mix, ideal_eq_mix, ← mix_comm hs hm (mix hs 1 G), mix_idem, mix_idem]

end Shufflemath.HumanTime
