module

public import Shufflemath.HumanTime.Damping
public import Shufflemath.HumanTime.Slices
public import Shufflemath.FiniteDeck.TwoPileIdealLeg

@[expose] public section

/-!
# A deck in two piles

`halves` is a deck of `N` cards in piles of `m` and `N - m`.  A phase riffles both piles;
it is close to making both uniform (`phase_near`), and closer still behind an ideal round
(`phase_sliced`): such a round leaves every pile in slices of uniform order, so the riffle
errors mostly cancel.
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
  refine (congrArg avg (funext fun p => ?_)).trans (avg_same _)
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

/-! ### Behind an ideal round -/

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

/-- If a round hides every `S E S`, only the average over `E` of an error behind `S` counts. -/
lemma hidden_error {Λ : Type*} [Fintype Λ] [Nonempty Λ] {P : Dist (Deck N)} {S : Perm (Fin N)}
    (E : Λ → Perm (Fin N)) (sq : S * S = 1)
    (hide : ∀ l, ∀ F : Deck N → ℝ, ex P (fun y => F (y * (S * E l * S))) = ex P F)
    {d : Deck N → ℝ} {δ : ℝ} (h : ∀ σ, |avg fun l => d (σ * E l)| ≤ δ) :
    |ex P fun y => d (y * S)| ≤ δ := by
  have e : ex P (fun y => d (y * S)) = ex P fun y => avg fun l => d (y * S * E l) := by
    have swap : ex P (fun y => avg fun l => d (y * S * E l)) =
        avg fun l => ex P fun y => d (y * S * E l) := by
      simp only [ex, ← avg_mul, avg_fintype_sum]
    have each : ∀ l, ex P (fun y => d (y * S * E l)) = ex P fun y => d (y * S) := fun l => by
      rw [← hide l fun y => d (y * S)]
      simp only [mul_assoc, sq, mul_one]
    simp only [swap, each, avg_same]
  rw [e]; exact abs_ex_le P fun y => h _

/-- The error of `r` passes over pile `i`. -/
noncomputable def passError (i : Fin 2) (r : ℕ) (G : Deck N → ℝ) (σ : Deck N) : ℝ :=
  ex (passes hs i r σ) G - ex (pileIdealKernel N 2 (caps N m) hs i σ) G

lemma passError_sliced (i : Fin 2) (hi : 0 < caps N m i) (W : Subgroup (Perm (Fin (caps N m i))))
    [Fintype W] {v : ℚ} (hv : 0 < v) (var : avg (fun p => keptOver W p * keptOver W p) ≤ (v : ℝ) ^ 2)
    (r : ℕ) {G : Deck N → ℝ} {w : ℝ} (hG : Within w G) (σ : Deck N) :
    |avg fun x : W => passError hs i r G (σ * embedOneDeck N 2 (caps N m) hs i x)| ≤
      w * (slicedTV (caps N m i) v r : ℚ) := by
  have move : ∀ (x : W) q, (embedOneDeck N 2 (caps N m) hs i q).trans
      (σ * embedOneDeck N 2 (caps N m) hs i x) =
        (embedOneDeck N 2 (caps N m) hs i (x * q)).trans σ := fun x q => by
    rw [embedOneDeck_mul]; rfl
  have := slices_near hi W hv var r
    (hG.comp fun q => (embedOneDeck N 2 (caps N m) hs i q).trans σ)
  simp only [passError, passes, ex_map, ex_ideal, move]
  have e : ∀ x : W, avg (fun q => G ((embedOneDeck N 2 (caps N m) hs i (x * q)).trans σ)) =
      avg fun q => G ((embedOneDeck N 2 (caps N m) hs i q).trans σ) := fun x =>
    avg_mul_left _ fun q => G ((embedOneDeck N 2 (caps N m) hs i q).trans σ)
  simpa only [e] using this

lemma swap_val (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (x : Fin N) :
    (twoPileSwap N m k hm hk0 hk1 x : ℕ) = if (x : ℕ) < m - k then (x : ℕ) else
      if (x : ℕ) < m then x + k else if (x : ℕ) < m + k then x - k else x := by
  change (tpSwapCore N m k hm hk0 hk1 x : ℕ) = _
  unfold tpSwapCore
  split_ifs <;> first | rfl | omega

lemma swap_mul_self (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    twoPileSwap N m k hm hk0 hk1 * twoPileSwap N m k hm hk0 hk1 = 1 :=
  Equiv.ext (twoPileSwap_involutive _ _ _ _ _ _)

section

variable (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)

/-- Reordering the slices of the first pile stays inside the piles before the swap. -/
lemma keeps_left {q : Perm (Fin (caps N m 0))} (hq : q ∈ slices (caps N m 0) (m - k)) (x : Fin N)
    (hx : m ≤ (x : ℕ)) :
    m ≤ (twoPileSwap N m k hm hk0 hk1 (embedOneDeck N 2 (caps N m) hs 0 q
      (twoPileSwap N m k hm hk0 hk1 x)) : ℕ) := by
  have a := swap_val hm hk0 hk1 x
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at a
  by_cases c : (x : ℕ) < m + k
  · rw [ite_eq_left c] at a
    have lt : (twoPileSwap N m k hm hk0 hk1 x : ℕ) < m := by omega
    have b : embedOneDeck N 2 (caps N m) hs 0 q (twoPileSwap N m k hm hk0 hk1 x) =
        Fin.castLE hm (q ⟨_, lt⟩) := embed_left hs q ⟨_, lt⟩ hm
    have d := hq ⟨_, lt⟩
    have l : (q ⟨_, lt⟩ : ℕ) < m := (q ⟨_, lt⟩).isLt
    rw [b, swap_val]
    simp only [Fin.val_castLE] at d ⊢
    rw [ite_eq_right (by omega), ite_eq_left l]; omega
  · rw [ite_eq_right c] at a
    have b : embedOneDeck N 2 (caps N m) hs 0 q (twoPileSwap N m k hm hk0 hk1 x) =
        twoPileSwap N m k hm hk0 hk1 x := by
      rw [Fin.ext a, show x = ⟨m + (⟨x - m, by omega⟩ : Fin (N - m)), by simp; omega⟩ by
        ext; simp; omega]
      exact embed_left_right hs q _ hm
    rw [b, twoPileSwap_involutive]; exact hx

/-- The same for the second pile. -/
lemma keeps_right {q : Perm (Fin (caps N m 1))} (hq : q ∈ slices (caps N m 1) k) (x : Fin N)
    (hx : m ≤ (x : ℕ)) :
    m ≤ (twoPileSwap N m k hm hk0 hk1 (embedOneDeck N 2 (caps N m) hs 1 q
      (twoPileSwap N m k hm hk0 hk1 x)) : ℕ) := by
  have a := swap_val hm hk0 hk1 x
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at a
  by_cases c : (x : ℕ) < m + k
  · rw [ite_eq_left c] at a
    have lt : (twoPileSwap N m k hm hk0 hk1 x : ℕ) < m := by omega
    have b : embedOneDeck N 2 (caps N m) hs 1 q (twoPileSwap N m k hm hk0 hk1 x) =
        twoPileSwap N m k hm hk0 hk1 x := embed_right_left hs q ⟨_, lt⟩ hm
    rw [b, twoPileSwap_involutive]; exact hx
  · rw [ite_eq_right c] at a
    let j : Fin (N - m) := ⟨x - m, by omega⟩
    have b : embedOneDeck N 2 (caps N m) hs 1 q (twoPileSwap N m k hm hk0 hk1 x) =
        ⟨m + q j, by have := (q j).isLt; change _ < N - m at this; omega⟩ := by
      have e : twoPileSwap N m k hm hk0 hk1 x = ⟨m + j, by have := j.isLt; omega⟩ :=
        Fin.ext (by rw [a]; simp [j]; omega)
      rw [e]; exact embed_right hs q j hm
    have d : ¬ (q j : ℕ) < k := mt (hq j).mp (by simp [j]; omega)
    rw [b, swap_val]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega

end

/-- Distance of one phase from uniform piles, behind an ideal round. -/
def phaseSlicedTV (N m : ℕ) (v : ℚ) (r : ℕ × ℕ) : ℚ := slicedTV m v r.1 + slicedTV (N - m) v r.2

/-- `v` bounds the deviation at the junction of slices of `a` and `b` cards. -/
def Junction (a b : ℕ) (v : ℚ) : Prop := 0 < a ∧ 0 < b ∧ 0 < v ∧ (a + b + 1 : ℚ) / (3 * a * b) ≤ v ^ 2

instance (a b : ℕ) (v : ℚ) : Decidable (Junction a b v) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

lemma Junction.var {a b s : ℕ} {v : ℚ} (h : Junction a b v) (hs : a + b = s) [Fintype (slices s a)] :
    avg (fun p => keptOver (slices s a) p * keptOver (slices s a) p) ≤ (v : ℝ) ^ 2 := by
  subst hs
  rw [slices_var h.1 (by have := h.2.1; omega)]
  refine le_trans (le_of_eq ?_) (show (((a + b + 1 : ℚ) / (3 * a * b) : ℚ) : ℝ) ≤ (v : ℝ) ^ 2 by
    exact_mod_cast h.2.2.2)
  push_cast; ring

section

attribute [local irreducible] slicedTV

variable (hm : m < N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) {G : Deck N → ℝ} {w : ℝ}
  (hG : Within w G) (σ : Deck N) {v : ℚ}

include hG in
lemma left_sliced (hv : Junction (m - k) k v) (r : ℕ) :
    |ex (pileIdealProtocol N 2 (caps N m) hs σ) fun y =>
      passError hs 0 r G (y * twoPileSwap N m k hm.le hk0 hk1)| ≤ w * (slicedTV m v r : ℚ) := by
  let := Fintype.ofFinite (slices (caps N m 0) (m - k))
  exact hidden_error (d := passError hs 0 r G)
    (fun x : slices (caps N m 0) (m - k) => embedOneDeck N 2 (caps N m) hs 0 x)
    (swap_mul_self _ _ _) (fun x => (ideal_hides hs hm.le (keeps_left hs hm.le hk0 hk1 x.2) · σ))
    (passError_sliced hs 0 (show 0 < m by have := hv.1; omega) _ hv.2.2.1
      (hv.var (Nat.sub_add_cancel hk0)) r hG)

include hG in
lemma right_sliced (hv : Junction k (N - m - k) v) (r r' : ℕ) :
    |ex (pileIdealProtocol N 2 (caps N m) hs σ) fun y =>
      ex (passes hs 0 r' (y * twoPileSwap N m k hm.le hk0 hk1)) (passError hs 1 r G)| ≤
      w * (slicedTV (N - m) v r : ℚ) := by
  let := Fintype.ofFinite (slices (caps N m 1) k)
  refine hidden_error (d := fun y => ex (passes hs 0 r' y) (passError hs 1 r G))
    (fun x : slices (caps N m 1) k => embedOneDeck N 2 (caps N m) hs 1 x)
    (swap_mul_self _ _ _) (fun x => (ideal_hides hs hm.le (keeps_right hs hm.le hk0 hk1 x.2) · σ))
    fun y => ?_
  have c : ∀ (x : slices (caps N m 1) k) q, (embedOneDeck N 2 (caps N m) hs 0 q).trans
      (y * embedOneDeck N 2 (caps N m) hs 1 x) =
      (embedOneDeck N 2 (caps N m) hs 0 q).trans y * embedOneDeck N 2 (caps N m) hs 1 x :=
    fun x q => by
      change y * _ * _ = y * _ * _
      rw [mul_assoc, mul_assoc, embed_comm hs hm.le]
  have swap : ∀ (p : Dist (Perm (Fin (caps N m 0)))) (f : slices (caps N m 1) k → _ → ℝ),
      avg (fun x => ex p (f x)) = ex p fun q => avg fun x => f x q := fun p f => by
    simp only [ex, ← avg_mul, avg_fintype_sum]
  simp only [passes, ex_map, c]
  rw [swap]
  exact abs_ex_le _ fun q => passError_sliced hs 1 (Nat.sub_pos_of_lt hm) _ hv.2.2.1
    (hv.var (Nat.add_sub_cancel' hk1)) r hG _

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

include hG in
lemma phase_sliced (h0 : Junction (m - k) k v) (h1 : Junction k (N - m - k) v) (r : ℕ × ℕ) :
    |idealStep (pileIdealProtocol N 2 (caps N m) hs) (fixedCutDeck hm.le hk0 hk1)
      (fun y => ex (phaseKernel hs r y) G - ex (pileIdealProtocol N 2 (caps N m) hs y) G) σ| ≤
      w * (phaseSlicedTV N m v r : ℚ) := by
  have a := left_sliced hs hm hk0 hk1 (hG.ex (pileIdealKernel N 2 (caps N m) hs 1)) σ h0 r.1
  have b := right_sliced hs hm hk0 hk1 hG σ h1 r.2 r.1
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
  rw [split, phaseSlicedTV]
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
