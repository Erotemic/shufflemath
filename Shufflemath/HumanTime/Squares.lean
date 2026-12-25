module

public import Shufflemath.HumanTime.ManySlices

@[expose] public section

/-!
# Errors of different piles add in squares

One phase riffles every pile on its own.  If the law of pile `v` has mean square deviation `x v` from
uniform, relative to uniform, the whole phase is within `½ √(∏ (1 + x v) - 1)` of making all piles
uniform (`tilts_near`), not the sum of the errors.  The proof goes pile by pile with the law of total
variance.  Behind an ideal phase and a route the same holds with the laws averaged over the slices
(`averaged`), whose first order counts at the junctions only (`averaged_sq`).
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

/-! ### Mean squares -/

section Squares

variable {α : Type*} [Fintype α] [Nonempty α]

lemma avg_sub (f g : α → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp only [sub_eq_add_neg, avg_add, avg_neg]

lemma avg_cs (f g : α → ℝ) :
    avg (fun x => f x * g x) ^ 2 ≤ avg (fun x => f x ^ 2) * avg fun x => g x ^ 2 := by
  simp only [avg, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ f g) (by positivity)

lemma avg_sq_nonneg (f : α → ℝ) : 0 ≤ avg fun x => f x ^ 2 := by unfold avg; positivity

lemma sq_avg_le (f : α → ℝ) : avg f ^ 2 ≤ avg fun x => f x ^ 2 := by
  simpa [avg_same] using avg_cs f fun _ => 1

lemma avg_add_sq {f g : α → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : avg (fun x => f x ^ 2) ≤ a ^ 2)
    (hg : avg (fun x => g x ^ 2) ≤ b ^ 2) : avg (fun x => (f x + g x) ^ 2) ≤ (a + b) ^ 2 := by
  have c : avg (fun x => f x * g x) ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow]
    exact (avg_cs f g).trans (mul_le_mul hf hg (avg_sq_nonneg g) (sq_nonneg a))
  have c := (le_abs_self _).trans (abs_le_of_sq_le_sq c (mul_nonneg ha hb))
  have e : (fun x => (f x + g x) ^ 2) = fun x => (f x ^ 2 + 2 * (f x * g x)) + g x ^ 2 := by
    funext x; ring
  rw [e, avg_add, avg_add, avg_mul]
  nlinarith

lemma add_sq_le_mul {a b A B v w : ℝ} (ha : a ^ 2 ≤ A * v) (hb : b ^ 2 ≤ B * w) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : 0 ≤ v) (hw : 0 ≤ w) : (a + b) ^ 2 ≤ (A + B) * (v + w) := by
  have c : (2 * (a * b)) ^ 2 ≤ (A * w + B * v) ^ 2 := by
    have := mul_le_mul ha hb (sq_nonneg b) (mul_nonneg hA hv)
    nlinarith [sq_nonneg (A * w - B * v)]
  have c := (le_abs_self _).trans (abs_le_of_sq_le_sq c (by positivity))
  nlinarith

end Squares

/-! ### Piles -/

section Piles

variable {N p : ℕ} {n : Fin p → ℕ} (hs : ∑ i, n i = N)

/-- Reorder pile `v`, with density `D` relative to uniform. -/
noncomputable def tilt (v : Fin p) (D : Perm (Fin (n v)) → ℝ) (G : Deck N → ℝ) (σ : Deck N) : ℝ :=
  avg fun q => D q * G (σ * embedOneDeck N p n hs v q)

/-- Reorder the piles `vs`. -/
noncomputable def tilts (D : ∀ v, Perm (Fin (n v)) → ℝ) : List (Fin p) → (Deck N → ℝ) → Deck N → ℝ
  | [], G => G
  | v :: vs, G => tilt hs v (D v) (tilts D vs G)

/-- Total variance, pile by pile. -/
lemma tilts_sq {D : ∀ v, Perm (Fin (n v)) → ℝ} {x : Fin p → ℝ} (one : ∀ v, avg (D v) = 1)
    (hx : ∀ v, avg (fun q => (D v q - 1) ^ 2) ≤ x v) (G : Deck N → ℝ) (vs : List (Fin p)) (σ : Deck N) :
    1 ≤ (vs.map fun v => 1 + x v).prod ∧
    0 ≤ tilts hs (fun _ _ => 1) vs (fun y => G y ^ 2) σ - tilts hs (fun _ _ => 1) vs G σ ^ 2 ∧
    (tilts hs D vs G σ - tilts hs (fun _ _ => 1) vs G σ) ^ 2 ≤ ((vs.map fun v => 1 + x v).prod - 1) *
      (tilts hs (fun _ _ => 1) vs (fun y => G y ^ 2) σ - tilts hs (fun _ _ => 1) vs G σ ^ 2) := by
  induction vs generalizing σ with
  | nil => simp [tilts]
  | cons v vs ih =>
    have x0 : 0 ≤ x v := (avg_sq_nonneg _).trans (hx v)
    have P1 := (ih σ).1
    rw [List.map_cons, List.prod_cons]
    set P := (vs.map fun v => 1 + x v).prod
    simp only [tilts, tilt, one_mul]
    set g₁ := fun q => tilts hs D vs G (σ * embedOneDeck N p n hs v q)
    set g₀ := fun q => tilts hs (fun _ _ => 1) vs G (σ * embedOneDeck N p n hs v q)
    set g₂ := fun q => tilts hs (fun _ _ => 1) vs (fun y => G y ^ 2) (σ * embedOneDeck N p n hs v q)
    have V0 : 0 ≤ avg g₂ - avg fun q => g₀ q ^ 2 := by
      rw [← avg_sub, ← avg_same (α := Perm (Fin (n v))) 0]; exact avg_le_avg fun q => (ih _).2.1
    have W0 := sub_nonneg.mpr (sq_avg_le g₀)
    have dsq : avg (fun q => D v q ^ 2) ≤ 1 + x v := by
      have e : (fun q => D v q ^ 2) = fun q => (D v q - 1) ^ 2 + (2 * D v q + -1) := by funext q; ring
      rw [e, avg_add, avg_add, avg_mul, one, avg_same]; linarith [hx v]
    have near : avg (fun q => (g₁ q - g₀ q) ^ 2) ≤ (P - 1) * (avg g₂ - avg fun q => g₀ q ^ 2) := by
      rw [← avg_sub, ← avg_mul]; exact avg_le_avg fun q => (ih _).2.2
    have a : avg (fun q => D v q * (g₁ q - g₀ q)) ^ 2 ≤
        ((1 + x v) * (P - 1)) * (avg g₂ - avg fun q => g₀ q ^ 2) := by
      rw [mul_assoc]
      exact (avg_cs _ _).trans (mul_le_mul dsq near (avg_sq_nonneg _) (by linarith))
    have var : avg (fun q => (g₀ q - avg g₀) ^ 2) = avg (fun q => g₀ q ^ 2) - avg g₀ ^ 2 := by
      have e : (fun q => (g₀ q - avg g₀) ^ 2) =
        fun q => g₀ q ^ 2 + (-(2 * avg g₀) * g₀ q + avg g₀ ^ 2) := by funext q; ring
      rw [e, avg_add, avg_add, avg_mul, avg_same]; ring
    have b : avg (fun q => (D v q - 1) * (g₀ q - avg g₀)) ^ 2 ≤
        x v * (avg (fun q => g₀ q ^ 2) - avg g₀ ^ 2) := by
      rw [← var]
      exact (avg_cs _ _).trans (mul_le_mul_of_nonneg_right (hx v) (avg_sq_nonneg _))
    have split : avg (fun q => D v q * g₁ q) - avg g₀ =
        avg (fun q => D v q * (g₁ q - g₀ q)) + avg fun q => (D v q - 1) * (g₀ q - avg g₀) := by
      have e : (fun q => (D v q - 1) * (g₀ q - avg g₀)) =
        fun q => D v q * g₀ q + (-avg g₀ * D v q + (-g₀ q + avg g₀)) := by funext q; ring
      have e' : (fun q => D v q * (g₁ q - g₀ q)) = fun q => D v q * g₁ q - D v q * g₀ q := by
        funext q; ring
      rw [e, e', avg_sub, avg_add, avg_add, avg_add, avg_mul, avg_neg, avg_same, one]; ring
    have total := add_sq_le_mul a b (mul_nonneg (by linarith) (by linarith)) x0 V0 W0
    refine ⟨by nlinarith, by linarith, ?_⟩
    change (avg (fun q => D v q * g₁ q) - avg g₀) ^ 2 ≤ _ * (avg g₂ - avg g₀ ^ 2)
    rw [split]
    refine total.trans (le_of_eq ?_)
    ring

lemma sweep_ideal (vs : List (Fin p)) (G : Deck N → ℝ) (σ : Deck N) :
    ex (sweep (pileIdealKernel N p n hs) vs σ) G = tilts hs (fun _ _ => 1) vs G σ := by
  induction vs generalizing σ with
  | nil => exact ex_pointMass σ G
  | cons v vs ih =>
    rw [sweep, ex_comp, ex_ideal_pile, tilts, tilt]
    simp only [ih, one_mul]

/-- Independent errors `x` of the piles make an error `e` with `4 e² ≥ ∏ (1 + x) - 1`. -/
theorem tilts_near {D : ∀ v, Perm (Fin (n v)) → ℝ} {x : Fin p → ℝ} (one : ∀ v, avg (D v) = 1)
    (hx : ∀ v, avg (fun q => (D v q - 1) ^ 2) ≤ x v) {e : ℝ} (e0 : 0 ≤ e)
    (he : ∏ v, (1 + x v) ≤ 1 + 4 * e ^ 2) {G : Deck N → ℝ} {w : ℝ} (hG : Within w G) (σ : Deck N) :
    |tilts hs D (List.finRange p) G σ - ex (ideal hs σ) G| ≤ w * e := by
  obtain ⟨P1, -, main⟩ := tilts_sq hs one hx G (List.finRange p) σ
  rw [← sweep_ideal, ← sweep_ideal] at main
  change _ ≤ _ * (ex (ideal hs σ) _ - ex (ideal hs σ) G ^ 2) at main
  have prod : ((List.finRange p).map fun v => 1 + x v).prod = ∏ v, (1 + x v) :=
    (Fin.prod_univ_def _).symm
  rw [prod] at P1 main
  have w0 := hG.nonneg
  obtain ⟨lo, h⟩ := hG
  have var : ex (ideal hs σ) (fun y => G y ^ 2) - ex (ideal hs σ) G ^ 2 ≤ w ^ 2 / 4 := by
    have a := ex_mono (ideal hs σ) fun y => show G y ^ 2 ≤ (2 * lo + w) * G y + -(lo * (lo + w)) by
      nlinarith [mul_nonneg (sub_nonneg.mpr (h y).1) (sub_nonneg.mpr (h y).2)]
    have b : ex (ideal hs σ) (fun y => (2 * lo + w) * G y) = (2 * lo + w) * ex (ideal hs σ) G := by
      simp only [ex, mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [ex_add, ex_const, b] at a
    nlinarith [sq_nonneg (ex (ideal hs σ) G - lo - w / 2)]
  refine abs_le_of_sq_le_sq (main.trans ?_) (mul_nonneg w0 e0)
  calc _ ≤ (4 * e ^ 2) * (w ^ 2 / 4) := (mul_le_mul_of_nonneg_left var (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = (w * e) ^ 2 := by ring

/-! ### The law of the riffles -/

/-- `2 aˢ` times the likelihood ratio at `d` descents, less 1. -/
def allOrders (s a d : ℕ) : ℤ := 2 * (s.factorial * labelFiberNum s a d : ℕ) - 2 * (a ^ s : ℕ)

/-- The mean square of `f (descents) / (2 aˢ)` in uniform order. -/
def meanSq (s a : ℕ) (f : ℕ → ℤ) : ℚ :=
  (let es := eulerianCounts s
   ∑ d ∈ range s, es.getD d 0 * (f d).natAbs ^ 2 : ℕ) / (4 * (a ^ s) ^ 2 * s.factorial : ℕ)

lemma avg_descents {s : ℕ} (hs : 0 < s) (a : ℕ) (f : ℕ → ℤ) :
    avg (fun p : Perm (Fin s) => ((f (descentCount s p) : ℝ) / (2 * (a : ℝ) ^ s)) ^ 2) =
      (meanSq s a f : ℚ) := by
  have count := sum_fiber_constant_rat (descentCountF s hs) fun d : Fin s => ((f d).natAbs ^ 2 : ℚ)
  have flip : ∑ p : Perm (Fin s), ((f (descentCount s p) : ℝ) / (2 * (a : ℝ) ^ s)) ^ 2 =
      ∑ p : Perm (Fin s), (((f (descentCountF s hs p)).natAbs ^ 2 : ℚ) : ℝ) / (4 * ((a : ℝ) ^ s) ^ 2) :=
    sum_congr rfl fun p _ => by
      rw [div_pow]
      have : (((f (descentCountF s hs p)).natAbs ^ 2 : ℚ) : ℝ) = (f (descentCount s p) : ℝ) ^ 2 := by
        simp [descentCountF, Nat.cast_natAbs]
      rw [this]; ring
  have euler : ∑ d : Fin s, (Fintype.card {q // descentCountF s hs q = d} : ℚ) * ((f d).natAbs ^ 2 : ℚ) =
      ((∑ d ∈ range s, (eulerianCounts s).getD d 0 * (f d).natAbs ^ 2 : ℕ) : ℚ) := by
    rw [sum_range]
    push_cast
    refine sum_congr rfl fun d _ => ?_
    congr 2
    refine Eq.trans ?_ (countDesc_eq_semanticDescentCount s hs d).symm
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun q => by simp [descentCountF, Fin.ext_iff])
  rw [avg, flip, ← sum_div, ← Rat.cast_sum, count, euler, meanSq, Fintype.card_perm, Fintype.card_fin]
  push_cast
  rw [div_div]

/-- The law of `r` passes, relative to uniform. -/
noncomputable def dens (s r : ℕ) (q : Perm (Fin s)) : ℝ :=
  s.factorial * (Dist.mass (powConv (singleRiffleLaw s) r) q : ℝ)

lemma ex_dens (s r : ℕ) (g : Perm (Fin s) → ℝ) :
    ex (powConv (singleRiffleLaw s) r) g = avg fun q => dens s r q * g q := by
  have : (s.factorial : ℝ) ≠ 0 := by positivity
  simp only [ex, avg, dens, sum_div, Fintype.card_perm, Fintype.card_fin]
  exact sum_congr rfl fun q _ => by field_simp

lemma dens_one (s r : ℕ) : avg (dens s r) = 1 := by
  have := ex_dens s r fun _ => 1
  simpa [ex_const] using this.symm

lemma dens_sub {s : ℕ} (hs : 0 < s) (r : ℕ) (q : Perm (Fin s)) :
    dens s r q - 1 = s / (2 * 2 ^ r) * kept q⁻¹ + rest s r q⁻¹ := by
  have : (s.factorial : ℝ) ≠ 0 := by positivity
  rw [dens, mass_passes hs, mul_div_cancel₀ _ this, kept_eq hs, rest]; ring

lemma dens_sq {s : ℕ} (hs : 0 < s) (r : ℕ) :
    avg (fun q => (dens s r q - 1) ^ 2) = (meanSq s (2 ^ r) (allOrders s (2 ^ r)) : ℚ) := by
  rw [← avg_descents hs, ← avg_equiv (Equiv.inv (Perm (Fin s)))]
  congr 1; funext q
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have a : (2 : ℝ) ^ r ≠ 0 := by positivity
  rw [Equiv.inv_apply, dens_sub hs, inv_inv, kept_eq hs, rest, secondOrder, allOrders]
  congr 1
  push_cast
  field_simp
  ring

/-- The law `D`, averaged over the reorderings in `W`. -/
noncomputable def averaged {s : ℕ} (W : Subgroup (Perm (Fin s))) (D : Perm (Fin s) → ℝ) (q : Perm (Fin s)) : ℝ :=
  letI := Fintype.ofFinite W
  avg fun x : W => D ((x : Perm (Fin s))⁻¹ * q)

lemma averaged_one {s : ℕ} (W : Subgroup (Perm (Fin s))) (D : Perm (Fin s) → ℝ) :
    avg (averaged W D) = avg D := by
  let := Fintype.ofFinite W
  unfold averaged
  rw [avg_comm]
  exact (congrArg avg (funext fun x => avg_equiv (Equiv.mulLeft _) D)).trans (avg_same _)

lemma averaged_sq {s : ℕ} (hs : 0 < s) (W : Subgroup (Perm (Fin s))) {v z : ℚ} (hv : 0 ≤ v) (hz : 0 ≤ z)
    (var : avg (fun p => keptOver W p * keptOver W p) ≤ (v : ℝ) ^ 2) (r : ℕ)
    (hr : meanSq s (2 ^ r) (secondOrder s (2 ^ r)) ≤ z ^ 2) :
    avg (fun q => (averaged W (dens s r) q - 1) ^ 2) ≤ ((s * v / (2 * 2 ^ r) + z : ℚ) : ℝ) ^ 2 := by
  let := Fintype.ofFinite W
  have split : ∀ q, averaged W (dens s r) q⁻¹ - 1 =
      s / (2 * 2 ^ r) * keptOver W q + avg fun x : W => rest s r (q * (x : Perm (Fin s))) := fun q => by
    have e : averaged W (dens s r) q⁻¹ - 1 =
        avg fun x : W => dens s r ((x : Perm (Fin s))⁻¹ * q⁻¹) - 1 := by
      rw [avg_sub, avg_same]; rfl
    rw [e]
    simp only [dens_sub hs, mul_inv_rev, inv_inv]
    rw [avg_add, avg_mul]; rfl
  rw [← avg_equiv (Equiv.inv (Perm (Fin s)))]
  simp only [Equiv.inv_apply, split]
  push_cast
  refine avg_add_sq (by positivity) (by exact_mod_cast hz) ?_ ?_
  · have e : (fun q => (s / (2 * 2 ^ r) * keptOver W q) ^ 2) =
        fun q => (s / (2 * 2 ^ r) : ℝ) ^ 2 * (keptOver W q * keptOver W q) := by funext q; ring
    rw [e, avg_mul, mul_div_right_comm, mul_pow]
    exact mul_le_mul_of_nonneg_left var (sq_nonneg _)
  · refine (avg_le_avg fun q => sq_avg_le _).trans ?_
    rw [avg_comm]
    simp only [avg_shift _ fun p => rest s r p ^ 2, avg_same]
    have := avg_descents hs (2 ^ r) (secondOrder s (2 ^ r))
    push_cast at this
    refine (le_of_eq this).trans ?_
    exact_mod_cast hr

/-! ### One phase -/

lemma phases_eq (r : Fin p → ℕ) (vs : List (Fin p)) (G : Deck N → ℝ) (σ : Deck N) :
    ex (sweep (fun u => pilePasses hs u (r u)) vs σ) G = tilts hs (fun v => dens (n v) (r v)) vs G σ := by
  induction vs generalizing σ with
  | nil => exact ex_pointMass σ G
  | cons v vs ih =>
    rw [sweep, ex_comp, pilePasses, ex_map, ex_dens, tilts, tilt]
    simp only [ih]; rfl

/-- `x v` bounds the root mean square error of `r v` passes over pile `v`, `e` that of the phase. -/
theorem phase_squares (hn : ∀ v, 0 < n v) {r : Fin p → ℕ} {x : Fin p → ℚ}
    (hx : ∀ v, meanSq (n v) (2 ^ r v) (allOrders (n v) (2 ^ r v)) ≤ x v ^ 2) {e : ℚ} (e0 : 0 ≤ e)
    (he : ∏ v, (1 + x v ^ 2) ≤ 1 + 4 * e ^ 2) : Near hs r e := fun G w hG σ => by
  rw [phases, phases_eq]
  refine tilts_near hs (x := fun v => (x v : ℝ) ^ 2) (fun v => dens_one _ _) (fun v => ?_)
    (by exact_mod_cast e0) (by exact_mod_cast he) hG σ
  rw [dens_sq (hn v)]; exact_mod_cast hx v

section Behind

variable {u : Fin N → Fin p} (hu : ∀ v j, u (posn hs v j) = v) (K : Deck N)

/-- `M` does not touch pile `v`, and is linear. -/
def Spares (M : (Deck N → ℝ) → Deck N → ℝ) (v : Fin p) : Prop :=
  ∀ (W : Subgroup (Perm (Fin (n v)))) [Fintype W] (F : Deck N → ℝ) y,
    (avg fun x : W => M F (y * embedOneDeck N p n hs v x)) =
      M (fun z => avg fun x : W => F (z * embedOneDeck N p n hs v x)) y

lemma tilt_spare {w v : Fin p} (h : w ≠ v) (D : Perm (Fin (n w)) → ℝ) {M : (Deck N → ℝ) → Deck N → ℝ}
    (hM : Spares hs M v) : Spares hs (fun F => M (tilt hs w D F)) v := fun W _ F y => by
  rw [hM]
  congr 1; funext z
  simp only [tilt, ← avg_mul]
  rw [avg_comm]
  simp only [mul_assoc, embed_commute hs h]

include hu in
/-- An ideal phase and the route average the law of every pile over its slices. -/
lemma tilts_behind (D : ∀ v, Perm (Fin (n v)) → ℝ) (G : Deck N → ℝ) (vs : List (Fin p)) (nd : vs.Nodup)
    (M : (Deck N → ℝ) → Deck N → ℝ) (hM : ∀ v ∈ vs, Spares hs M v) (σ : Deck N) :
    ex (ideal hs σ) (fun y => M (tilts hs D vs G) (y * K)) = ex (ideal hs σ) fun y =>
      M (tilts hs (fun v => averaged (inside (origin hs K u v)) (D v)) vs G) (y * K) := by
  induction vs generalizing M with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨hv, nd⟩ := List.nodup_cons.mp nd
    let := Fintype.ofFinite (inside (origin hs K u v))
    have turn : ∀ F : Deck N → ℝ, (fun z => avg fun x : inside (origin hs K u v) =>
        tilt hs v (D v) F (z * embedOneDeck N p n hs v x)) =
        tilt hs v (averaged (inside (origin hs K u v)) (D v)) F := fun F => by
      funext z
      simp only [tilt]
      have e : ∀ x : inside (origin hs K u v), (avg fun q => D v q *
          F (z * embedOneDeck N p n hs v x * embedOneDeck N p n hs v q)) =
          avg fun q => D v ((x : Perm (Fin (n v)))⁻¹ * q) * F (z * embedOneDeck N p n hs v q) := fun x => by
        rw [← avg_equiv (Equiv.mulLeft (x : Perm (Fin (n v))))
          fun q => D v ((x : Perm (Fin (n v)))⁻¹ * q) * F (z * embedOneDeck N p n hs v q)]
        simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, embedOneDeck_mul, mul_assoc]
      simp only [e]
      rw [avg_comm]
      congr 1; funext q
      simp only [mul_comm _ (F _), avg_mul]; rfl
    rw [tilts, hidden hs hu K v (fun y => M (tilt hs v (D v) (tilts hs D vs G)) y) σ]
    have pass := fun y => hM v (.head _) (inside (origin hs K u v)) (tilt hs v (D v) (tilts hs D vs G)) y
    simp only [turn] at pass
    simp only [pass]
    exact ih nd (fun F => M (tilt hs v (averaged (inside (origin hs K u v)) (D v)) F))
      fun x hx => tilt_spare hs (ne_of_mem_of_not_mem hx hv).symm _ (hM x (.tail _ hx))

include hu in
/-- The same behind an ideal phase: `z v` bounds the errors of second order, `q` the deviation at the junctions. -/
theorem behind_squares (hn : ∀ v, 0 < n v) {q : ℚ} (q0 : 0 ≤ q)
    (var : ∀ v, junctionVar (origin hs K u v) ≤ q ^ 2) {r : Fin p → ℕ} {z : Fin p → ℚ} (z0 : ∀ v, 0 ≤ z v)
    (hz : ∀ v, meanSq (n v) (2 ^ r v) (secondOrder (n v) (2 ^ r v)) ≤ z v ^ 2) {e : ℚ} (e0 : 0 ≤ e)
    (he : ∏ v, (1 + (n v * q / (2 * 2 ^ r v) + z v) ^ 2) ≤ 1 + 4 * e ^ 2) : Behind hs K r e :=
    fun G w hG σ => by
  have goal : idealStep (ideal hs) (shift K) (fun y => ex (phases hs r y) G - ex (ideal hs y) G) σ =
      ex (ideal hs σ) fun y => tilts hs (fun v => averaged (inside (origin hs K u v)) (dens (n v) (r v)))
        (List.finRange p) G (y * K) - ex (ideal hs (y * K)) G := by
    have := tilts_behind hs hu K (fun v => dens (n v) (r v)) G (List.finRange p) (List.nodup_finRange p)
      id (fun v _ W _ F y => rfl) σ
    simp only [id] at this
    rw [← ex_sub, ← this, ex_sub]
    simp only [← phases_eq]; rfl
  rw [goal]
  refine abs_ex_le _ fun y => tilts_near hs (x := fun v => ((n v * q / (2 * 2 ^ r v) + z v : ℚ) : ℝ) ^ 2)
    (fun v => (averaged_one _ _).trans (dens_one _ _)) (fun v => ?_) (by exact_mod_cast e0)
    (by exact_mod_cast he) hG _
  let := Fintype.ofFinite (inside (origin hs K u v))
  exact averaged_sq (hn v) _ q0 (z0 v) (by rw [kept_var]; exact_mod_cast var v) (r v) (hz v)

end Behind

end Piles

end Shufflemath.HumanTime
