module

public import Shufflemath.HumanTime.ManyHands

@[expose] public section

/-!
# How far a plan can be from the fastest one

For every number `p` of hands, every `ε = 2 ^ -k` with `k ≥ 1` and all constant prices, every large enough deck that needs exactly `p`
hands has a plan that takes at most `X` times the time of any other script that is as close to uniform:

* `one_hand_factor`: any `X > (3 / 2) / (1 - 3 ε / 2)` for one hand;
* `many_hands_factor`: any `X > (9 / 2) p / ((p - 1) (1 - 3 ε / 2))` for `p ≥ 2` hands, so at most a little over 9 for small `ε`, and
  near 4.5 for many.
-/

namespace Shufflemath.HumanTime

open Finset

/-- A plan of about `A L` riffles against a bound of about `q (1 - e) L`. -/
lemma within {ρ q A e D X L U T : ℝ} (hρ : 0 < ρ) (hX : A < X * (q * (1 - e))) (X0 : 0 ≤ X)
    (large : (D + 2 * X * ρ * q) / (ρ * (X * (q * (1 - e)) - A)) ≤ L) (up : U ≤ ρ * (A * L) + D)
    (low : ρ * (q * (L - 2 - e * L)) ≤ T) : U ≤ X * T := by
  have pos : 0 < ρ * (X * (q * (1 - e)) - A) := mul_pos hρ (sub_pos.mpr hX)
  have := (div_le_iff₀ pos).mp large
  have := mul_le_mul_of_nonneg_left low X0
  nlinarith

/-- Large decks have a large logarithm. -/
lemma log_large (B : ℝ) : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, B ≤ (Nat.log 2 (N - 1) : ℕ) := by
  refine ⟨2 ^ (⌈B⌉₊ + 1) + 1, by rw [pow_succ]; have := Nat.one_le_two_pow (n := ⌈B⌉₊); omega, fun N hN => ?_⟩
  have : ⌈B⌉₊ + 1 ≤ Nat.log 2 (N - 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  exact (Nat.le_ceil B).trans (by exact_mod_cast (Nat.le_succ _).trans this)

lemma sq_le_two_pow (L : ℕ) : L * L ≤ 2 * 2 ^ L := by
  rcases Nat.lt_or_ge L 4 with h | h
  · interval_cases L <;> norm_num
  · induction L, h using Nat.le_induction with
    | base => norm_num
    | succ L h ih => rw [pow_succ]; nlinarith

/-- For large decks a cut and a stack cost more than the riffles they can save. -/
lemma dear_large {ρ s : ℚ} (hρ : 0 ≤ ρ) (hs : 0 < s) {N p cap : ℕ} (p0 : 0 < p) (hN : 3 ≤ N) (hcap : N ≤ p * cap)
    (large : ((2 * p * (ρ / s + 1) : ℚ) : ℝ) ≤ (Nat.log 2 (N - 1) : ℕ)) : ρ * (Nat.log 2 (N - 1) : ℕ) ≤ s * (cap - 1) := by
  set L := Nat.log 2 (N - 1)
  have large : (2 * p * (ρ / s + 1) : ℚ) ≤ L := by exact_mod_cast large
  have pow : L * L ≤ 2 * (N - 1) :=
    (sq_le_two_pow L).trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega)))
  have pow : (L * L : ℚ) ≤ 2 * (p * cap) := by
    have : L * L ≤ 2 * (p * cap) := by omega
    exact_mod_cast this
  have p1 : (1 : ℚ) ≤ p := by exact_mod_cast p0
  have r0 : 0 ≤ ρ / s := by positivity
  have L1 : (1 : ℚ) ≤ L := by nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ p) r0]
  have a : (2 * p * ((ρ / s + 1) * L) : ℚ) ≤ 2 * p * cap := by
    calc _ = 2 * p * (ρ / s + 1) * L := by ring
      _ ≤ L * L := mul_le_mul_of_nonneg_right large (by linarith)
      _ ≤ _ := by linarith
  have a := le_of_mul_le_mul_left a (by positivity)
  have b : ρ / s * L ≤ cap - 1 := by nlinarith
  calc _ = s * (ρ / s * L) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left b hs.le

/-- **One hand**: plain riffling is within any factor above `(3 / 2) / (1 - 3 ε / 2)` of the fastest script, for every large deck that fits in
the hand and all constant prices. -/
theorem one_hand_factor {k : ℕ} {ρ x y c : ℚ} (hρ : 0 < ρ) (hxy : 0 < x + y) (hc : 0 ≤ c) {X : ℝ} (X0 : 0 ≤ X)
    (hX : 3 / 2 < X * (1 - 3 / 2 * (1 / 2 ^ k))) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ cap ≥ N,
    ∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays cap N 0 0 ∧ as.tv N 0 0 ≤ 1 / 2 ^ k ∧
      ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' → bs.tv N r r' ≤ 1 / 2 ^ k →
        ((as.time (constant ρ x y c) N 0 : ℚ) : ℝ) ≤ X * (bs.time (constant ρ x y c) N r : ℚ) := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  obtain ⟨N₁, h3, h1⟩ := log_large ((ρ * (3 + k) + 2 * X * ρ * 1) / (ρ * (X * (1 * (1 - 3 / 2 * (1 / 2 ^ k))) - 3 / 2)))
  obtain ⟨N₂, -, h2⟩ := log_large ((2 * (1 : ℕ) * (ρ / (x + y) + 1) : ℚ) : ℝ)
  refine ⟨max N₁ N₂, fun N hN cap hcap => ?_⟩
  have N1 := (le_max_left _ _).trans hN
  have N3 := h3.trans N1
  have dear := dear_large hρ.le hxy one_pos N3 (cap := N) (by omega) (h2 N ((le_max_right _ _).trans hN))
  obtain ⟨⟨t, as, plays, tv, time⟩, low⟩ := one_hand (cap := cap) N3 hcap rfl k hρ.le hc dear
  refine ⟨t, as, plays, tv.trans (le_of_eq (by push_cast; rfl)), fun ι _ _ bs r r' h tv' => ?_⟩
  refine within hρ' (by rwa [one_mul]) X0 (h1 N N1) ?_ (by rw [one_mul]; exact low ι bs r r' h tv')
  have few := (Rat.cast_le (K := ℝ)).mpr (riffles_le (Nat.log 2 (N - 1)) (k + 1))
  rw [time]; push_cast at few ⊢
  linarith [mul_le_mul_of_nonneg_left few hρ'.le]

/-- **Any fixed number `p ≥ 2` of hands**: riffles and two routes are within any factor above `(9 / 2) p / ((p - 1) (1 - 3 ε / 2))` of the fastest
script, for every large deck that needs `p` hands and all constant prices. -/
theorem many_hands_factor {p k : ℕ} (p2 : 2 ≤ p) {ρ x y c : ℚ} (hρ : 0 < ρ) (hxy : 0 < x + y) (hc : 0 ≤ c) {X : ℝ} (X0 : 0 ≤ X)
    (hX : 9 / 2 * p < X * ((p - 1) * (1 - 3 / 2 * (1 / 2 ^ k)))) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ cap, (p - 1) * cap < N → N ≤ p * cap →
    ∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays cap N 0 0 ∧ as.tv N 0 0 ≤ 1 / 2 ^ k ∧
      ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' → bs.tv N r r' ≤ 1 / 2 ^ k →
        ((as.time (constant ρ x y c) N 0 : ℚ) : ℝ) ≤ X * (bs.time (constant ρ x y c) N r : ℚ) := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have p1 : (2 : ℝ) ≤ p := by exact_mod_cast p2
  set e : ℝ := 3 / 2 * (1 / 2 ^ k)
  have e1 : 0 < 1 - e := by
    by_contra neg
    have : X * ((p - 1) * (1 - e)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos X0 (mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp neg))
    linarith
  set D : ℝ := ρ * (3 * p * (k + 6)) + handCuts p * (x + y + 2 * c)
  obtain ⟨N₁, h3, h1⟩ := log_large ((D + 2 * X * ρ * (p - 1)) / (ρ * (X * ((p - 1) * (1 - e)) - 9 / 2 * p)))
  obtain ⟨N₂, -, h2⟩ := log_large ((2 * p * (ρ / (x + y) + 1) : ℚ) : ℝ)
  obtain ⟨N₃, -, h4⟩ := log_large (2 / (1 - e))
  refine ⟨max (max N₁ N₂) (max N₃ (enough p k * (p * p) + 2 * p)), fun N hN cap needs hcap => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨⟨N1, N2⟩, N3', N4⟩ := hN
  have N3 := h3.trans N1
  have dear := dear_large hρ.le hxy (by omega) N3 hcap (h2 N N2)
  obtain ⟨⟨t, as, plays, tv, time⟩, low⟩ := many_hands_between p2 hcap k N4 rfl hρ.le hc dear
  refine ⟨t, as, plays, tv.trans (le_of_eq (by push_cast; rfl)), fun ι _ _ bs r r' h tv' => ?_⟩
  set L := Nat.log 2 (N - 1)
  have time := (Rat.cast_le (K := ℝ)).mpr time
  have few := (Rat.cast_le (K := ℝ)).mpr (riffles_le L (k + 4))
  refine within hρ' hX X0 (h1 N N1) (time.trans ?_) ?_
  · have := mul_le_mul_of_nonneg_left few (by positivity : (0 : ℝ) ≤ ρ * (3 * p))
    simp only [D]; push_cast at this ⊢; linarith
  have low := low ι bs r r' h tv'
  rw [show (3 / 2 * (1 / 2 ^ k) : ℝ) = e from rfl] at low
  have cap2 : 2 ≤ cap := by
    by_contra small
    have : p * cap ≤ p := by have := Nat.mul_le_mul_left p (by omega : cap ≤ 1); omega
    have : 2 * p ≤ N := (Nat.le_add_left _ _).trans N4
    omega
  have cap0 : (0 : ℝ) < cap - 1 := by
    have : (2 : ℝ) ≤ cap := by exact_mod_cast cap2
    linarith
  have room : ((p : ℝ) - 1) * (cap - 1) ≤ N - 1 := by
    have : (((p - 1) * cap + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast needs
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this
    nlinarith
  have rest : 0 ≤ (L : ℝ) - 2 - e * L := by
    have := (div_le_iff₀ e1).mp (h4 N N3'); linarith
  refine le_of_mul_le_mul_left ?_ cap0
  refine le_trans ?_ low
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right room rest) hρ'.le
  linarith

end Shufflemath.HumanTime
