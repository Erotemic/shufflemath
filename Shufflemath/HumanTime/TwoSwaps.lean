module

public import Shufflemath.HumanTime.SwapNumbers

@[expose] public section

/-!
# Two piles, two exchanges: from numbers to a promise

`two_swaps_near`: riffle two piles `a` times, exchange, `b` times, exchange, `c` times.  If the numbers in `EndNumbers` are in order, the deck is within `t + y` of
uniform, where `t` is what the middle phase leaves.
-/

namespace Shufflemath.HumanTime

open Finset Equiv Function FiniteDeck

variable {N m k a c cap : ℕ} {b : ℕ × ℕ}

/-- A pile of `s` cards that is cut after `t`: `z` bounds the second-order part of `a` riffles, `v` the chance that the ends part. -/
def PileFront (s t a : ℕ) (v z : ℚ) : Prop :=
  2 ≤ s ∧ t ≤ s ∧ (2 * t * (s - t) / (s * (s - 1)) : ℚ) ≤ v ^ 2 ∧ meanSq s (2 ^ a) (secondOrder s (2 ^ a)) ≤ z ^ 2

/-- What bounds the likelihood in front of the exchange, squared. -/
def frontBound (N m k a : ℕ) (v z : ℚ) : ℚ :=
  (1 + (m * v / (2 * 2 ^ a) + z) ^ 2) * (1 + ((N - m : ℕ) * v / (2 * 2 ^ a) + z) ^ 2) * focus N m k

/-- What `y` needs. -/
def EndNumbers (N m k a c : ℕ) (v z l y : ℚ) : Prop := 0 ≤ v ∧ 0 ≤ z ∧ 0 ≤ y ∧ c ∈ Icc 6 12 ∧ m ≤ 50 ∧ N - m ≤ 50 ∧ Swap N m k l ∧
  1 < frontBound N m k a v z ∧ (frontBound N m k a v z - 1) * (l + normFifty c / 10 ^ 10) ≤ (2 * y) ^ 2

instance (s t a : ℕ) (v z : ℚ) : Decidable (PileFront s t a v z) := by unfold PileFront; infer_instance

instance (N m k a c : ℕ) (v z l y : ℚ) : Decidable (EndNumbers N m k a c v z l y) := by unfold EndNumbers; infer_instance

lemma swap_inv (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) : (twoPileSwap N m k hm hk0 hk1)⁻¹ = twoPileSwap N m k hm hk0 hk1 :=
  inv_eq_of_mul_eq_one_left (swap_mul_self _ _ _)

/-- The exchange estimate works with any two upper bounds on the
averaged first-phase densities. -/
lemma swap_ends {l A B : ℚ} (route : Swap N m k l) (left : m ≤ 50) (right : N-m ≤ 50)
    (hc : c ∈ Icc 6 12)
    (x : (avg fun p => folded (slices m (m-k)) (dens m a) p ^ 2) ≤ (A : ℝ))
    (y : (avg fun p => folded (slices (N-m) k) (dens (N-m) a) p ^ 2) ≤ (B : ℝ))
    (bound : 1 < A * B * focus N m k)
    (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Ends N m m m (m-k) k a c hm hm (twoPileSwap N m k hm hk0 hk1)
      (twoPileSwap N m k hm hk0 hk1) (A * B * focus N m k : ℚ) (l : ℚ)
      ((normFifty c / 10 ^ 10 : ℚ) : ℝ) where
  first := by
    have f : crowd (half N m) (half N m) (twoPileSwap N m k hm hk0 hk1)⁻¹ = (focus N m k : ℚ) := by
      rw [swap_inv, crowd, ← sq, ← focus_eq hm hk0 hk1, card_keeps, card_keeps, Fintype.prod_prod_type]
      simp only [room_cells hm hk0 hk1, room_half hm]
      rw [mul_div_assoc]
    rw [f, Rat.cast_mul, Rat.cast_mul]
    have f0 : (0 : ℝ) ≤ (focus N m k : ℚ) := by exact_mod_cast (by unfold focus; positivity : (0 : ℚ) ≤ focus N m k)
    exact mul_le_mul_of_nonneg_right (mul_le_mul x y (avg_sq_nonneg _) ((avg_sq_nonneg _).trans x)) f0
  X1 := by exact_mod_cast bound
  part₀ q hq x hx := by rw [swap_inv]; exact keeps_left _ hm hk0 hk1 hq x hx
  part₁ q hq x hx := by rw [swap_inv]; exact keeps_right _ hm hk0 hk1 hq x hx
  route := by rw [swap_inv]; exact swap_small route hm hk0 hk1
  l0 := by
    obtain ⟨m3, n3, -, -, -, -, one, -⟩ := route
    have : (0 : ℚ) < (min m (N - m) : ℕ) := by exact_mod_cast (by omega : 0 < min m (N - m))
    have : (0 : ℚ) ≤ l := by by_contra c; nlinarith [sq_nonneg ((min m (N - m) : ℕ) : ℚ)]
    exact_mod_cast this
  ν0 := by exact_mod_cast (by positivity : (0 : ℚ) ≤ normFifty c / 10 ^ 10)
  ν1 := by
    have : ∀ c ∈ Icc 6 12, (normFifty c / 10 ^ 10 : ℚ) ≤ 1 := by decide +kernel
    exact_mod_cast this c hc
  last i := by
    have s := route
    fin_cases i
    · exact riffle_keeps (s := m) (by have := s.1; omega) left hc _
    · exact riffle_keeps (s := N - m) (by have := s.2.1; omega) right hc _

lemma EndNumbers.ends {v z l y : ℚ} (h : EndNumbers N m k a c v z l y) (p₀ : PileFront m (m - k) a v z) (p₁ : PileFront (N - m) k a v z)
    (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) : Ends N m m m (m - k) k a c hm hm (twoPileSwap N m k hm hk0 hk1) (twoPileSwap N m k hm hk0 hk1) (frontBound N m k a v z : ℚ) (l : ℚ) ((normFifty c / 10 ^ 10 : ℚ) : ℝ) :=
  swap_ends h.2.2.2.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.1
    (ahead_sq p₀.1 p₀.2.1 a h.1 h.2.1 p₀.2.2.1 p₀.2.2.2)
    (ahead_sq p₁.1 p₁.2.1 a h.1 h.2.1 p₁.2.2.1 p₁.2.2.2)
    h.2.2.2.2.2.2.2.1 hm hk0 hk1

/-- The certificate for one exchange, twice. -/
lemma EndNumbers.near {v z l y : ℚ} (h : EndNumbers N m k a c v z l y) (p₀ : PileFront m (m - k) a v z) (p₁ : PileFront (N - m) k a v z)
    (hm : m < N) (h0m : 0 < m) (hk0 : k ≤ m) (hk1 : k ≤ N - m) {g : Deck N → ℝ} (hg : Within 1 g) (σ : Deck N) :
    |plan (fixedCutDeck hm.le hk0 hk1) (phaseKernel (twoPilePartition_sum N m hm.le)) g [(a, a), b, (c, c)] σ - avg g| ≤ (phaseTV N m b : ℚ) + (y : ℝ) := by
  have := three_phases (h.ends p₀ p₁ hm.le hk0 hk1) hm h0m (b := b) (y := (y : ℝ)) (by exact_mod_cast h.2.2.1) (by exact_mod_cast h.2.2.2.2.2.2.2.2)
    (hg.comp (fixedCutDeck hm.le hk0 hk1)) σ
  rwa [avg_cut hm.le hk0 hk1 g] at this

/-- Transfer an estimate against bounded tests to the physical four-slot script. -/
lemma two_swaps_of_plan (hm : m < N) (hk0 : k ≤ m) (hk1 : k ≤ N-m)
    {δ : ℝ} (estimate : ∀ {g : Deck N → ℝ}, Within 1 g → ∀ σ,
      |plan (fixedCutDeck hm.le hk0 hk1) (phaseKernel (twoPilePartition_sum N m hm.le))
        g [(a,a), b, (c,c)] σ - avg g| ≤ δ)
    (hp : (twoPiles m k (a,a) [b, (c,c)]).Plays cap N 0 0) :
    (twoPiles m k (a,a) [b, (c,c)]).tv N 0 0 ≤ δ := by
  refine hp.tv_le fun E' _ => ?_
  have near := estimate
    (g := fun τ : Deck N => if E' (deck (fixedCutDeck hm.le hk0 hk1 τ)) then (1 : ℝ) else 0) ((within_event E').comp (fixedCutDeck hm.le hk0 hk1)) 1
  rw [avg_cut hm.le hk0 hk1 fun σ => if E' (deck σ) then (1 : ℝ) else 0, avg_event] at near
  change _ ≤ Script.expect _ _ (doCut 0 2 m (newDeck N 0))
  rw [do_split (by decide) hm.le, rounds_eq hm.le hk0 hk1 (twoPilePartition_sum N m hm.le) (a, a) [b, (c, c)] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]
  simp only [onePile_same]
  linarith [(abs_le.mp near).1]

/-- **Riffle both piles `a` times, exchange, riffle them `b.1` and `b.2` times, exchange, `c` times.** -/
theorem two_swaps_near {v z l y t : ℚ} (h : EndNumbers N m k a c v z l y) (p₀ : PileFront m (m - k) a v z) (p₁ : PileFront (N - m) k a v z)
    (mid : rifflePassTV m b.1 + rifflePassTV (N - m) b.2 ≤ t) (hp : (twoPiles m k (a, a) [b, (c, c)]).Plays cap N 0 0) :
    (twoPiles m k (a, a) [b, (c, c)]).tv N 0 0 ≤ (t + y : ℚ) := by
  obtain ⟨m3, n3, hk0, hk1, -⟩ := h.2.2.2.2.2.2.1
  have hm : m < N := by omega
  refine two_swaps_of_plan hm hk0 hk1 ?_ hp
  intro g hg σ
  have near := h.near p₀ p₁ (b := b) hm (by omega) hk0 hk1 hg σ
  have mid : ((phaseTV N m b : ℚ) : ℝ) ≤ (t : ℚ) := Rat.cast_le.mpr mid
  rw [Rat.cast_add]
  exact near.trans (add_le_add_left mid _)

end Shufflemath.HumanTime
