module

public import Shufflemath.FiniteDeck.TwoPileExchangeBridge

@[expose] public section

/-!
# Fast exact distances of the exchange chain

`exchangeChainTV` sums over all transitions, which the kernel does term by term.  Here a law
`v` on `0, …, m` is kept as the single number `∑ v y * W ^ y`.  Removing and adding cards
multiplies generating functions, so one exchange costs the kernel `m + 1` products of large
numbers (`packedStep`), and `W` larger than every count keeps the digits apart.
-/

namespace Shufflemath.HumanTime

open Finset FiniteDeck BernoulliLaplace

variable {N m k W : ℕ}

/-- The numbers `v 0, …, v (n - 1)` as digits in base `W`. -/
def pack (W : ℕ) (v : ℕ → ℕ) (n : ℕ) : ℕ := ∑ y ∈ range n, v y * W ^ y

lemma pack_digit (v : ℕ → ℕ) (hv : ∀ y, v y < W) (n x : ℕ) (hx : x < n) :
    pack W v n / W ^ x % W = v x := by
  have hW : 0 < W := (Nat.zero_le _).trans_lt (hv 0)
  induction n generalizing v x with
  | zero => omega
  | succ n ih =>
    have e : pack W v (n + 1) = v 0 + W * pack W (fun y => v (y + 1)) n := by
      rw [pack, sum_range_succ', pack, mul_sum, add_comm]
      simp only [pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun y _ => by ring
    cases x with
    | zero => rw [e, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hv 0)]
    | succ x =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, e, Nat.add_mul_div_left _ _ hW,
        Nat.div_eq_of_lt (hv 0), zero_add]
      exact ih _ (fun y => hv _) x (by omega)

/-- Ways to give up `k` cards, by what is left of the `x` marked ones. -/
def leave (m k W x : ℕ) : ℕ :=
  ∑ a ∈ range (k + 1), x.choose a * (m - x).choose (k - a) * W ^ (x - a)

/-- Ways to receive `k` cards, by the marked ones among them. -/
def enter (N m k W x : ℕ) : ℕ :=
  ∑ b ∈ range (k + 1), (m - x).choose b * ((N - m) - (m - x)).choose (k - b) * W ^ b

lemma pack_row {x : ℕ} (hx : x ≤ m) :
    pack W (transitionNumerator N m k x) (m + 1) = leave m k W x * enter N m k W x := by
  rw [leave, enter, sum_mul_sum]
  simp only [pack, transitionNumerator, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : x < a
  · refine (sum_eq_zero fun y _ => ?_).trans (sum_eq_zero fun b _ => ?_).symm <;>
      simp [Nat.choose_eq_zero_of_lt ha]
  symm
  refine sum_bij_ne_zero (fun b _ _ => x - a + b) (fun b _ nz => ?_) (fun _ _ _ _ _ _ h => by omega)
    (fun y hy nz => ?_) (fun b hb _ => ?_)
  · have : b ≤ m - x := by
      by_contra h
      exact nz (by simp [Nat.choose_eq_zero_of_lt (not_le.mp h)])
    rw [mem_range]; omega
  · have h1 : x - a ≤ y := by by_contra h; exact nz (by simp [h])
    have h2 : y - (x - a) ≤ k := by by_contra h; exact nz (by simp [h])
    refine ⟨y - (x - a), by rw [mem_range]; omega, ?_, by omega⟩
    have e : y = x - a + (y - (x - a)) := by omega
    simp only [h1, h2, dite_true, ite_true] at nz
    intro z
    apply nz
    rw [show W ^ y = W ^ (x - a) * W ^ (y - (x - a)) by rw [← pow_add, ← e]]
    rw [← z]; ring
  · have : b ≤ k := by rw [mem_range] at hb; omega
    simp only [Nat.le_add_right, Nat.add_sub_cancel_left, this, dite_true, ite_true, pow_add]
    ring

/-- One exchange, on counts. -/
def countStep (N m k : ℕ) (v : ℕ → ℕ) (y : ℕ) : ℕ :=
  ∑ x ∈ range (m + 1), v x * transitionNumerator N m k x y

/-- One exchange, on the packed counts. -/
def packedStep (N m k W G : ℕ) : ℕ :=
  ∑ x ∈ range (m + 1), G / W ^ x % W * (leave m k W x * enter N m k W x)

lemma packedStep_eq (v : ℕ → ℕ) (hv : ∀ y, v y < W) :
    packedStep N m k W (pack W v (m + 1)) = pack W (countStep N m k v) (m + 1) := by
  simp only [packedStep, pack, countStep, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have := pack_digit v hv (m + 1) x (mem_range.mp hx)
  rw [pack] at this
  rw [this, ← pack_row (by rw [mem_range] at hx; omega), pack, mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- Everything starts at `m`. -/
def countStart (m x : ℕ) : ℕ := if x = m then 1 else 0

/-- Counts after `X` exchanges, packed. -/
def packedRun (N m k W : ℕ) : ℕ → ℕ
  | 0 => W ^ m
  | X + 1 => packedStep N m k W (packedRun N m k W X)

/-- A bound for the number of ways to exchange from any count. -/
def ways (N m k : ℕ) : ℕ := m.choose k * N.choose k

lemma row_total {x : ℕ} (hx : x ≤ m) (hm : m ≤ N) :
    ∑ y ∈ range (m + 1), transitionNumerator N m k x y ≤ ways N m k := by
  have e := pack_row (N := N) (k := k) (W := 1) hx
  simp only [pack, leave, enter, one_pow, mul_one] at e
  rw [e, nat_vandermonde, nat_vandermonde, ways, Nat.add_sub_cancel' hx]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose k (by omega))

lemma countStep_total (hm : m ≤ N) (v : ℕ → ℕ) :
    ∑ y ∈ range (m + 1), countStep N m k v y ≤ (∑ x ∈ range (m + 1), v x) * ways N m k := by
  simp only [countStep]
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (row_total (by rw [mem_range] at hx; omega) hm)

lemma countStep_out (v : ℕ → ℕ) {y : ℕ} (hy : m < y) : countStep N m k v y = 0 := by
  refine sum_eq_zero fun x hx => ?_
  rw [mem_range] at hx
  rw [transitionNumerator, sum_eq_zero, mul_zero]
  intro a _
  by_cases ha : x < a
  · simp [Nat.choose_eq_zero_of_lt ha]
  · simp only
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt (show m - x < y - (x - a) by omega)]; simp
    · rfl
    · rfl

lemma counts_le (hm : m ≤ N) (X y : ℕ) :
    (countStep N m k)^[X] (countStart m) y ≤ ways N m k ^ X := by
  have total : ∑ y ∈ range (m + 1), (countStep N m k)^[X] (countStart m) y ≤ ways N m k ^ X := by
    induction X with
    | zero => simp [countStart]
    | succ X ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      exact (countStep_total hm _).trans (Nat.mul_le_mul_right _ ih)
  by_cases hy : y < m + 1
  · exact (single_le_sum (f := (countStep N m k)^[X] (countStart m)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hy)).trans total
  · refine le_of_eq_of_le ?_ (Nat.zero_le _)
    cases X with
    | zero => simp [countStart, show y ≠ m by omega]
    | succ X => rw [Function.iterate_succ_apply']; exact countStep_out _ (by omega)

lemma packedRun_eq (hm : m ≤ N) (hk : k ≤ m) (X : ℕ) (hW : ways N m k ^ X < W) :
    packedRun N m k W X = pack W ((countStep N m k)^[X] (countStart m)) (m + 1) := by
  have pos : 0 < ways N m k := Nat.mul_pos (Nat.choose_pos hk) (Nat.choose_pos (hk.trans hm))
  induction X with
  | zero => simp [packedRun, pack, countStart]
  | succ X ih =>
    have small : ways N m k ^ X < W := (Nat.pow_le_pow_right pos (Nat.le_succ X)).trans_lt hW
    rw [packedRun, ih small, packedStep_eq _ fun y => (counts_le hm X y).trans_lt small,
      Function.iterate_succ_apply']

lemma run_counts (v : ℕ → ℕ) (E : ℕ) (X : ℕ) (p : ExchangeArray)
    (hp : ∀ x : ExchangeState m, exchangeArrayGet m p x = (v x : ℚ) / E) (y : ExchangeState m) :
    exchangeArrayGet m (runExchangeArray m X (exchangeTable N m k) p) y =
      ((countStep N m k)^[X] v y : ℚ) / (E * transitionDenominator N m k ^ X : ℕ) := by
  induction X generalizing v E p with
  | zero => simpa [runExchangeArray] using hp y
  | succ X ih =>
    rw [runExchangeArray, ih (countStep N m k v) (E * transitionDenominator N m k), pow_succ',
      mul_assoc, Function.iterate_succ_apply]
    intro x
    rw [stepExchangeArray, exchangeArrayGet_ofFn, countStep, sum_range]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun z _ => ?_
    rw [hp, exchangeTable_getElem, exchangeMatrix, transitionWeight, div_mul_div_comm]

/-- `|a - b|`. -/
def gap (a b : ℕ) : ℕ := a - b + (b - a)

lemma gap_cast (a b : ℕ) : (gap a b : ℚ) = |(a : ℚ) - b| := by
  rcases le_total a b with h | h
  · rw [gap, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [gap, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

/-- Sum of all differences between the counts `G` and the target, over a common denominator. -/
def packedGap (N m W T G : ℕ) : ℕ := ∑ y ∈ range (m + 1),
  gap (G / W ^ y % W * N.choose m) (m.choose y * (N - m).choose (m - y) * T)

/-- The distance, computed from the packed counts. -/
theorem exchangeChainTV_eq_packed (hm : m ≤ N) (hk : k ≤ min m (N - m)) (X : ℕ)
    (hW : ways N m k ^ X < W) :
    exchangeChainTV N m k X = (packedGap N m W (transitionDenominator N m k ^ X)
      (packedRun N m k W X) : ℚ) / (2 * (transitionDenominator N m k ^ X * N.choose m) : ℕ) := by
  have pos : 0 < transitionDenominator N m k :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have posN : 0 < N.choose m := Nat.choose_pos hm
  have start : ∀ x : ExchangeState m,
      exchangeArrayGet m (exchangeInitialArray m) x = (countStart m x : ℚ) / (1 : ℕ) := by
    intro x
    rw [exchangeInitialArray, exchangeArrayGet_ofFn, exchangeInitial, countStart]
    split_ifs <;> simp
  rw [exchangeChainTV, vectorTV, packedGap, packedRun_eq hm (hk.trans (min_le_left _ _)) X hW, sum_range]
  push_cast
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [pack_digit _ (fun y => (counts_le hm X y).trans_lt hW) _ _ y.isLt, gap_cast,
    exchangeArrayAsVector, exchangeRun, run_counts _ 1 X _ start y, exchangeTarget]
  have a : (0 : ℚ) < transitionDenominator N m k ^ X := by positivity
  have b : (0 : ℚ) < N.choose m := by positivity
  push_cast
  rw [one_mul, div_sub_div _ _ a.ne' b.ne', abs_div, abs_of_pos (mul_pos a b)]
  rw [mul_comm ((transitionDenominator N m k : ℚ) ^ X) ((_ : ℚ) * _)]
  field_simp

/-- What the kernel checks to bound a distance by `x / y`. -/
def ChainBelow (N m k W X x y : ℕ) : Prop :=
  let T := transitionDenominator N m k ^ X
  ways N m k ^ X < W ∧ packedGap N m W T (packedRun N m k W X) * y ≤ x * (2 * (T * N.choose m))

instance (N m k W X x y : ℕ) : Decidable (ChainBelow N m k W X x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem chain_le {X x y : ℕ} (hm : m ≤ N) (hk : k ≤ min m (N - m)) (hy : 0 < y)
    (h : ChainBelow N m k W X x y) : exchangeChainTV N m k X ≤ (x : ℚ) / y := by
  have pos : 0 < transitionDenominator N m k :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have posN : 0 < N.choose m := Nat.choose_pos hm
  rw [exchangeChainTV_eq_packed hm hk X h.1, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h.2

end Shufflemath.HumanTime
