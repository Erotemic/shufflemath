module

public import Shufflemath.HumanTime.Blocks

@[expose] public section

/-!
# The least dimension, computed by the kernel

Column `c` of the table lists, for every number `m` of cards, what they must give if at most `c`
cards can be free, in quarter bits.  It follows from column `c - 1` and its own earlier entries,
so the kernel holds two columns at a time, each packed into one number.  `grows` says that the
result is as `dim_ge` wants it, and `run_all` lets one pass through the columns test them all.
-/

namespace Shufflemath.HumanTime.BlockTable

/-! ### Packed lists

The kernel is fast on `Nat.add` and the like, less so on the notation for them. -/

/-- `k n`, with `n` evaluated first. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (m + 1)) n

@[simp] lemma force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

/-- Entry `m` of a packed list, of 12 bits. -/
def look (A m : ℕ) : ℕ := Nat.mod (Nat.shiftRight A (Nat.mul 12 m)) 4096

/-- `B` with `x` put at place `m`. -/
def put (B m x : ℕ) : ℕ := Nat.add B (Nat.shiftLeft x (Nat.mul 12 m))

def least (x y : ℕ) : ℕ := cond (Nat.ble x y) x y

lemma least_eq (x y : ℕ) : least x y = min x y := by
  unfold least
  cases h : Nat.ble x y
  · have : ¬x ≤ y := fun l => by simp [Nat.ble_eq_true_of_le l] at h
    simp; omega
  · simp [Nat.le_of_ble_eq_true h]

lemma look_eq (A m : ℕ) : look A m = A / 2 ^ (12 * m) % 4096 := by
  change (A >>> (12 * m)) % 4096 = _
  rw [Nat.shiftRight_eq_div_pow]

lemma look_lt (A m : ℕ) : look A m < 4096 := by rw [look_eq]; exact Nat.mod_lt _ (by norm_num)

lemma put_eq (B m x : ℕ) : put B m x = B + 2 ^ (12 * m) * x := by
  change B + x <<< (12 * m) = _
  rw [Nat.shiftLeft_eq, mul_comm]

/-- Entries below `m` do not see what is added from `m` on. -/
lemma look_add_low {B m x j : ℕ} (h : j < m) : look (B + 2 ^ (12 * m) * x) j = look B j := by
  rw [look_eq, look_eq]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show 2 ^ (12 * (j + d + 1)) * x = 2 ^ (12 * j) * (4096 * (2 ^ (12 * d) * x)) by
    rw [show 12 * (j + d + 1) = 12 * j + (12 + 12 * d) by ring, pow_add, pow_add]; ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

lemma look_add_high {B m x j : ℕ} (hB : B < 2 ^ (12 * m)) (h : m ≤ j) :
    look (B + 2 ^ (12 * m) * x) j = look x (j - m) := by
  rw [look_eq, look_eq]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, mul_add, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hB, zero_add]

lemma look_put_low {B m x j : ℕ} (h : j < m) : look (put B m x) j = look B j := by
  rw [put_eq, look_add_low h]

lemma look_put {B m x : ℕ} (hB : B < 2 ^ (12 * m)) (hx : x < 4096) : look (put B m x) m = x := by
  rw [put_eq, look_add_high hB le_rfl, Nat.sub_self, look_eq]
  simpa using hx

lemma put_lt {B m x : ℕ} (hB : B < 2 ^ (12 * m)) (hx : x < 4096) :
    put B m x < 2 ^ (12 * (m + 1)) := by
  rw [put_eq, show 12 * (m + 1) = 12 * m + 12 by ring, pow_add]
  nlinarith

/-! ### One column -/

/-- `e` and the binary logarithm of `x < 2 ^ 2 ^ i`; the kernel would compute `Nat.log2` bit by bit. -/
def lg (i : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ e => e)
    (fun i next x e => force (Nat.shiftRight x (Nat.pow 2 i)) fun y =>
      cond (Nat.beq y 0) (next x e) (force (Nat.add e (Nat.pow 2 i)) fun e => next y e)) i

lemma lg_le (i : ℕ) : ∀ x e, x ≠ 0 → 2 ^ lg i x e ≤ 2 ^ e * x := by
  induction i with
  | zero => exact fun x e h => Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
  | succ i ih =>
    intro x e h
    have u : lg (i + 1) x e = force (x >>> 2 ^ i) fun y =>
      cond (Nat.beq y 0) (lg i x e) (force (e + 2 ^ i) fun e => lg i y e) := rfl
    rw [u, force_eq, force_eq]
    cases c : Nat.beq (x >>> 2 ^ i) 0
    · have y0 : x >>> 2 ^ i ≠ 0 := Nat.ne_of_beq_eq_false c
      refine (ih _ _ y0).trans ?_
      rw [pow_add, mul_assoc, Nat.shiftRight_eq_div_pow]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    · exact ih x e h

/-- Quarter bits in `C / (q + 1)`. -/
def gain (C q : ℕ) : ℕ := lg 12 (Nat.div (Nat.pow C 4) (Nat.pow (Nat.succ q) 4)) 0

/-- Entries `c + q` for the next `k` values of `q`: one block, with `q` cards that are not free.
`C` is the binomial coefficient. -/
def one (c k : ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ) (fun _ C _ B K => K C B)
    (fun _ next q C A B K => force (gain C q) fun g =>
      force (put B (Nat.add c q) (least (look A (Nat.add c q)) g)) fun B =>
      force (Nat.succ q) fun q' =>
      force (Nat.div (Nat.mul C (Nat.add c q')) q') fun C => next q' C A B K) k

/-- Entries `d + i` for the next `k` values of `i`: a block of `d` cards that gives `g`, then the
other `i` cards. -/
def more (g d k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ B => B)
    (fun _ next i A B =>
      force (put B (Nat.add d i) (least (look A (Nat.add d i)) (Nat.add g (look B i)))) fun B =>
      force (Nat.succ i) fun i => next i A B) k

/-- Column `c` from column `c - 1`, for up to `N` cards in `p` piles. -/
def step (N p c A : ℕ) : ℕ :=
  force (Nat.mod A (Nat.pow 2 (Nat.mul 12 c))) fun B =>
  one c c 0 1 A B fun C B =>
    force (gain C c) fun g => force (Nat.mul 2 c) fun d =>
    force (Nat.succ (least (Nat.mul p c) N)) fun e =>
    force (more g d (Nat.sub e d) 0 A B) fun B =>
    put B e (Nat.shiftRight A (Nat.mul 12 e))

lemma one_spec {c A : ℕ} (K : ℕ → ℕ → ℕ) (k : ℕ) : ∀ q B, B < 2 ^ (12 * (c + q)) →
    ∃ B', one c k q ((c + q).choose q) A B K = K ((c + (q + k)).choose (q + k)) B' ∧
      B' < 2 ^ (12 * (c + (q + k))) ∧ (∀ j < c + q, look B' j = look B j) ∧
      ∀ i < k, look B' (c + (q + i)) =
        min (look A (c + (q + i))) (gain ((c + (q + i)).choose (q + i)) (q + i)) := by
  induction k with
  | zero => exact fun q B hB => ⟨B, rfl, hB, fun _ _ => rfl, fun _ h => absurd h (by omega)⟩
  | succ k ih =>
    intro q B hB
    set x := least (look A (c + q)) (gain ((c + q).choose q) q)
    have hx : x < 4096 := by
      rw [show x = _ from least_eq _ _]; exact (min_le_left _ _).trans_lt (look_lt _ _)
    obtain ⟨B', e, lt, low, val⟩ := ih (q + 1) (put B (c + q) x) (put_lt hB hx)
    have C : (c + q).choose q * (c + (q + 1)) / (q + 1) = (c + (q + 1)).choose (q + 1) := by
      rw [mul_comm, ← add_assoc, Nat.add_one_mul_choose_eq, Nat.mul_div_cancel _ q.succ_pos]
    refine ⟨B', ?_, by rwa [show q + (k + 1) = q + 1 + k by ring], fun j hj => ?_, fun i hi => ?_⟩
    · have : one c (k + 1) q ((c + q).choose q) A B K = force (gain ((c + q).choose q) q) fun g =>
        force (put B (c + q) (least (look A (c + q)) g)) fun B =>
        force (q + 1) fun q' => force ((c + q).choose q * (c + q') / q') fun C =>
          one c k q' C A B K := rfl
      rw [this, force_eq, force_eq, force_eq, force_eq, C, e, show q + (k + 1) = q + 1 + k by ring]
    · rw [low j (by omega), look_put_low hj]
    · rcases i with _ | i
      · rw [add_zero, low _ (by omega), look_put hB hx]; exact least_eq _ _
      · rw [show q + (i + 1) = q + 1 + i by ring]; exact val i (by omega)

lemma more_spec {g d A : ℕ} (d0 : 0 < d) (k : ℕ) : ∀ i B, B < 2 ^ (12 * (d + i)) →
    more g d k i A B < 2 ^ (12 * (d + (i + k))) ∧
      (∀ j < d + i, look (more g d k i A B) j = look B j) ∧
      ∀ j < k, look (more g d k i A B) (d + (i + j)) =
        min (look A (d + (i + j))) (g + look (more g d k i A B) (i + j)) := by
  induction k with
  | zero => exact fun i B hB => ⟨hB, fun _ _ => rfl, fun _ h => absurd h (by omega)⟩
  | succ k ih =>
    intro i B hB
    set x := least (look A (d + i)) (g + look B i)
    have hx : x < 4096 := by
      rw [show x = _ from least_eq _ _]; exact (min_le_left _ _).trans_lt (look_lt _ _)
    have e : more g d (k + 1) i A B = more g d k (i + 1) A (put B (d + i) x) := by
      have : more g d (k + 1) i A B = force (put B (d + i) x) fun B =>
        force (i + 1) fun i => more g d k i A B := rfl
      rw [this, force_eq, force_eq]
    obtain ⟨lt, low, val⟩ := ih (i + 1) (put B (d + i) x) (put_lt hB hx)
    rw [e]
    refine ⟨by rwa [show i + (k + 1) = i + 1 + k by ring], fun j hj => ?_, fun j hj => ?_⟩
    · rw [low j (by omega), look_put_low hj]
    · rcases j with _ | j
      · rw [add_zero, low _ (by omega), look_put hB hx, low _ (by omega), look_put_low (by omega)]
        exact least_eq _ _
      · rw [show i + (j + 1) = i + 1 + j by ring]; exact val j (by omega)

/-- What a column says, given the one before it. -/
lemma step_spec {N p c : ℕ} (A : ℕ) (c0 : 0 < c) (hp : 2 ≤ p) (hN : 2 * c ≤ N) :
    (∀ m < c, look (step N p c A) m = look A m) ∧ (∀ m, look (step N p c A) m ≤ look A m) ∧
      (∀ q < c, look (step N p c A) (c + q) ≤ gain ((c + q).choose q) q) ∧
      ∀ r, c + c + r ≤ N → c + c + r ≤ p * c → look (step N p c A) (c + c + r) ≤
        gain ((c + c).choose c) c + look (step N p c A) r := by
  set B₀ := A % 2 ^ (12 * c)
  set e := min (p * c) N + 1
  have ce : 2 * c < e := by have := Nat.mul_le_mul_right c hp; omega
  obtain ⟨B₁, h1, lt1, low1, val1⟩ := one_spec (c := c) (A := A) (fun C B =>
    put (more (gain C c) (2 * c) (e - 2 * c) 0 A B) e (A >>> (12 * e))) c 0 B₀
    (Nat.mod_lt _ (by positivity))
  simp only [zero_add, add_zero, Nat.choose_zero_right] at h1 lt1 low1 val1
  set g := gain ((c + c).choose c) c
  have B1 : B₁ < 2 ^ (12 * (2 * c + 0)) := by rwa [add_zero, two_mul]
  obtain ⟨lt2, low2, val2⟩ := more_spec (g := g) (A := A) (by omega : 0 < 2 * c) (e - 2 * c) 0 B₁ B1
  set B₂ := more g (2 * c) (e - 2 * c) 0 A B₁
  simp only [zero_add, add_zero] at lt2 low2 val2
  rw [Nat.add_sub_cancel' ce.le] at lt2
  have all : step N p c A = B₂ + 2 ^ (12 * e) * (A >>> (12 * e)) := by
    rw [← put_eq, ← h1]
    have : step N p c A = force B₀ fun B => one c c 0 1 A B fun C B =>
      force (gain C c) fun g => force (2 * c) fun d => force (least (p * c) N + 1) fun e =>
      force (more g d (e - d) 0 A B) fun B => put B e (A >>> (12 * e)) := rfl
    simp only [this, force_eq, least_eq]; rfl
  have low : ∀ m < e, look (step N p c A) m = look B₂ m := fun m h => by rw [all, look_add_low h]
  have first : ∀ m < c, look (step N p c A) m = look A m := fun m h => by
    rw [low m (by omega), low2 m (by omega), low1 m h]
    conv_rhs => rw [← Nat.mod_add_div A (2 ^ (12 * c))]
    exact (look_add_low h).symm
  have mid : ∀ q < c, look (step N p c A) (c + q) =
      min (look A (c + q)) (gain ((c + q).choose q) q) := fun q h => by
    rw [low _ (by omega), low2 _ (by omega), val1 q h]
  have last : ∀ r, 2 * c + r < e → look (step N p c A) (2 * c + r) =
      min (look A (2 * c + r)) (g + look (step N p c A) r) := fun r h => by
    rw [low _ h, low r (by omega), val2 r (by omega)]
  refine ⟨first, fun m => ?_, fun q h => (mid q h).le.trans (min_le_right _ _), fun r h h' => ?_⟩
  · rcases lt_or_ge m c with h | h
    · exact (first m h).le
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases lt_or_ge q c with h | h
    · exact (mid q h).le.trans (min_le_left _ _)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← add_assoc, ← two_mul]
    rcases lt_or_ge (2 * c + r) e with h | h
    · exact (last r h).le.trans (min_le_left _ _)
    · rw [all, look_add_high lt2 h, look_eq, look_eq, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, ← mul_add, Nat.add_sub_cancel' h]
  · rw [← two_mul] at h h' ⊢
    exact (last r (by omega)).le.trans (min_le_right _ _)

/-! ### All columns -/

/-- Column 0: no cards give nothing, and others are impossible. -/
def none (N : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul 12 (Nat.succ N))) 4096

def col (N p : ℕ) : ℕ → ℕ
  | 0 => none N
  | c + 1 => step N p (c + 1) (col N p c)

/-- Test column `c` and the next `k`. -/
def run (N p : ℕ) (test : ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun c A => test c A)
    (fun _ next c A => cond (test c A)
      (force (Nat.succ c) fun c => force (step N p c A) fun A => next c A) false) k

lemma run_all {N p : ℕ} {test : ℕ → ℕ → Bool} {k : ℕ} (h : run N p test k 0 (none N) = true) :
    ∀ c ≤ k, test c (col N p c) = true := by
  have gen : ∀ k c, run N p test k c (col N p c) = true →
      ∀ i ≤ k, test (c + i) (col N p (c + i)) = true := by
    intro k
    induction k with
    | zero => exact fun c h i hi => by rw [Nat.le_zero.mp hi]; exact h
    | succ k ih =>
      intro c h i hi
      have e : run N p test (k + 1) c (col N p c) = cond (test c (col N p c))
        (force (c + 1) fun c' => force (step N p c' (col N p c)) fun A => run N p test k c' A)
        false := rfl
      rw [e, force_eq, force_eq, Bool.cond_false_right, Bool.and_eq_true] at h
      rcases i with _ | i
      · exact h.1
      · rw [show c + (i + 1) = c + 1 + i by ring]; exact ih (c + 1) h.2 i (by omega)
  intro c hc
  have := gen k 0 h c hc
  rwa [zero_add] at this

/-- The fourth root of 2. -/
noncomputable def root : ℝ := 2 ^ (1 / 4 : ℝ)

lemma root_pow : root ^ 4 = 2 := by
  rw [root, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

lemma root_ge : 1 ≤ root := Real.one_le_rpow (by norm_num) (by norm_num)

/-- The dimension that `m` cards must give, if at most `c` can be free. -/
noncomputable def dim (N p m c : ℕ) : ℝ := root ^ look (col N p c) m

lemma gain_le {C q : ℕ} (h : q + 1 ≤ C) : root ^ gain C q * (q + 1) ≤ C := by
  have r0 : 0 ≤ root := zero_le_one.trans root_ge
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Nat.cast_nonneg _) ?_
  rw [mul_pow, ← pow_mul, mul_comm (gain C q), pow_mul, root_pow]
  have pos : C ^ 4 / (q + 1) ^ 4 ≠ 0 :=
    (Nat.div_pos (Nat.pow_le_pow_left h 4) (by positivity)).ne'
  have a : 2 ^ gain C q ≤ C ^ 4 / (q + 1) ^ 4 := by
    have := lg_le 12 (C ^ 4 / (q + 1) ^ 4) 0 pos
    rwa [pow_zero, one_mul] at this
  exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp a

theorem grows {N p cap : ℕ} (hp : 2 ≤ p) (hN : 2 * cap ≤ N) : Grows N p cap (dim N p) := by
  have zero : ∀ c ≤ cap, look (col N p c) 0 = 0 := by
    intro c
    induction c with
    | zero =>
      intro _
      rw [look_eq, mul_zero, pow_zero, Nat.div_one]
      have e : col N p 0 = 2 ^ (12 * (N + 1)) - 2 ^ 12 := rfl
      rw [e, show (4096 : ℕ) = 2 ^ 12 by norm_num]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (pow_dvd_pow 2 (by omega)) dvd_rfl)
    | succ c ih =>
      intro h
      exact ((step_spec _ c.succ_pos hp (by omega)).1 0 c.succ_pos).trans (ih (by omega))
  have mono : ∀ m f c, f ≤ c → c ≤ cap → look (col N p c) m ≤ look (col N p f) m := by
    intro m f c fc
    induction c, fc using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ c _ ih =>
      exact fun h => ((step_spec _ c.succ_pos hp (by omega)).2.1 m).trans (ih (by omega))
  refine ⟨fun c hc => by rw [dim, zero c hc, pow_zero], fun m mN c hc f fc m0 big fm => ?_⟩
  have f0 : 0 < f := Nat.pos_of_ne_zero fun z => by rw [z, mul_zero] at big; omega
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero f0.ne'
  set f := f' + 1
  obtain ⟨-, -, short, long⟩ := step_spec (N := N) (p := p) (col N p f') f0 hp (by omega)
  set q := min f (m - f)
  have key : look (col N p c) m ≤ gain ((f + q).choose q) q + look (col N p f) (m - f - q) := by
    refine (mono m f c fc hc).trans ?_
    rcases lt_or_ge (m - f) f with h | h
    · have e : q = m - f := min_eq_right h.le
      have := short (m - f) h
      rw [Nat.add_sub_cancel' fm] at this
      rw [e, Nat.add_sub_cancel' fm]
      exact this.trans (Nat.le_add_right _ _)
    · have e : q = f := min_eq_left h
      have := long (m - f - f) (by omega) (by omega)
      rw [show f + f + (m - f - f) = m by omega] at this
      rw [e]
      exact this
  have ch : q + 1 ≤ (f + q).choose q := by
    have := Nat.choose_le_choose q (show 1 + q ≤ f + q by omega)
    rwa [add_comm 1 q, Nat.choose_succ_self_right] at this
  have r0 : 0 ≤ root := zero_le_one.trans root_ge
  calc dim N p m c * ((min f (m - f) : ℕ) + 1 : ℝ)
      ≤ root ^ (gain ((f + q).choose q) q + look (col N p f) (m - f - q)) * (q + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ root_ge key) (by positivity)
    _ = root ^ gain ((f + q).choose q) q * (q + 1) * dim N p (m - f - q) f := by
        rw [pow_add, dim]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (gain_le ch) (pow_nonneg r0 _)

end Shufflemath.HumanTime.BlockTable
