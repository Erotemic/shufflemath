module

public import Shufflemath.HumanTime.Damping
public import Shufflemath.HumanTime.Faulty
public import Shufflemath.HumanTime.OneHand
public import Shufflemath.HumanTime.Slices

@[expose] public section

/-!
# Any riffle that is sometimes an ideal one

`WordLaw.Has Q θ s`: on a pile of `s` cards the riffle `Q` is at least `θ` times the ideal one.  Then passes make the pile uniform:
if `R` ideal passes come within `1 / 4`, each block of `R` passes shrinks the spread of any statistic by `1 - θ ^ R / 2` (`turns_near`).

* a riffle that fails with probability `δ` has `θ = 1 - δ` (`has_faulty`);
* a clumpy riffle that stays in its packet with probability `ρ` has `θ = (2 min ρ (1 - ρ)) ^ s` (`has_clumpy`);
* a clumpy riffle that also fails has the product (`WordLaw.Has.fail`).
-/

namespace Shufflemath.HumanTime

open Function Finset Equiv FiniteDeck

variable {s : ℕ} {ρ δ θ : ℝ} {Q : WordLaw}

/-- At least `θ` times the ideal riffle. -/
structure WordLaw.Has (Q : WordLaw) (θ : ℝ) (s : ℕ) : Prop where
  pos : 0 < θ
  le : ∀ F : List Bool → ℝ, (∀ w, w.length = s → 0 ≤ F w) → θ * HumanTime.coin s F ≤ Q.mean s F

lemma has_coin (s : ℕ) : WordLaw.coin.Has 1 s := ⟨one_pos, fun F _ => by rw [one_mul]; rfl⟩

/-- Failures on top. -/
lemma WordLaw.Has.fail (h : Q.Has θ s) (h0 : 0 ≤ δ) (h1 : δ < 1) : (WordLaw.mix h0 h1.le .still Q).Has ((1 - δ) * θ) s := by
  refine ⟨mul_pos (by linarith) h.pos, fun F hF => ?_⟩
  have a : 0 ≤ WordLaw.still.mean s F := hF _ (by simp)
  have b := mul_le_mul_of_nonneg_left (h.le F hF) (show 0 ≤ 1 - δ by linarith)
  change _ ≤ δ * WordLaw.still.mean s F + (1 - δ) * Q.mean s F
  nlinarith [mul_nonneg h0 a]

lemma has_faulty (h0 : 0 ≤ δ) (h1 : δ < 1) (s : ℕ) : (WordLaw.faulty h0 h1.le).Has (1 - δ) s := by
  have := (has_coin s).fail h0 h1
  rwa [mul_one] at this

lemma has_clumpy (h0 : 0 < ρ) (h1 : ρ < 1) (s : ℕ) : (WordLaw.clumpy h0.le h1.le).Has ((2 * min ρ (1 - ρ)) ^ s) s := by
  set μ := min ρ (1 - ρ) with hμ
  have m0 : 0 < μ := lt_min h0 (by linarith)
  have key : ∀ s (b : Bool) (F : List Bool → ℝ), (∀ w, w.length = s → 0 ≤ F w) → (2 * μ) ^ s * coin s F ≤ clump ρ b s F := fun s => by
    induction s with
    | zero => intro b F _; simp [coin, clump]
    | succ s ih =>
      intro b F hF
      have c : ∀ c : Bool, 0 ≤ coin s fun w => F (c :: w) := fun c =>
        (coin_const s 0).ge.trans (coin_mono fun w hw => hF _ (by simp [hw]))
      have g : ∀ c, (2 * μ) ^ s * coin s (fun w => F (c :: w)) ≤ clump ρ c s fun w => F (c :: w) := fun c =>
        ih c _ fun w hw => hF _ (by simp [hw])
      have p : 0 < (2 * μ) ^ s := by positivity
      have x := mul_nonneg p.le (c b)
      have y := mul_nonneg p.le (c !b)
      have a1 := mul_le_mul (min_le_left ρ (1 - ρ)) (g b) x h0.le
      have a2 := mul_le_mul (min_le_right ρ (1 - ρ)) (g !b) y (by linarith)
      have e : coin s (fun w => F (false :: w)) + coin s (fun w => F (true :: w)) =
          coin s (fun w => F (b :: w)) + coin s fun w => F ((!b) :: w) := by cases b <;> simp [add_comm]
      rw [clump, coin, e, pow_succ]
      rw [← hμ] at a1 a2
      linarith
  refine ⟨by positivity, fun F hF => ?_⟩
  have a := key s true F hF
  have b := key s false F hF
  change _ ≤ 1 / 2 * clump ρ true s F + (1 - 1 / 2) * clump ρ false s F
  linarith

/-! ### One pile -/

/-- The order that the word `w` gives a pile of `s` cards. -/
noncomputable def order (s : ℕ) (w : List Bool) : Perm (Fin s) := wordDestEquiv s fun j => w.getD j false

lemma riffle_order {w : List Bool} (hw : w.length = s) (v : Fin s → ℕ) : riffle w (List.ofFn v) = List.ofFn (v ∘ order s w) := by
  have e : w = List.ofFn fun j : Fin s => w.getD j false :=
    List.ext_getElem (by simp [hw]) fun i h h' => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  conv_lhs => rw [e]
  exact riffle_ofFn _ v

/-- One pass, seen by a statistic of the order. -/
noncomputable def onePassBy (Q : WordLaw) (s : ℕ) (g : Perm (Fin s) → ℝ) (q : Perm (Fin s)) : ℝ := Q.mean s fun w => g (q * order s w)

lemma passBy_mean (Q : WordLaw) (r : ℕ) (q : Perm (Fin s)) : Mean (fun _ : Perm (Fin s) => True) fun g => (onePassBy Q s)^[r] g q := by
  induction r generalizing q with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ h => h _ trivial⟩
  | succ r ih =>
    simp only [iterate_succ_apply']
    have M := Q.is s
    exact ⟨fun f g => by simp only [onePassBy, (ih _).add, M.add], fun c f => by simp only [onePassBy, (ih _).mul, M.mul],
      by simp only [onePassBy, (ih _).one, M.one], fun f g h => M.mono _ _ fun w _ => (ih _).mono f g h⟩

lemma avg_passBy (Q : WordLaw) (r : ℕ) (g : Perm (Fin s) → ℝ) : avg ((onePassBy Q s)^[r] g) = avg g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iterate_succ_apply', ← ih]
    generalize (onePassBy Q s)^[r] g = f
    have M := Q.is s
    have e : ∑ q, onePassBy Q s f q = ∑ q, f q := by
      simp only [onePassBy]
      rw [← M.sum]
      refine (M.congr fun w _ => ?_).trans (M.const _)
      exact Equiv.sum_comp (Equiv.mulRight (order s w)) f
    rw [avg, avg, e]

/-- `r` passes of the script. -/
theorem run_passes {ι : Type*} [DecidableEq ι] (Q : WordLaw) (i : ι) (r : ℕ) (f : (ι → List ℕ) → ℝ) (S : ι → List ℕ) (v : Fin s → ℕ)
    (h : S i = List.ofFn v) : Script.run Q (List.replicate r (.riffle i)) f S =
      (onePassBy Q s)^[r] (fun q => f (update S i (List.ofFn (v ∘ q)))) 1 := by
  have all : ∀ q : Perm (Fin s), Script.run Q (List.replicate r (.riffle i)) f (update S i (List.ofFn (v ∘ q))) =
      (onePassBy Q s)^[r] (fun q => f (update S i (List.ofFn (v ∘ q)))) q := by
    induction r with
    | zero => intro q; rfl
    | succ r ih =>
      intro q
      rw [List.replicate_succ, Script.run, iterate_succ_apply', onePassBy]
      simp only [Action.by, WordLaw.mixer, update_self, List.length_ofFn, update_idem]
      refine (Q.is s).congr fun w hw => ?_
      rw [riffle_order hw, comp_assoc, ← ih]; rfl
  have := all 1
  rwa [Perm.coe_one, comp_id, ← h, update_eq_self] at this

lemma passBy_coin (hs : 0 < s) (r : ℕ) {g : Perm (Fin s) → ℝ} {w : ℝ} (hg : Within w g) (q : Perm (Fin s)) :
    |(onePassBy .coin s)^[r] g q - avg g| ≤ w * (rifflePassTV s r : ℚ) := by
  have e : ∀ q, (onePassBy .coin s)^[r] g q = ex (powConv (singleRiffleLaw s) r) fun p => g (q * p) := by
    induction r generalizing g with
    | zero =>
      intro q
      have e : powConv (singleRiffleLaw s) 0 = Dist.pointMass (1 : Perm (Fin s)) := rfl
      classical
      rw [e, ex, Finset.sum_eq_single 1] <;> simp +contextual [Dist.mass_pointMass]
    | succ r ih =>
      intro q
      have one : Within w (onePassBy .coin s g) := by
        obtain ⟨lo, h⟩ := hg
        have M := passBy_mean (s := s) WordLaw.coin 1
        exact ⟨lo, fun q => ⟨((M q).const lo).ge.trans ((M q).mono _ _ fun x _ => (h x).1),
          ((M q).mono _ _ fun x _ => (h x).2).trans ((M q).const _).le⟩⟩
      rw [iterate_succ_apply, ih one, powConv_succ', ex_conv]
      congr 1; funext p
      have := coin_eq_sum (s := s) fun u => g (q * p * order s u)
      change coin s _ = _
      rw [this, singleRiffleLaw, ex_map, ex_uniform]
      simp [order, mul_assoc]
  rw [e, rifflePassTV_eq_tv _ hs r, ← avg_mul_left q g]
  exact abs_ex_sub_avg_le _ (hg.comp _)

lemma turns_ge (h : Q.Has θ s) (r : ℕ) {g : Perm (Fin s) → ℝ} (hg : ∀ q, 0 ≤ g q) (q : Perm (Fin s)) :
    θ ^ r * (onePassBy .coin s)^[r] g q ≤ (onePassBy Q s)^[r] g q := by
  induction r generalizing q with
  | zero => simp
  | succ r ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    have c0 : ∀ q, 0 ≤ (onePassBy .coin s)^[r] g q := fun q =>
      ((passBy_mean WordLaw.coin r q).const 0).ge.trans ((passBy_mean WordLaw.coin r q).mono _ _ fun x _ => hg x)
    have p := pow_pos h.pos r
    calc _ = θ * coin s fun w => θ ^ r * (onePassBy .coin s)^[r] g (q * order s w) := by rw [coin_mul, pow_succ', mul_assoc]; rfl
      _ ≤ Q.mean s fun w => θ ^ r * (onePassBy .coin s)^[r] g (q * order s w) := h.le _ fun w _ => mul_nonneg p.le (c0 _)
      _ ≤ _ := (Q.is s).mono _ _ fun w _ => ih _

/-- A block of `R` passes. -/
lemma turns_shrink (h : Q.Has θ s) (hs : 0 < s) {R : ℕ} (hR : rifflePassTV s R ≤ 1 / 4) {g : Perm (Fin s) → ℝ} {w : ℝ} (hg : Within w g) :
    Within ((1 - θ ^ R / 2) * w) ((onePassBy Q s)^[R] g) := by
  have w0 := hg.nonneg
  obtain ⟨lo, b⟩ := hg
  have p := pow_pos h.pos R
  have near := fun q => abs_le.mp ((passBy_coin hs R ⟨lo, b⟩ q).trans (mul_le_mul_of_nonneg_left (by
    have := (Rat.cast_le (K := ℝ)).mpr hR; push_cast at this; exact this) w0))
  have cut : ∀ (P : WordLaw) c q, (onePassBy P s)^[R] (fun x => g x + -c) q = (onePassBy P s)^[R] g q - c := fun P c q => by
    rw [(passBy_mean P R q).add g fun _ => -c, (passBy_mean P R q).const]; ring
  have cut' : ∀ (P : WordLaw) c q, (onePassBy P s)^[R] (fun x => c + -1 * g x) q = c - (onePassBy P s)^[R] g q := fun P c q => by
    rw [(passBy_mean P R q).add (fun _ => c) fun x => -1 * g x, (passBy_mean P R q).mul, (passBy_mean P R q).const]; ring
  refine ⟨lo + θ ^ R * (avg g - lo - w * (1 / 4)), fun q => ?_⟩
  have low := turns_ge h R (g := fun x => g x + -lo) (fun x => by linarith [(b x).1]) q
  have up := turns_ge h R (g := fun x => (lo + w) + -1 * g x) (fun x => by linarith [(b x).2]) q
  rw [cut, cut] at low
  rw [cut', cut'] at up
  have a := mul_le_mul_of_nonneg_left (near q).1 p.le
  have c := mul_le_mul_of_nonneg_left (near q).2 p.le
  constructor <;> nlinarith

/-- **Any riffle that is sometimes an ideal one shuffles a pile.** -/
theorem turns_near (h : Q.Has θ s) (h1 : θ ≤ 1) (hs : 0 < s) {R : ℕ} (hR : rifflePassTV s R ≤ 1 / 4) (n : ℕ) {g : Perm (Fin s) → ℝ} {w : ℝ}
    (hg : Within w g) (q : Perm (Fin s)) : |(onePassBy Q s)^[R * n] g q - avg g| ≤ w * (1 - θ ^ R / 2) ^ n := by
  have all : Within ((1 - θ ^ R / 2) ^ n * w) ((onePassBy Q s)^[R * n] g) := by
    induction n with
    | zero => simpa using hg
    | succ n ih =>
      rw [mul_add, mul_one, add_comm (R * n), iterate_add_apply, pow_succ', mul_assoc]
      exact turns_shrink h hs hR ih
  obtain ⟨lo, b⟩ := all
  have m := avg_mem b
  rw [avg_passBy] at m
  rw [abs_le, mul_comm w]
  constructor <;> linarith [(b q).1, (b q).2, m.1, m.2]

/-- Passes enough for `2 ^ -j`, when `R` ideal ones are enough for `1 / 4`. -/
noncomputable def turnCount (θ : ℝ) (R j : ℕ) : ℕ := R * ⌈2 * j / θ ^ R⌉₊

lemma turns_few (h : Q.Has θ s) (h1 : θ ≤ 1) (hs : 0 < s) {R : ℕ} (hR : rifflePassTV s R ≤ 1 / 4) (j : ℕ) {g : Perm (Fin s) → ℝ} {w : ℝ}
    (hg : Within w g) (q : Perm (Fin s)) : |(onePassBy Q s)^[turnCount θ R j] g q - avg g| ≤ w * (1 / 2 ^ j) := by
  refine (turns_near h h1 hs hR _ hg q).trans (mul_le_mul_of_nonneg_left ?_ hg.nonneg)
  have p := pow_pos h.pos R
  have p1 : θ ^ R ≤ 1 := pow_le_one₀ h.pos.le h1
  set n := ⌈2 * j / θ ^ R⌉₊
  have big : (j : ℝ) ≤ n * (θ ^ R / 2) := by
    have := (div_le_iff₀ p).mp (Nat.le_ceil (2 * j / θ ^ R)); linarith
  have e := Real.add_one_le_exp (-(θ ^ R / 2))
  calc _ ≤ Real.exp (-(θ ^ R / 2)) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    _ = Real.exp (-(n * (θ ^ R / 2))) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-j) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 1)⁻¹ ^ j := by rw [inv_pow, ← Real.exp_natCast_mul, mul_one, Real.exp_neg]
    _ ≤ (1 / 2) ^ j := pow_le_pow_left₀ (by positivity) (by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])) j
    _ = _ := by rw [one_div, inv_pow, one_div]

end Shufflemath.HumanTime
