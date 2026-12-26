module

public import Shufflemath.HumanTime.FewCards
public import Shufflemath.HumanTime.Blocks
public import Shufflemath.HumanTime.Tables

@[expose] public section

/-!
# Any number of piles at real sizes: an explicit rate for a nearly even table

`even_fourth` needs decks that are astronomically large for the number of piles.  Here all constants are stays, so the rate is a
check on a few numbers (`Rated`).  Each pile sends `q + 1` cards to `b` partners and `q` to the others (`mixTable`):

* statistics of `k ≤ K` cards keep at most `leaves m g k` of their square, by the recursion of `clean_shrinks`, and there are at
  most `p ^ k` of them for one set of cards (`few_rank`);
* for more cards the trace on `J` cards is shared by many copies (`Fair.eigen_low`).  One value of the generating function bounds that
  trace (`partTrace`), and only the ends of a range of `k` need a check (`Covered`);
* statistics of nearly all cards need many dimensions (`Fair.eigen_top`), among as many cards as they use or more (`Topped`).
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-! ### Few cards: how many statistics there are -/

lemma sum_rank_le {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {W : ℝ → Submodule ℝ V}
    (h : iSupIndep W) (s : Finset ℝ) :
    ∑ a ∈ s, Module.finrank ℝ (W a) ≤ Module.finrank ℝ (⨆ a ∈ s, W a : Submodule ℝ V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have dis : W a ⊓ ⨆ b ∈ s, W b = ⊥ := (h.disjoint_biSup (y := (s : Set ℝ)) (by simpa using ha)).eq_bot
    have := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ b ∈ s, W b)
    rw [dis, finrank_bot, add_zero] at this
    rw [sum_insert ha, Finset.iSup_insert, this]
    omega

/-- On the statistics of the cards `S` a round has at most as many eigenvectors as there are colourings of `S`. -/
lemma few_rank {u : Fin N → C} {κ : Perm (Fin N)} (S : Finset (Fin N)) {s : Finset ℝ} (hs : ∀ a ∈ s, a ≠ 0) :
    ∑ a ∈ s, Module.finrank ℝ (Module.End.eigenspace (round u κ) a ⊓ cleans S : Submodule ℝ _) ≤ Fintype.card C ^ #S := by
  classical
  let W : ℝ → Submodule ℝ (Perm (Fin N) → ℝ) := fun a => Module.End.eigenspace (round u κ) a ⊓ cleans S
  have ind : iSupIndep W := (Module.End.eigenspaces_iSupIndep _).mono fun a => inf_le_left
  refine (sum_rank_le ind s).trans ?_
  let L : Submodule ℝ (Perm (Fin N) → ℝ) :=
    { carrier := {f | f ∈ locals S ∧ Coloured u f}
      zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
      add_mem' := fun hf hg => ⟨add_mem hf.1 hg.1, fun π hπ σ => by simp only [Pi.add_apply, hf.2 π hπ, hg.2 π hπ]⟩
      smul_mem' := fun c f hf => ⟨(locals S).smul_mem c hf.1, fun π hπ σ => by simp only [Pi.smul_apply, hf.2 π hπ]⟩ }
  have sub : ⨆ a ∈ s, W a ≤ L := iSup₂_le fun a ha f hf => by
    refine ⟨cleans_le subset_rfl hf.2, fun π hπ σ => ?_⟩
    have ev := Module.End.mem_eigenspace_iff.mp hf.1
    have : f = a⁻¹ • round u κ f := by rw [ev, smul_smul, inv_mul_cancel₀ (hs a ha), one_smul]
    rw [this, Pi.smul_apply, Pi.smul_apply, round_coloured κ f π hπ]
  refine (Submodule.finrank_mono sub).trans ?_
  let look : L →ₗ[ℝ] ((S → C) → ℝ) :=
    { toFun := fun f x => if h : ∃ σ : Perm (Fin N), ∀ c : S, u (σ c) = x c then f.1 h.choose else 0
      map_add' := fun f g => by funext x; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c f => by funext x; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have inj : Function.Injective look := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    refine Subtype.ext (funext fun σ => ?_)
    have ex : ∃ τ : Perm (Fin N), ∀ c : S, u (τ c) = u (σ c) := ⟨σ, fun _ => rfl⟩
    have := congrFun hf fun c => u (σ c)
    simp only [look, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rw [dite_eq_left ex] at this
    rw [← coloured_eq f.2.1 f.2.2 fun c hc => ex.choose_spec ⟨c, hc⟩, this]; rfl
  refine (LinearMap.finrank_le_finrank_of_injective inj).trans (le_of_eq ?_)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_coe]

/-! ### The check -/

/-- The `b` nearest piles in a circle, and for odd `b` the opposite one. -/
def Partners (p b i j : ℕ) : Prop :=
  let d := (i - j) + (j - i)
  0 < d ∧ (2 * d ≤ b ∨ 2 * (p - d) ≤ b ∨ b % 2 = 1 ∧ 2 * d = p)

instance (p b i j : ℕ) : Decidable (Partners p b i j) := inferInstanceAs (Decidable (_ ∧ _))

lemma Partners.symm {p b i j : ℕ} : Partners p b i j ↔ Partners p b j i := by
  unfold Partners; rw [add_comm (i - j)]

/-- What pile `i` sends to another pile `j`. -/
def mixBlock (p q b i j : ℕ) : ℕ := if Partners p b i j then q + 1 else q

/-- What stays of `s` cards. -/
def stays (p q b s : ℕ) : ℕ := s - ((p - 1) * q + b)

variable {p q b : ℕ} {u : Fin N → Fin p} {κ : Perm (Fin N)}

/-- The table for piles of `n i` cards. -/
def mixTable (q b : ℕ) (n : Fin p → ℕ) (i j : Fin p) : ℕ := if i = j then stays p q b (n i) else mixBlock p q b i j

/-- Every pile has `b` partners and keeps two cards or more. -/
def Regular (q b : ℕ) (n : Fin p → ℕ) : Prop := ∀ i : Fin p, #(univ.filter fun j : Fin p => Partners p b i j) = b ∧ (p - 1) * q + b + 2 ≤ n i

instance (n : Fin p → ℕ) : Decidable (Regular q b n) := inferInstanceAs (Decidable (∀ _, _))

lemma mixTable_symm (n : Fin p → ℕ) (i j : Fin p) : mixTable q b n i j = mixTable q b n j i := by
  unfold mixTable mixBlock
  by_cases e : i = j
  · subst e; rfl
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; exact if_congr Partners.symm rfl rfl

lemma Regular.partners {n : Fin p → ℕ} (h : Regular q b n) (i : Fin p) :
    #((univ.erase i).filter fun j : Fin p => Partners p b i j) = b ∧ #((univ.erase i).filter fun j : Fin p => ¬Partners p b i j) = p - 1 - b := by
  have own : ¬Partners p b i i := by simp [Partners]
  have one : #((univ.erase i).filter fun j : Fin p => Partners p b i j) = b := by
    rw [filter_erase, erase_eq_of_notMem (by simp [own]), (h i).1]
  refine ⟨one, ?_⟩
  have := card_filter_add_card_filter_not (s := univ.erase i) fun j : Fin p => Partners p b i j
  rw [one, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
  omega

/-- A product over a row has three different factors. -/
lemma Regular.prod_row {n : Fin p → ℕ} (h : Regular q b n) (i : Fin p) (f : ℕ → ℕ) :
    ∏ j, f (mixTable q b n i j) = f q ^ (p - 1 - b) * f (q + 1) ^ b * f (stays p q b (n i)) := by
  rw [← mul_prod_erase _ _ (mem_univ i), ← prod_filter_mul_prod_filter_not (univ.erase i) fun j : Fin p => Partners p b i j,
    prod_congr rfl (g := fun _ => f (q + 1)), prod_congr (s₁ := (univ.erase i).filter fun j : Fin p => ¬Partners p b i j) rfl (g := fun _ => f q),
    prod_const, prod_const, (h.partners i).1, (h.partners i).2, mixTable, ite_eq_left rfl]
  · ring
  all_goals
    intro j hj
    obtain ⟨a, c⟩ := mem_filter.mp hj
    rw [mixTable, ite_eq_right (ne_of_mem_erase a).symm, mixBlock]
    simp [c]

lemma Regular.sum_row {n : Fin p → ℕ} (h : Regular q b n) (i : Fin p) : ∑ j, mixTable q b n i j = n i := by
  have := h.prod_row i fun x => 2 ^ x
  rw [prod_pow_eq_pow_sum] at this
  have e : ∑ j, mixTable q b n i j = q * (p - 1 - b) + (q + 1) * b + stays p q b (n i) :=
    Nat.pow_right_injective le_rfl (this.trans (by beta_reduce; rw [pow_add _ (_ + _), pow_add _ (q * _), pow_mul, pow_mul]))
  have le : b ≤ p - 1 := by
    have := (h.partners i).1 ▸ card_filter_le (univ.erase i) fun j : Fin p => Partners p b i j
    rwa [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
  have := (h i).2
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le le
  rw [e, stays, hx, Nat.add_sub_cancel_left]
  rw [hx] at this
  have : (b + x) * q = q * x + q * b := by ring
  have : (q + 1) * b = q * b + b := by ring
  omega

/-- `β b` and `β (b - 1)` for `β b = x β (b - 1) + y β (b - 2)`. -/
def decay (x y : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 1)
  | b + 1 => let d := decay x y b; (x * d.1 + y * d.2, d.1)

lemma decay_snd (x y : ℚ) (b : ℕ) : (decay x y b).2 = (decay x y (b - 1)).1 := by cases b <;> rfl

lemma decay_nonneg {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (b : ℕ) : 0 ≤ (decay x y b).1 ∧ 0 ≤ (decay x y b).2 := by
  induction b with
  | zero => simp [decay]
  | succ b ih => exact ⟨add_nonneg (mul_nonneg hx ih.1) (mul_nonneg hy ih.2), ih.1⟩

lemma decay_anti {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) : Antitone fun b => (decay x y b).1 := by
  have key : ∀ b, (decay x y b).1 ≤ (decay x y b).2 ∧ (decay x y (b + 1)).1 ≤ (decay x y b).1 := fun b => by
    induction b with
    | zero => simpa [decay] using h
    | succ b ih => exact ⟨ih.2, add_le_add (mul_le_mul_of_nonneg_left ih.2 hx) (mul_le_mul_of_nonneg_left ih.1 hy)⟩
  exact antitone_nat_of_succ_le fun b => (key b).2

/-- The square of what a statistic of `k` cards keeps, for piles of at least `m` cards and an error `g` of the table. -/
def leaves (m : ℕ) (g : ℚ) (k : ℕ) : ℚ := (decay (g / (m - (k - 1 : ℕ))) ((k - 1 : ℕ) / (m - (k - 1 : ℕ))) k).1 ^ 2

/-- The trace of all squares of eigenvalues. -/
def allTrace (N q b : ℕ) (n : Fin p → ℕ) : ℚ :=
  N.factorial * (∏ i, (q.factorial ^ (p - 1 - b) * (q + 1).factorial ^ b * (stays p q b (n i)).factorial) : ℕ) / (∏ i, (n i).factorial : ℕ) ^ 2

/-! ### Traces on some of the cards -/

/-- The product of the cells of a row of `s` cards, at `x`. -/
def rowCells (p q b s x : ℕ) : ℕ := cellVal q x ^ (p - 1 - b) * cellVal (q + 1) x ^ b * cellVal (stays p q b s) x

/-- The generating function of the traces, at `x`. -/
def tracesAt (q b : ℕ) (n : Fin p → ℕ) (x : ℕ) : ℕ :=
  ∏ i, rowVal (n i) (rowCells p q b (n i) 1 + 1) (rowCells p q b (n i) (rowCells p q b (n i) 1 + 1)) x

lemma tracesAt_eq {n : Fin p → ℕ} (h : Regular q b n) (x : ℕ) :
    (∏ i, rowPoly (n i) (∏ j, cell (mixTable q b n i j)).coeff).eval x = tracesAt q b n x := by
  have cells : ∀ i x, (∏ j, cell (mixTable q b n i j)).eval x = rowCells p q b (n i) x := fun i x => by
    rw [Polynomial.eval_prod, prod_congr rfl fun j _ => cell_eval _ _, h.prod_row i fun t => cellVal t x, rowCells]
  rw [Polynomial.eval_prod, tracesAt]
  refine prod_congr rfl fun i _ => ?_
  rw [row_eval (w := rowCells p q b (n i) 1 + 1) (by rw [cells]; exact Nat.lt_succ_self _), cells]

lemma coeff_le_eval (P : Polynomial ℕ) (J x : ℕ) : P.coeff J * x ^ J ≤ P.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  by_cases h : J ≤ P.natDegree
  · exact single_le_sum (f := fun i => P.coeff i * x ^ i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]; exact Nat.zero_le _

/-- The trace on `J` cards is at most `t`, by the generating function at `x`. -/
def PartTrace (q b : ℕ) (n : Fin p → ℕ) (J x : ℕ) (t : ℚ) : Prop :=
  0 < x ∧ (J.factorial * tracesAt q b n x : ℕ) ≤ t * (x ^ J * orders n : ℕ)

instance (n : Fin p → ℕ) (J x : ℕ) (t : ℚ) : Decidable (PartTrace q b n J x t) := inferInstanceAs (Decidable (_ ∧ _))

lemma PartTrace.le {n : Fin p → ℕ} {J x : ℕ} {t : ℚ} (h : PartTrace q b n J x t) (reg : Regular q b n) (p0 : 0 < p) (hκ : κ * κ = 1)
    (hroom : ∀ i, room u i = n i) (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = mixTable q b n i j)
    {S : Finset (Fin N)} (hS : #S = J) : TraceLe (round u κ) S (t : ℝ) := fun s => by
  refine (trace_table hκ (n := n) hroom hT (mixTable_symm n) ⟨0, p0⟩ S s).trans ?_
  obtain ⟨x0, h⟩ := h
  have o0 : 0 < orders n := prod_pos fun i _ => by positivity
  have gen := gen_weight (T := mixTable q b n) (n := n) reg.sum_row J
  have le := coeff_le_eval (∏ i, rowPoly (n i) (∏ j, cell (mixTable q b n i j)).coeff) J x
  rw [tracesAt_eq reg] at le
  have all : (total univ (weight n (mixTable q b n)) J * x ^ J : ℕ) ≤ J.factorial * tracesAt q b n x := by
    rw [gen, mul_assoc]; exact Nat.mul_le_mul_left _ le
  have all : ((total univ (weight n (mixTable q b n)) J : ℕ) : ℚ) * x ^ J ≤ t * (x ^ J * orders n : ℕ) :=
    (by exact_mod_cast all : ((total univ (weight n (mixTable q b n)) J : ℕ) : ℚ) * x ^ J ≤ _).trans h
  have xJ : (0 : ℚ) < x ^ J := by positivity
  have : ((total univ (weight n (mixTable q b n)) J : ℕ) : ℚ) ≤ t * orders n := by
    refine le_of_mul_le_mul_right (all.trans (le_of_eq ?_)) xJ
    push_cast; ring
  have : ((total univ (weight n (mixTable q b n)) J : ℕ) : ℝ) / orders n ≤ t := by
    rw [div_le_iff₀ (by exact_mod_cast o0)]; exact_mod_cast this
  rw [hS]; linarith

/-! ### A range of statistics by its ends -/

/-- `t` shared by the copies on `J` cards leaves at most `c` to a statistic of `k` cards. -/
def Shared (J : ℕ) (t c : ℚ) (k : ℕ) : Prop := t * (k.factorial * (J + 1 - k).factorial : ℕ) ≤ c * J.factorial

instance (J : ℕ) (t c : ℚ) (k : ℕ) : Decidable (Shared J t c k) := inferInstanceAs (Decidable (_ ≤ _))

lemma ends_le {J a b k : ℕ} (ak : a ≤ k) (kb : k ≤ b) (bJ : b ≤ J) :
    k.factorial * (J + 1 - k).factorial ≤ max (a.factorial * (J + 1 - a).factorial) (b.factorial * (J + 1 - b).factorial) := by
  have step : ∀ k < J, (k + 1).factorial * (J + 1 - (k + 1)).factorial * (J + 1 - k) = k.factorial * (J + 1 - k).factorial * (k + 1) := fun k hk => by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [show k + x + 1 + 1 - (k + 1) = x + 1 by omega, show k + x + 1 + 1 - k = x + 1 + 1 by omega, Nat.factorial_succ k, Nat.factorial_succ (x + 1)]
    ring
  rcases Nat.le_total (2 * k) (J + 1) with h | h
  · refine le_max_of_le_left ?_
    induction k, ak using Nat.le_induction with
    | base => exact le_rfl
    | succ k ak ih =>
      refine le_trans ?_ (ih (by omega) (by omega))
      refine Nat.le_of_mul_le_mul_right ((step k (by omega)).le.trans ?_) (show 0 < J + 1 - k by omega)
      exact Nat.mul_le_mul_left _ (by omega)
  · refine le_max_of_le_right ?_
    induction b, kb using Nat.le_induction with
    | base => exact le_rfl
    | succ b kb ih =>
      refine (ih (by omega)).trans ?_
      refine Nat.le_of_mul_le_mul_right (le_trans ?_ (step b (by omega)).ge) (show 0 < J + 1 - b by omega)
      exact Nat.mul_le_mul_left _ (by omega)

/-- Statistics of `a` cards and more, up to `e`, by ranges `(b, J, x, t)`: up to `b` cards by the trace `t` on `J` cards. -/
def Covered (N q b₀ : ℕ) (n : Fin p → ℕ) (c : ℚ) (e : ℕ) : List (ℕ × ℕ × ℕ × ℚ) → ℕ → Prop
  | [], a => e < a
  | (b, J, x, t) :: l, a => a ≤ b ∧ b ≤ J ∧ J ≤ N ∧ 4 * b ≤ 2 * N + J ∧ a * (J - a) ≤ (N - a) ^ 2 ∧ b * (J - b) ≤ (N - b) ^ 2 ∧ 0 ≤ t ∧
      (J = N ∧ allTrace N q b₀ n ≤ t ∨ PartTrace q b₀ n J x t) ∧ Shared J t c a ∧ Shared J t c b ∧ Covered N q b₀ n c e l (b + 1)

instance decidableCovered (N q b₀ : ℕ) (n : Fin p → ℕ) (c : ℚ) (e : ℕ) : ∀ l a, Decidable (Covered N q b₀ n c e l a)
  | [], _ => inferInstanceAs (Decidable (_ < _))
  | (_, _, _, _) :: l, _ => have := decidableCovered N q b₀ n c e l; inferInstanceAs (Decidable (_ ∧ _))

lemma side_le' {J b k : ℕ} (kb : k ≤ b) (bJ : b ≤ J) (JN : J ≤ N) (h4 : 4 * b ≤ 2 * N + J) (h : b * (J - b) ≤ (N - b) ^ 2) :
    k * (J - k) ≤ (N - k) ^ 2 := by
  zify [bJ, bJ.trans JN, kb.trans bJ, (kb.trans bJ).trans JN] at *
  nlinarith [mul_nonneg (sub_nonneg.mpr kb) (by linarith : (0 : ℤ) ≤ 2 * N + J - 2 * b - 2 * k)]

lemma Covered.eigen {b₀ : ℕ} {n : Fin p → ℕ} {c : ℚ} {e : ℕ} (reg : Regular q b₀ n) (p0 : 0 < p) (hκ : κ * κ = 1)
    (hroom : ∀ i, room u i = n i) (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = mixTable q b₀ n i j)
    (all : TraceLe (round u κ) univ (allTrace N q b₀ n : ℚ)) {a : ℝ} {S : Finset (Fin N)}
    (ne : Module.End.eigenspace (round u κ) a ⊓ cleans S ≠ ⊥) (hS : #S ≤ e) :
    ∀ (l : List (ℕ × ℕ × ℕ × ℚ)) (b : ℕ), Covered N q b₀ n c e l b → b ≤ #S → a ^ 2 ≤ (c : ℝ)
  | [], b, h, hb => absurd h (by unfold Covered; omega)
  | (b', J, x, t) :: l, b, ⟨h1, h2, h3, h4, _, h6, t0, tr, s1, s2, more⟩, hb => by
    rcases Nat.lt_or_ge b' #S with lt | ge
    · exact Covered.eigen reg p0 hκ hroom hT all ne hS l _ more lt
    obtain ⟨Q, -, hQ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := J) (by simpa using h3)
    have trace : TraceLe (round u κ) Q (t : ℝ) := by
      rcases tr with ⟨-, le⟩ | part
      · exact fun s => ((all.mono Q) s).trans (Rat.cast_le.mpr le)
      · exact part.le reg p0 hκ hroom hT hQ
    have kJ := ge.trans h2
    have b := (round_fair (u := u) hκ).eigen_low (J := Q) (by omega) trace ne
    rw [hQ] at b
    have b := b.trans (mul_le_mul_of_nonneg_left (overlap_le' kJ h3 (side_le' ge h2 h3 h4 h6)) (by exact_mod_cast t0))
    have num : Shared J t c #S := by
      have m := ends_le hb ge h2
      rcases le_max_iff.mp m with m | m
      · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast m) t0).trans s1
      · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast m) t0).trans s2
    have num := (Rat.cast_le (K := ℝ)).mpr num
    have f1 : (J.choose #S * (#S).factorial * (J - #S).factorial : ℝ) = J.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial kJ
    have f2 : ((J + 1 - #S).factorial : ℝ) = ((J - #S : ℕ) + 1) * (J - #S).factorial := by
      rw [Nat.succ_sub kJ, Nat.factorial_succ]; push_cast; ring
    push_cast at num
    rw [f2, ← f1] at num
    have pos : (0 : ℝ) < (#S).factorial * (J - #S).factorial := by positivity
    have c0 : (0 : ℝ) < J.choose #S := by exact_mod_cast Nat.choose_pos kJ
    refine le_of_mul_le_mul_right (b.trans ?_) c0
    refine le_of_mul_le_mul_right ?_ pos
    push_cast [Nat.cast_sub kJ] at num ⊢
    linarith

/-- Statistics of `a` cards and more, up to all, by ranges `(J, x, t)`: up to `J` cards by the trace `t` on `J` cards and the
dimensions they need there if at most `N - a` cards are free, `w` quarter bits. -/
def Topped (N q b₀ : ℕ) (n : Fin p → ℕ) (c : ℚ) (w : ℕ → ℕ → ℕ) : List (ℕ × ℕ × ℚ) → ℕ → Prop
  | [], a => N < a
  | (J, x, t) :: l, a => a ≤ J ∧ J ≤ N ∧ (J = N ∧ allTrace N q b₀ n ≤ t ∨ PartTrace q b₀ n J x t) ∧ t ^ 4 ≤ c ^ 4 * 2 ^ w (N - a) J ∧
      Topped N q b₀ n c w l (J + 1)

instance decidableTopped (N q b₀ : ℕ) (n : Fin p → ℕ) (c : ℚ) (w : ℕ → ℕ → ℕ) : ∀ l a, Decidable (Topped N q b₀ n c w l a)
  | [], _ => inferInstanceAs (Decidable (_ < _))
  | (_, _, _) :: l, _ => have := decidableTopped N q b₀ n c w l; inferInstanceAs (Decidable (_ ∧ _))

/-- The table `D` gives at least `w` quarter bits. -/
def Needs (N cap : ℕ) (w : ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℝ) : Prop := ∀ c ≤ cap, ∀ J ≤ N, 0 ≤ D J c ∧ (2 : ℝ) ^ w c J ≤ D J c ^ 4

lemma Topped.eigen {b₀ cap : ℕ} {n : Fin p → ℕ} {c : ℚ} {w : ℕ → ℕ → ℕ} {D : ℕ → ℕ → ℝ} (grow : Grows N p cap D) (need : Needs N cap w D)
    (c0 : 0 ≤ c) (reg : Regular q b₀ n) (p0 : 0 < p) (hκ : κ * κ = 1)
    (hroom : ∀ i, room u i = n i) (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = mixTable q b₀ n i j)
    (all : TraceLe (round u κ) univ (allTrace N q b₀ n : ℚ)) {a : ℝ} (a0 : a ≠ 0) {S : Finset (Fin N)}
    (ne : Module.End.eigenspace (round u κ) a ⊓ cleans S ≠ ⊥) :
    ∀ (l : List (ℕ × ℕ × ℚ)) (b : ℕ), Topped N q b₀ n c w l b → N ≤ b + cap → b ≤ #S → a ^ 2 ≤ (c : ℝ)
  | [], b, h, _, hb => absurd (card_le_univ S) (by unfold Topped at h; rw [Fintype.card_fin]; omega)
  | (J, x, t) :: l, b, ⟨h1, h2, tr, num, more⟩, hc, hb => by
    rcases Nat.lt_or_ge J #S with lt | ge
    · exact Topped.eigen grow need c0 reg p0 hκ hroom hT all a0 ne l _ more (by omega) lt
    obtain ⟨Q, -, hQ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := J) (by simpa using h2)
    have trace : TraceLe (round u κ) Q (t : ℝ) := by
      rcases tr with ⟨-, le⟩ | part
      · exact fun s => ((all.mono Q) s).trans (Rat.cast_le.mpr le)
      · exact part.le reg p0 hκ hroom hT hQ
    have col : ∀ f ∈ Module.End.eigenspace (round u κ) a, Coloured u f := fun f hf π hπ σ => by
      have ev := Module.End.mem_eigenspace_iff.mp hf
      have : f = a⁻¹ • round u κ f := by rw [ev, smul_smul, inv_mul_cancel₀ a0, one_smul]
      rw [this, Pi.smul_apply, Pi.smul_apply, round_coloured κ f π hπ]
    have b' := (round_fair (u := u) hκ).eigen_top grow (c := N - b) (by omega) col (J := Q) (by omega) (by omega) trace ne
    rw [hQ] at b'
    obtain ⟨D0, hD⟩ := need (N - b) (by omega) J h2
    have num := (Rat.cast_le (K := ℝ)).mpr num
    push_cast at num
    have c0 : (0 : ℝ) ≤ c := by exact_mod_cast c0
    have le : (t : ℝ) ≤ c * D J (N - b) := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (mul_nonneg c0 D0) (num.trans ?_)
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hD (by positivity)
    have pos : 0 < D J (N - b) := D0.lt_of_ne fun z => by
      rw [← z] at hD; norm_num at hD; linarith [pow_pos (two_pos (α := ℝ)) (w (N - b) J)]
    exact le_of_mul_le_mul_right (b'.trans le) pos

/-- `R` routes leave a distance `d`: few cards up to `K` of them, more cards by the bound `c`, up to `cap` cards less than all by the ranges
`l` and the rest by the ranges `l'`; `T` bounds the trace of all squares. -/
structure Rated (N p q b₀ : ℕ) (n : Fin p → ℕ) (m K R : ℕ) (α g c d T : ℚ) (l : List (ℕ × ℕ × ℕ × ℚ)) (l' : List (ℕ × ℕ × ℚ)) (cap : ℕ)
    (w : ℕ → ℕ → ℕ) : Prop where
  size : ∀ i, m ≤ n i
  reg : Regular q b₀ n
  share0 : 0 ≤ α
  share1 : α ≤ 1
  few : K < m
  least : 0 < K
  dev : ∀ j, ∑ i, |(mixTable q b₀ n i j : ℚ) - α * n i| ≤ g
  low : g + (K - 1 : ℕ) ≤ m - (K - 1 : ℕ)
  trace : allTrace N q b₀ n ≤ T
  mid : Covered N q b₀ n c (N - cap - 1) l (K + 1)
  top : Topped N q b₀ n c w l' (N - cap)
  high0 : 0 ≤ c
  sum : ∑ k ∈ Icc 1 K, (N.descFactorial k / k.factorial * p ^ k : ℚ) * leaves m g k ^ (R + 1) + c ^ R * T ≤ (2 * d) ^ 2

instance {n : Fin p → ℕ} {b₀ m K R : ℕ} {α g c d T : ℚ} {l : List (ℕ × ℕ × ℕ × ℚ)} {l' : List (ℕ × ℕ × ℚ)} {cap : ℕ}
    {w : ℕ → ℕ → ℕ} : Decidable (Rated N p q b₀ n m K R α g c d T l l' cap w) :=
  decidable_of_iff ((∀ i, m ≤ n i) ∧ Regular q b₀ n ∧ 0 ≤ α ∧ α ≤ 1 ∧ K < m ∧ 0 < K ∧
    (∀ j, ∑ i, |(mixTable q b₀ n i j : ℚ) - α * n i| ≤ g) ∧ g + (K - 1 : ℕ) ≤ m - (K - 1 : ℕ) ∧
    allTrace N q b₀ n ≤ T ∧ Covered N q b₀ n c (N - cap - 1) l (K + 1) ∧ Topped N q b₀ n c w l' (N - cap) ∧ 0 ≤ c ∧
    ∑ k ∈ Icc 1 K, (N.descFactorial k / k.factorial * p ^ k : ℚ) * leaves m g k ^ (R + 1) + c ^ R * T ≤ (2 * d) ^ 2)
    ⟨fun ⟨a, b, a0, a1, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, a0, a1, c, d, e, f, g, h, i, j, k⟩,
      fun ⟨a, b, a0, a1, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, a0, a1, c, d, e, f, g, h, i, j, k⟩⟩

/-- **The rate of the table**, all constants stays. -/
theorem Rated.powers_le {n : Fin p → ℕ} {b₀ m K R : ℕ} {α g c d T : ℚ} {l : List (ℕ × ℕ × ℕ × ℚ)} {l' : List (ℕ × ℕ × ℚ)} {cap : ℕ}
    {w : ℕ → ℕ → ℕ}
    (h : Rated N p q b₀ n m K R α g c d T l l' cap w) {D : ℕ → ℕ → ℝ} (grow : Grows N p cap D) (need : Needs N cap w D)
    (p0 : 0 < p) (hκ : κ * κ = 1) (hroom : ∀ i, room u i = n i)
    (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = mixTable q b₀ n i j) :
    powers (round_fair (u := u) hκ).symmetric (2 * (R + 1)) ≤ ((2 * d) ^ 2 : ℚ) := by
  have fair := round_fair (u := u) hκ
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => Rat.cast_le.mpr h
  have g0 : 0 ≤ g := (sum_nonneg fun _ _ => abs_nonneg _).trans (h.dev ⟨0, p0⟩)
  have T0 : 0 ≤ T := le_trans (by unfold allTrace; positivity) h.trace
  have keep0 : ∀ k, 0 ≤ leaves m g k := fun k => sq_nonneg _
  have all : TraceLe (round u κ) univ (allTrace N q b₀ n : ℚ) := fun s => by
    refine (full_trace hκ ⟨0, p0⟩ hroom hT s).trans ?_
    unfold allTrace
    simp only [h.reg.prod_row _ Nat.factorial]
    push_cast
    rw [mul_div_assoc]; linarith
  have low : ∀ a ≠ 0, ∀ S : Finset (Fin N), #S ∈ Icc 1 K → Module.End.eigenspace (round u κ) a ⊓ cleans S ≠ ⊥ →
      a ^ 2 ≤ (leaves m g #S : ℚ) := by
    intro a a0 S hS ne
    obtain ⟨S0, SK⟩ := mem_Icc.mp hS
    have mk : ((#S - 1 : ℕ) : ℚ) ≤ (K - 1 : ℕ) := by exact_mod_cast Nat.sub_le_sub_right SK 1
    have hS' : g + (#S - 1 : ℕ) ≤ m - (#S - 1 : ℕ) := by linarith [h.low]
    have lt : #S - 1 < m := by have := h.few; omega
    have den : (0 : ℚ) < m - (#S - 1 : ℕ) := sub_pos.mpr (by exact_mod_cast lt)
    set x : ℚ := g / (m - (#S - 1 : ℕ)) with hx
    set y : ℚ := (#S - 1 : ℕ) / (m - (#S - 1 : ℕ)) with hy
    have x0 : 0 ≤ x := by positivity
    have y0 : 0 ≤ y := by positivity
    have xy : x + y ≤ 1 := by rw [hx, hy, ← add_div]; exact (div_le_one den).mpr hS'
    have mx : (m - (#S - 1 : ℕ) : ℚ) * x = g := mul_div_cancel₀ _ den.ne'
    have my : (m - (#S - 1 : ℕ) : ℚ) * y = (#S - 1 : ℕ) := mul_div_cancel₀ _ den.ne'
    have key := clean_shrinks (u := u) (κ := κ) (S := S) (K := #S - 1) (α := fun _ => ((α : ℚ) : ℝ)) (g := g)
      (m := ((m - (#S - 1 : ℕ) : ℚ) : ℝ)) (β := fun b => (((decay x y b).1 : ℚ) : ℝ)) (by omega) S0
      (fun _ => by exact_mod_cast h.share0)
      (fun _ => by exact_mod_cast h.share1)
      (by exact_mod_cast den) (fun j => ?_) (fun j => ?_) (by simp [decay]) (fun b => by exact_mod_cast (decay_nonneg x0 y0 b).1)
      (fun b b' hb => cast (decay_anti x0 y0 xy hb)) (fun b b0 _ => ?_) a0 ne
    · have := pow_le_pow_left₀ (abs_nonneg a) key 2
      rw [sq_abs] at this
      refine this.trans (le_of_eq ?_)
      rw [leaves]; push_cast; rfl
    · simp only [hT, hroom]; exact_mod_cast cast (h.dev j)
    · rw [hroom]; push_cast
      have : (m : ℝ) ≤ n j := by exact_mod_cast h.size j
      linarith
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero b0.ne'
      have e : (decay x y (b + 1)).1 = x * (decay x y b).1 + y * (decay x y (b - 1)).1 := by rw [← decay_snd]; rfl
      have : g * (decay x y b).1 + (#S - 1 : ℕ) * (decay x y (b - 1)).1 = (m - (#S - 1 : ℕ) : ℚ) * (decay x y (b + 1)).1 := by
        rw [e, mul_add, ← mul_assoc, ← mul_assoc, mx, my]
      rw [Nat.add_sub_cancel, show b + 1 - 2 = b - 1 by omega]
      exact_mod_cast cast this.le
  have low' : ∀ a, ∀ S : Finset (Fin N), #S ∈ Icc 1 K → Module.End.eigenspace (round u κ) a ⊓ cleans S ≠ ⊥ →
      a ^ 2 ≤ (leaves m g #S : ℚ) := by
    intro a S hS ne
    by_cases a0 : a = 0
    · rw [a0]; simpa using (by exact_mod_cast keep0 _ : (0 : ℝ) ≤ (leaves m g #S : ℚ))
    · exact low a a0 S hS ne
  have few : ∀ S : Finset (Fin N), #S ∈ Icc 1 K → CleanTraceLe (round u κ) S ((p ^ #S * leaves m g #S : ℚ) : ℝ) := by
    intro S hS s
    have k0 : (0 : ℝ) ≤ (leaves m g #S : ℚ) := by exact_mod_cast keep0 _
    rw [← sum_filter_add_sum_filter_not s fun a => a ≠ 0]
    have zero : ∑ a ∈ s with ¬a ≠ 0, a ^ 2 * (Module.finrank ℝ (Module.End.eigenspace (round u κ) a ⊓ cleans S : Submodule ℝ _) : ℝ) = 0 :=
      sum_eq_zero fun a ha => by rw [not_not.mp (mem_filter.mp ha).2]; simp
    rw [zero, add_zero]
    have rank := few_rank (u := u) (κ := κ) S (s := s.filter fun a => a ≠ 0) fun a ha => (mem_filter.mp ha).2
    rw [Fintype.card_fin] at rank
    calc _ ≤ ∑ a ∈ s with a ≠ 0, ((leaves m g #S : ℚ) : ℝ) *
          (Module.finrank ℝ (Module.End.eigenspace (round u κ) a ⊓ cleans S : Submodule ℝ _) : ℝ) := sum_le_sum fun a ha => by
            by_cases z : Module.End.eigenspace (round u κ) a ⊓ cleans S = ⊥
            · rw [dim_bot z]; simp
            · exact mul_le_mul_of_nonneg_right (low' a S hS z) (Nat.cast_nonneg _)
      _ ≤ ((leaves m g #S : ℚ) : ℝ) * (p ^ #S : ℕ) := by
            rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast rank) k0
      _ = _ := by push_cast; ring
  have high : ∀ a, ∀ S : Finset (Fin N), K < #S → Module.End.eigenspace (round u κ) a ⊓ cleans S ≠ ⊥ → a ^ 2 ≤ (c : ℝ) := by
    intro a S hS ne
    have c0 : (0 : ℝ) ≤ c := by exact_mod_cast h.high0
    by_cases a0 : a = 0
    · rw [a0]; simpa using c0
    rcases Nat.lt_or_ge (N - cap - 1) #S with big | small
    · exact Topped.eigen grow need h.high0 h.reg p0 hκ hroom hT all a0 ne _ _ h.top (by omega) (by omega)
    · exact Covered.eigen h.reg p0 hκ hroom hT all ne small _ _ h.mid hS
  have all' : TraceLe (round u κ) univ (T : ℝ) := fun s => (all s).trans (cast h.trace)
  have b := fair.modes_le (t := fun k => ((p ^ k * leaves m g k : ℚ) : ℝ)) (c := fun k => ((leaves m g k : ℚ) : ℝ)) K R
    (fun k => by exact_mod_cast keep0 k) (by exact_mod_cast h.high0) few all' low' high
  refine b.trans ((le_of_eq ?_).trans (cast h.sum))
  push_cast
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have ch : (N.choose k : ℝ) = N.descFactorial k / k.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast
    rw [mul_div_cancel_left₀ _ (by positivity)]
  rw [ch]; ring

end Shufflemath.HumanTime
