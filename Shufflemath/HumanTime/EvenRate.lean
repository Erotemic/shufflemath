module

public import Shufflemath.HumanTime.FewCards
public import Shufflemath.HumanTime.Blocks

@[expose] public section

/-!
# Any number of piles at real sizes: an explicit rate for an even table

`even_fourth` needs decks that are astronomically large for the number of piles.  Here all constants are kept, so the rate is a
check on a few numbers (`Rated`), which holds once a pile has about `p ^ 2` cards for `p` piles:

* statistics of `k ≤ K` cards keep at most `((g + k - 1) / (m - k + 1)) ^ ⌈k / 2⌉` of themselves (`clean_eigen`), and there are at
  most `p ^ k` of them for one set of cards (`few_rank`);
* for more cards the trace of all eigenvalues is shared by many copies (`Fair.eigen_low`).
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

variable {p q : ℕ} {u : Fin N → Fin p} {κ : Perm (Fin N)}

/-- The square of what a statistic of `k` cards keeps, for piles of at least `m` cards and an error `g` of the table. -/
def leaves (m : ℕ) (g : ℚ) (k : ℕ) : ℚ := ((g + (k - 1 : ℕ)) / (m - (k - 1 : ℕ))) ^ (2 * ((k + 1) / 2))

/-- The trace of all squares of eigenvalues. -/
def allTrace (N q : ℕ) (r : Fin p → ℕ) : ℚ :=
  N.factorial * (∏ i, ∏ j, (evenTable q r i j).factorial : ℕ) / (∏ i, (p * q + r i).factorial : ℕ) ^ 2

/-- So many more cards may be added to `k` cards and the copies stay nearly orthogonal. -/
def spare (N k : ℕ) : ℕ := min (N - k) ((N - k) ^ 2 / k)

/-- `overlap N (k + x) k`, for the kernel. -/
def copies (N k x : ℕ) : ℚ :=
  ∑ j ∈ range (min k x + 1), (k.descFactorial j * x.descFactorial j : ℚ) / (N - k).descFactorial j ^ 2

lemma overlap_copies {k x : ℕ} : overlap N (k + x) k = copies N k x := by
  unfold overlap copies
  rw [Nat.add_sub_cancel_left]; push_cast
  refine sum_congr rfl fun j _ => ?_
  have f0 : (j.factorial : ℝ) ≠ 0 := by positivity
  simp only [Nat.descFactorial_eq_factorial_mul_choose]; push_cast
  rw [show (j.factorial * k.choose j * (j.factorial * x.choose j) : ℝ) = j.factorial ^ 2 * (k.choose j * x.choose j) by ring,
    mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 f0)]

/-- A trace `T` shared by the copies on `k + x` cards, with overlap `o`, leaves at most `c`. -/
def Shared (T c : ℚ) (k x : ℕ) (o : ℚ) : Prop := T * o * k.factorial * x.factorial ≤ c * (k + x).factorial

instance (T c : ℚ) (k x : ℕ) (o : ℚ) : Decidable (Shared T c k x o) := inferInstanceAs (Decidable (_ ≤ _))

/-- `R` routes leave a distance `d`: few cards up to `K` of them, more cards by the bound `c`. -/
structure Rated (N p q : ℕ) (r : Fin p → ℕ) (m K R : ℕ) (g c d : ℚ) : Prop where
  size : ∀ i, m ≤ p * q + r i
  block : q ≤ m
  few : K < m
  least : 0 < K
  dev : ∀ j, ∑ i, |(evenTable q r i j : ℚ) - q / m * (p * q + r i : ℕ)| ≤ g
  low : ∀ k ∈ Icc 1 K, g + (k - 1 : ℕ) ≤ m - (k - 1 : ℕ)
  high : ∀ k ∈ Icc (K + 1) (N - m), Shared (allTrace N q r) c k (spare N k) (spare N k + 1) ∨
    Shared (allTrace N q r) c k ((N - k) * 3 / 5) (copies N k ((N - k) * 3 / 5))
  high0 : 0 ≤ c
  sum : ∑ k ∈ Icc 1 K, (N.descFactorial k / k.factorial * p ^ k : ℚ) * leaves m g k ^ (R + 1) + c ^ R * allTrace N q r ≤ (2 * d) ^ 2

instance {r : Fin p → ℕ} {m K R : ℕ} {g c d : ℚ} : Decidable (Rated N p q r m K R g c d) :=
  decidable_of_iff ((∀ i, m ≤ p * q + r i) ∧ q ≤ m ∧ K < m ∧ 0 < K ∧
    (∀ j, ∑ i, |(evenTable q r i j : ℚ) - q / m * (p * q + r i : ℕ)| ≤ g) ∧
    (∀ k ∈ Icc 1 K, g + (k - 1 : ℕ) ≤ m - (k - 1 : ℕ)) ∧
    (∀ k ∈ Icc (K + 1) (N - m), Shared (allTrace N q r) c k (spare N k) (spare N k + 1) ∨
      Shared (allTrace N q r) c k ((N - k) * 3 / 5) (copies N k ((N - k) * 3 / 5))) ∧ 0 ≤ c ∧
    ∑ k ∈ Icc 1 K, (N.descFactorial k / k.factorial * p ^ k : ℚ) * leaves m g k ^ (R + 1) + c ^ R * allTrace N q r ≤ (2 * d) ^ 2)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩, fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

/-- **The rate of an even table**, all constants kept. -/
theorem Rated.powers_le {r : Fin p → ℕ} {m K R : ℕ} {g c d : ℚ} (h : Rated N p q r m K R g c d) (p0 : 0 < p) (hκ : κ * κ = 1)
    (hroom : ∀ i, room u i = p * q + r i)
    (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = evenTable q r i j) :
    powers (round_fair (u := u) hκ).symmetric (2 * (R + 1)) ≤ ((2 * d) ^ 2 : ℚ) := by
  have fair := round_fair (u := u) hκ
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => Rat.cast_le.mpr h
  have m0 : 0 < m := (Nat.zero_le K).trans_lt h.few
  have g0 : 0 ≤ g := (sum_nonneg fun _ _ => abs_nonneg _).trans (h.dev ⟨0, p0⟩)
  have T0 : 0 ≤ allTrace N q r := by unfold allTrace; positivity
  have keep0 : ∀ k, 0 ≤ leaves m g k := fun k => by unfold leaves; exact (even_two_mul _).pow_nonneg _
  have all : TraceLe (round u κ) univ (allTrace N q r : ℚ) := fun s => by
    refine (full_trace hκ ⟨0, p0⟩ hroom hT s).trans ?_
    unfold allTrace; push_cast
    rw [mul_div_assoc]; linarith
  have low : ∀ a ≠ 0, ∀ S : Finset (Fin N), #S ∈ Icc 1 K → Module.End.eigenspace (round u κ) a ⊓ cleans S ≠ ⊥ →
      a ^ 2 ≤ (leaves m g #S : ℚ) := by
    intro a a0 S hS ne
    obtain ⟨S0, SK⟩ := mem_Icc.mp hS
    have hS' := h.low _ hS
    have lt : #S - 1 < m := by have := h.few; omega
    have den : (0 : ℚ) < m - (#S - 1 : ℕ) := sub_pos.mpr (by exact_mod_cast lt)
    set ρ : ℚ := (g + (#S - 1 : ℕ)) / (m - (#S - 1 : ℕ)) with hρ
    have ρ0 : 0 ≤ ρ := by positivity
    have ρ1 : ρ ≤ 1 := (div_le_one den).mpr hS'
    have ρm : (m - (#S - 1 : ℕ) : ℚ) * ρ = g + (#S - 1 : ℕ) := mul_div_cancel₀ _ den.ne'
    have key := clean_shrinks (u := u) (κ := κ) (S := S) (K := #S - 1) (α := fun _ => ((q / m : ℚ) : ℝ)) (g := g)
      (m := ((m - (#S - 1 : ℕ) : ℚ) : ℝ)) (β := fun b => ((ρ ^ ((b + 1) / 2) : ℚ) : ℝ)) (by omega) S0
      (fun _ => by exact_mod_cast (by positivity : (0 : ℚ) ≤ q / m))
      (fun _ => by exact_mod_cast (div_le_one (by exact_mod_cast m0 : (0 : ℚ) < m)).mpr (by exact_mod_cast h.block))
      (by exact_mod_cast den) (fun j => ?_) (fun j => ?_) (by simp) (fun b => by exact_mod_cast pow_nonneg ρ0 _)
      (fun b b' hb => cast (pow_le_pow_of_le_one ρ0 ρ1 (by omega))) (fun b b0 _ => ?_) a0 ne
    · have := pow_le_pow_left₀ (abs_nonneg a) key 2
      rw [sq_abs] at this
      refine this.trans (le_of_eq ?_)
      rw [leaves, ← hρ, mul_comm 2, pow_mul]; push_cast; rfl
    · simp only [hT, hroom]; exact_mod_cast cast (h.dev j)
    · rw [hroom]; push_cast
      have : (m : ℝ) ≤ ((p * q + r j : ℕ) : ℝ) := by exact_mod_cast h.size j
      push_cast at this; linarith
    · have e : (b + 1) / 2 = (b - 1) / 2 + 1 := by omega
      have : g * ρ ^ ((b - 1 + 1) / 2) + (#S - 1 : ℕ) * ρ ^ ((b - 2 + 1) / 2) ≤ (m - (#S - 1 : ℕ) : ℚ) * ρ ^ ((b + 1) / 2) := by
        rw [e, pow_succ', ← mul_assoc, ρm, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ρ0 ρ1 (by omega)) g0)
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ρ0 ρ1 (by omega)) (Nat.cast_nonneg _))
      exact_mod_cast cast this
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
    by_cases a0 : a = 0
    · rw [a0]; simpa using (by exact_mod_cast h.high0 : (0 : ℝ) ≤ c)
    have SN : #S ≤ N := (card_le_univ S).trans (by simp)
    rcases Nat.lt_or_ge (N - m) #S with big | small
    · obtain ⟨f, ⟨hf, cl⟩, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
      refine absurd (many_cards (u := u) ⟨0, p0⟩ (fun π hπ σ => ?_) cl (by rw [hroom]; have := h.size ⟨0, p0⟩; omega)) f0
      have ev := Module.End.mem_eigenspace_iff.mp hf
      have : f = a⁻¹ • round u κ f := by rw [ev, smul_smul, inv_mul_cancel₀ a0, one_smul]
      rw [this, Pi.smul_apply, Pi.smul_apply, round_coloured κ f π hπ]
    set k := #S
    have share : ∀ (x : ℕ) (o : ℚ), x ≤ N - k → overlap N (k + x) k ≤ o → Shared (allTrace N q r) c k x o → a ^ 2 ≤ (c : ℝ) := by
      intro x o xN o' num
      obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := k + x) (by simp; omega)
      have e := fair.eigen_low (J := J) (by omega) (all.mono J) ne
      rw [hJ] at e
      have e := e.trans (mul_le_mul_of_nonneg_left o' (by exact_mod_cast T0))
      have num := cast num
      push_cast at num
      have fac : (((k + x).choose k : ℕ) : ℝ) * k.factorial * x.factorial = (k + x).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k x)
        rw [Nat.add_sub_cancel_left] at this; exact_mod_cast this
      have f0 : (0 : ℝ) < (k + x).factorial := by positivity
      refine le_of_mul_le_mul_right ?_ f0
      calc _ = a ^ 2 * (k + x).choose k * (k.factorial * x.factorial) := by rw [← fac]; ring
        _ ≤ (allTrace N q r : ℚ) * o * (k.factorial * x.factorial) := mul_le_mul_of_nonneg_right e (by positivity)
        _ = (allTrace N q r : ℚ) * o * k.factorial * x.factorial := by ring
        _ ≤ _ := num
    rcases h.high k (mem_Icc.mpr ⟨hS, small⟩) with num | num
    · have xN : spare N k ≤ N - k := min_le_left _ _
      have xk : k * spare N k ≤ (N - k) ^ 2 := (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
      refine share _ _ xN ?_ num
      have o := overlap_le' (N := N) (J := k + spare N k) (k := k) (by omega) (by omega) (by rwa [Nat.add_sub_cancel_left])
      push_cast at o ⊢; linarith
    · exact share _ _ (by omega) overlap_copies.le num
  have b := fair.modes_le (t := fun k => ((p ^ k * leaves m g k : ℚ) : ℝ)) (c := fun k => ((leaves m g k : ℚ) : ℝ)) K R
    (fun k => by exact_mod_cast keep0 k) (by exact_mod_cast h.high0) few all low' high
  refine b.trans ((le_of_eq ?_).trans (cast h.sum))
  push_cast
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have ch : (N.choose k : ℝ) = N.descFactorial k / k.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast
    rw [mul_div_cancel_left₀ _ (by positivity)]
  rw [ch]; ring

end Shufflemath.HumanTime
