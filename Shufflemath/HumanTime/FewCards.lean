module

public import Shufflemath.HumanTime.AnyHands

@[expose] public section

/-!
# A round shrinks statistics of `k` cards by the power `⌈k / 2⌉`

If every pile sends each pile nearly the share it holds of the deck, a clean statistic of `k` cards keeps at most
`ρ ^ ⌈k / 2⌉` of itself in a round (`clean_eigen`), with `ρ` about one over the size of a pile.  Proof: take out one card.
Its share of the places is even but for a fixed error and for the places the other cards hold.  Being clean cancels the even
part, so each step gains a factor `ρ`, and uses up at most two cards: the one taken out, and the one that held a place
(`draw_le`).
-/

namespace Shufflemath.HumanTime

open Finset Equiv Function

variable {N : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
/-- Draw one entry again. -/
lemma sum_redraw {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) (F : (ι → C) → ℝ) :
    ∑ y, ∑ i, F (update y c i) = Fintype.card C * ∑ y, F y := by
  let e : (ι → C) × C ≃ (ι → C) × C := Function.Involutive.toPerm (fun z => (update z.1 c z.2, z.1 c)) fun z => by simp
  rw [← Fintype.sum_prod_type' (f := fun y i => F (update y c i))]
  refine (Equiv.sum_comp e fun z : (ι → C) × C => F z.1).trans ?_
  rw [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun y _ => by simp

omit [Fintype C] in
lemma want_update {S : Finset (Fin N)} {c : Fin N} (hc : c ∉ S) (y : Fin N → C) (i a : C) :
    want S (update y c i) a = want S y a := by
  unfold want; congr 1
  exact filter_congr fun d hd => by rw [update_of_ne (ne_of_mem_of_not_mem hd hc)]

section Draw

variable {v : Fin N → C × C} {x : Fin N → C} {n : C → ℕ} {α : C → ℝ} {S : Finset (Fin N)} {g m M : ℝ} {K : ℕ}

/-- Decks that send the cards `A` from the piles `x` to the piles `y`. -/
def sends (v : Fin N → C × C) (x : Fin N → C) (A : Finset (Fin N)) (y : Fin N → C) : ℝ := wears v A fun c => (y c, x c)

omit [Fintype C] in
lemma sends_update {A : Finset (Fin N)} {c : Fin N} (hc : c ∉ A) (y : Fin N → C) (i : C) :
    sends v x A (update y c i) = sends v x A y := by
  unfold sends wears
  congr 2
  refine filter_congr fun σ _ => ?_
  unfold Wears
  exact forall₂_congr fun d hd => by beta_reduce; rw [update_of_ne (ne_of_mem_of_not_mem hd hc)]

/-- One more card. -/
lemma sends_insert {A : Finset (Fin N)} {c : Fin N} (hc : c ∈ A) (y : Fin N → C) :
    sends v x A y * (N - #(A.erase c) : ℕ) = sends v x (A.erase c) y *
      (room v (y c, x c) - want (A.erase c) (fun d => (y d, x d)) (y c, x c)) := by
  have h := wears_insert v (fun d => (y d, x d)) (notMem_erase c A)
  rw [insert_erase hc] at h
  unfold sends
  rcases le_or_gt (want (A.erase c) (fun d => (y d, x d)) (y c, x c)) (room v (y c, x c)) with le | lt
  · rw [← Nat.cast_sub le]; exact_mod_cast h
  · have z : wears v (A.erase c) (fun d => (y d, x d)) = 0 := by
      rw [count_colours, prod_eq_zero (mem_univ (y c, x c)) (Nat.descFactorial_of_lt lt), mul_zero]
    rw [z, zero_mul] at h
    rw [z, Nat.cast_zero, zero_mul]; exact_mod_cast h

/-- What is left of a statistic that is clean for the cards `B`. -/
theorem draw_le (hS : #S ≤ K) (α0 : ∀ j, 0 ≤ α j) (α1 : ∀ j, α j ≤ 1) (g0 : 0 ≤ g) (m0 : 0 < m)
    (table : ∀ i j, |(room v (i, j) : ℝ) - α j * n i| ≤ g) (cols : ∀ j, ∑ i, room v (i, j) = n j) (big : ∀ j, m + K ≤ n j)
    (ρ1 : Fintype.card C * (g + K) / m ≤ 1) :
    ∀ (b : ℕ) (A B : Finset (Fin N)), #B = b → B ⊆ A → A ⊆ S → ∀ (M : ℝ) (φ : (Fin N → C) → ℝ), (∀ y, |φ y| ≤ M) →
      (∀ c ∈ B, ∀ y, ∑ i, (n i - want (S.erase c) y i : ℝ) * φ (update y c i) = 0) →
      |∑ y, sends v x A y * φ y| ≤ M * (Fintype.card C * (g + K) / m) ^ ((b + 1) / 2) * ∑ y, sends v x A y := by
  set ρ := Fintype.card C * (g + K) / m with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  have w0 : ∀ A y, 0 ≤ sends v x A y := fun _ _ => Nat.cast_nonneg _
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro A B hB BA AS M φ hφ rel
  have M0 : ∀ {M : ℝ} {φ : (Fin N → C) → ℝ}, (∀ y, |φ y| ≤ M) → ∑ y, |sends v x A y * φ y| ≤ M * ∑ y, sends v x A y := fun h => by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [abs_mul, abs_of_nonneg (w0 A y), mul_comm]
    exact mul_le_mul_of_nonneg_right (h y) (w0 A y)
  rcases b.eq_zero_or_pos with rfl | b0
  · simpa using (abs_sum_le_sum_abs _ _).trans (M0 hφ)
  obtain ⟨c, hc⟩ : B.Nonempty := card_pos.mp (by omega)
  have cA := BA hc
  set A' := A.erase c with hA'
  have cA' : c ∉ A' := notMem_erase c A
  have A'S : A' ⊆ S.erase c := erase_subset_erase c AS
  have left : 0 < N - #A' := by
    have a : #A' < #A := card_lt_card (erase_ssubset cA)
    have := card_le_univ A
    rw [Fintype.card_fin] at this; omega
  have left : (0 : ℝ) < (N - #A' : ℕ) := by exact_mod_cast left
  have C0 : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x c⟩
  have My : 0 ≤ M := (abs_nonneg _).trans (hφ x)
  -- the total
  have total : m * ∑ y, sends v x A' y ≤ Fintype.card C * ((∑ y, sends v x A y) * (N - #A' : ℕ)) := by
    rw [sum_mul, sum_congr rfl fun y _ => sends_insert cA y, ← sum_redraw c, mul_sum]
    refine sum_le_sum fun y _ => ?_
    simp only [← hA', sends_update cA', update_self]
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (w0 _ _)
    have e : ∀ i, want A' (fun d => (update y c i d, x d)) (i, x c) = want A' (fun d => (y d, x d)) (i, x c) := fun i => by
      unfold want; congr 1
      exact filter_congr fun d hd => by beta_reduce; rw [update_of_ne (ne_of_mem_of_not_mem hd cA')]
    have s : ∑ i, want A' (fun d => (y d, x d)) (i, x c) ≤ K := by
      refine le_trans ?_ ((card_le_card (A'S.trans (erase_subset c S))).trans hS)
      rw [card_eq_sum_card_fiberwise (s := A') (f := y) (t := univ) fun _ _ => mem_univ _]
      exact sum_le_sum fun i _ => card_le_card fun d hd => by
        simp only [mem_filter, Prod.mk.injEq] at hd ⊢; exact ⟨hd.1, hd.2.1⟩
    have s : (∑ i, (want A' (fun d => (y d, x d)) (i, x c) : ℝ)) ≤ K := by exact_mod_cast s
    have t : (∑ i, (room v (i, x c) : ℝ)) = n (x c) := by exact_mod_cast cols (x c)
    simp only [e, sum_sub_distrib]
    rw [t]; linarith [big (x c)]
  -- the coefficient of the statistic
  let γ : (Fin N → C) → ℝ := fun y => room v (y c, x c) - α (x c) * n (y c)
  let h : Fin N → (Fin N → C) → ℝ := fun d y =>
    (if y d = y c then α (x c) else 0) - if d ∈ A' ∧ y d = y c ∧ x d = x c then 1 else 0
  have h1 : ∀ d y, |h d y| ≤ 1 := fun d y => by
    have := α0 (x c); have := α1 (x c)
    simp only [h, abs_le]
    split_ifs <;> constructor <;> linarith
  have parts : ∀ y, (room v (y c, x c) - want A' (fun d => (y d, x d)) (y c, x c) : ℝ) = γ y + ∑ d ∈ S.erase c, h d y +
      α (x c) * (n (y c) - want (S.erase c) y (y c)) := fun y => by
    have a : (want (S.erase c) y (y c) : ℝ) * α (x c) = ∑ d ∈ S.erase c, if y d = y c then α (x c) else 0 := by
      rw [want, ← sum_filter, sum_const, nsmul_eq_mul]
    have b : (want A' (fun d => (y d, x d)) (y c, x c) : ℝ) =
        ∑ d ∈ S.erase c, if d ∈ A' ∧ y d = y c ∧ x d = x c then 1 else 0 := by
      rw [want, sum_boole]
      congr 2; ext d
      simp only [mem_filter, Prod.mk.injEq]
      exact ⟨fun k => ⟨A'S k.1, k⟩, fun k => k.2⟩
    simp only [h, γ, sum_sub_distrib, ← a, ← b]; ring
  have zero : ∑ y, sends v x A' y * (α (x c) * (n (y c) - want (S.erase c) y (y c)) * φ y) = 0 := by
    have r := sum_redraw c fun y => sends v x A' y * (α (x c) * (n (y c) - want (S.erase c) y (y c)) * φ y)
    refine (mul_eq_zero.mp (r.symm.trans (sum_eq_zero fun y _ => ?_))).resolve_left C0.ne'
    simp only [sends_update cA', update_self, want_update (notMem_erase c S), mul_assoc]
    rw [← mul_sum, ← mul_sum, rel c hc y, mul_zero, mul_zero]
  set e := (b + 1) / 2 with he
  have e1 : 1 ≤ e := by omega
  set Z := ∑ y, sends v x A' y with hZ
  have Z0 : 0 ≤ Z := sum_nonneg fun y _ => w0 A' y
  -- one card fewer
  have first : |∑ y, sends v x A' y * (γ y * φ y)| ≤ g * M * ρ ^ (e - 1) * Z := by
    refine (ih (#(B.erase c)) (by rw [card_erase_of_mem hc]; omega) A' (B.erase c) rfl (erase_subset_erase c BA)
      (A'S.trans (erase_subset c S)) (g * M) (fun y => γ y * φ y) (fun y => ?_) fun d hd y => ?_).trans ?_
    · rw [abs_mul]; exact mul_le_mul (table _ _) (hφ y) (abs_nonneg _) g0
    · have dc := (mem_erase.mp hd).1.symm
      have : ∀ i, γ (update y d i) = γ y := fun i => by simp only [γ, update_of_ne dc]
      simp only [this]
      rw [sum_congr rfl fun i _ => mul_left_comm _ (γ y) _, ← mul_sum, rel d (mem_of_mem_erase hd) y, mul_zero]
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ρ0 ρ1 ?_) (by positivity)) Z0
      rw [card_erase_of_mem hc]; omega
  -- two cards fewer
  have second : ∀ d ∈ S.erase c, |∑ y, sends v x A' y * (h d y * φ y)| ≤ M * ρ ^ (e - 1) * Z := fun d hd => by
    have few : b - 2 ≤ #((B.erase c).erase d) := by
      have := pred_card_le_card_erase (s := B.erase c) (a := d)
      rw [card_erase_of_mem hc] at this; omega
    have few' : #((B.erase c).erase d) < b := by
      have := card_erase_le (s := B.erase c) (a := d)
      rw [card_erase_of_mem hc] at this; omega
    refine (ih _ few' A' ((B.erase c).erase d) rfl ((erase_subset _ _).trans (erase_subset_erase c BA))
      (A'S.trans (erase_subset c S)) M (fun y => h d y * φ y) (fun y => ?_) fun d' hd' y => ?_).trans ?_
    · rw [abs_mul]
      exact (mul_le_mul (h1 d y) (hφ y) (abs_nonneg _) zero_le_one).trans (one_mul M).le
    · have dd := (mem_erase.mp hd').1.symm
      have dc := (mem_erase.mp (mem_erase.mp hd').2).1.symm
      have : ∀ i, h d (update y d' i) = h d y := fun i => by simp only [h, update_of_ne dc, update_of_ne dd]
      simp only [this]
      rw [sum_congr rfl fun i _ => mul_left_comm _ (h d y) _, ← mul_sum,
        rel d' (mem_of_mem_erase (mem_of_mem_erase hd')) y, mul_zero]
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ρ0 ρ1 (by omega)) My) Z0
  have sum : |∑ y, sends v x A y * φ y| * (N - #A' : ℕ) ≤ (g + K) * M * ρ ^ (e - 1) * Z := by
    rw [← abs_of_pos left, ← abs_mul, sum_mul]
    have : ∑ y, sends v x A y * φ y * ((N - #A' : ℕ) : ℝ) = ∑ y, sends v x A' y * (γ y * φ y) +
        ∑ d ∈ S.erase c, ∑ y, sends v x A' y * (h d y * φ y) := by
      rw [sum_comm, ← add_zero (_ + _), ← zero, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_right_comm, sends_insert cA y, parts y, ← mul_sum, ← sum_mul]; ring
    rw [this]
    refine (abs_add_le _ _).trans ((add_le_add first ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ second))).trans ?_)
    have : (#(S.erase c) : ℝ) ≤ K := by exact_mod_cast (card_erase_le.trans hS)
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ M * ρ ^ (e - 1) * Z)
    rw [nsmul_eq_mul]; nlinarith
  refine le_of_mul_le_mul_right (sum.trans ?_) left
  have gain : (g + K) * Z ≤ ρ * ((∑ y, sends v x A y) * (N - #A' : ℕ)) := by
    rw [hρ, div_mul_eq_mul_div, le_div_iff₀ m0]
    have := mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ g + K)
    linarith
  calc _ = M * ρ ^ (e - 1) * ((g + K) * Z) := by ring
    _ ≤ M * ρ ^ (e - 1) * (ρ * ((∑ y, sends v x A y) * (N - #A' : ℕ))) := mul_le_mul_of_nonneg_left gain (by positivity)
    _ = M * ρ ^ (e - 1 + 1) * (∑ y, sends v x A y) * (N - #A' : ℕ) := by ring
    _ = _ := by rw [Nat.sub_add_cancel e1]

end Draw

/-! ### The eigenvalues -/

variable {u : Fin N → C} {κ : Perm (Fin N)}

/-- **A clean statistic of `k` cards keeps at most `ρ ^ ⌈k / 2⌉` of itself**, if pile `j` sends pile `i` its share of the deck up
to `g` cards. -/
theorem clean_eigen {S : Finset (Fin N)} {K : ℕ} (hS : #S ≤ K) (S0 : 0 < #S) {α : C → ℝ} {g m : ℝ}
    (α0 : ∀ j, 0 ≤ α j) (α1 : ∀ j, α j ≤ 1) (g0 : 0 ≤ g) (m0 : 0 < m)
    (table : ∀ i j, |(room (fun x => (u (κ x), u x)) (i, j) : ℝ) - α j * room u i| ≤ g) (big : ∀ j, m + K ≤ room u j)
    (ρ1 : Fintype.card C * (g + K) / m ≤ 1) {a : ℝ} (a0 : a ≠ 0)
    (ne : Module.End.eigenspace (round u κ) a ⊓ cleans S ≠ ⊥) :
    |a| ≤ (Fintype.card C * (g + K) / m) ^ ((#S + 1) / 2) := by
  classical
  set ρ := Fintype.card C * (g + K) / m
  obtain ⟨f, ⟨hf, cl⟩, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have ev := Module.End.mem_eigenspace_iff.mp hf
  have col : Coloured u f := by
    have : f = a⁻¹ • round u κ f := by rw [ev, smul_smul, inv_mul_cancel₀ a0, one_smul]
    intro π hπ σ
    rw [this, Pi.smul_apply, Pi.smul_apply, round_coloured κ f π hπ]
  have loc := cleans_le subset_rfl cl
  -- the statistic as a function of colours
  have some : ∀ y : Fin N → C, ∃ σ, Wears u S y σ := fun y => by
    have : 0 < wears u S y := by
      rw [count_colours]
      refine Nat.mul_pos (Nat.factorial_pos _) (prod_pos fun i _ => Nat.pos_of_ne_zero fun z => ?_)
      have := Nat.descFactorial_eq_zero_iff_lt.mp z
      have w : want S y i ≤ K := (card_filter_le _ _).trans hS
      have b := big i
      have : (room u i : ℝ) < K := by exact_mod_cast this.trans_le w
      linarith
    obtain ⟨σ, h⟩ := card_pos.mp this
    exact ⟨σ, (mem_filter.mp h).2⟩
  choose pick hpick using some
  let φ : (Fin N → C) → ℝ := fun y => f (pick y)
  have val : ∀ y σ, Wears u S y σ → φ y = f σ := fun y σ h =>
    coloured_eq loc col fun c hc => (hpick y c hc).trans (h c hc).symm
  -- it is clean
  have rel : ∀ c ∈ S, ∀ y, ∑ i, (room u i - want (S.erase c) y i : ℝ) * φ (update y c i) = 0 := by
    intro c hc y
    set σ := pick y
    have hσ : Wears u S y σ := hpick y
    have at' : ∀ d ∉ S.erase c, f (σ * swap c d) = φ (update y c (u (σ d))) := fun d hd => by
      refine (val _ _ fun e he => ?_).symm
      rw [Perm.mul_apply]
      by_cases ec : e = c
      · subst ec; rw [swap_apply_left, update_self]
      · have ed : e ≠ d := fun h => hd (mem_erase.mpr ⟨h ▸ ec, h ▸ he⟩)
        rw [swap_apply_of_ne_of_ne ec ed, update_of_ne ec, hσ e he]
    have sum : ∑ d ∈ univ \ S.erase c, f (σ * swap c d) = 0 := by
      have e : univ \ S.erase c = insert c (univ \ S) := by
        ext d; by_cases h : d = c
        · subst h; simp
        · simp [h]
      rw [e, sum_insert (by simp [hc]), cl.mean c hc, swap_self]
      exact add_neg_cancel (f σ)
    rw [sum_congr rfl fun d hd => at' d (mem_sdiff.mp hd).2,
      ← sum_fiberwise_of_maps_to (g := fun d => u (σ d)) (t := univ) fun _ _ => mem_univ _] at sum
    refine Eq.trans (sum_congr rfl fun i _ => ?_) sum
    rw [sum_congr rfl fun d hd => by rw [(mem_filter.mp hd).2], sum_const, nsmul_eq_mul]
    congr 1
    have all : #(univ.filter fun d => u (σ d) = i) = room u i := card_equiv σ fun d => by simp
    have ins : want (S.erase c) y i = #((S.erase c).filter fun d => u (σ d) = i) := by
      unfold want; congr 1
      exact filter_congr fun d hd => by rw [hσ d (mem_of_mem_erase hd)]
    have := card_union_of_disjoint (disjoint_filter_filter (p := fun d => u (σ d) = i) (q := fun d => u (σ d) = i)
      (disjoint_sdiff (s := S.erase c) (t := univ)))
    rw [← filter_union, union_sdiff_of_subset (subset_univ _), all, ← ins] at this
    rw [this]; push_cast; ring
  -- where it is largest
  obtain ⟨σ₀, -, top⟩ := exists_max_image univ (fun σ => |f σ|) univ_nonempty
  have top : ∀ σ, |f σ| ≤ |f σ₀| := fun σ => top σ (mem_univ σ)
  have pos : 0 < |f σ₀| := by
    refine lt_of_le_of_ne (abs_nonneg _) fun z => f0 (funext fun σ => ?_)
    exact abs_nonpos_iff.mp ((top σ).trans z.ge)
  let x : Fin N → C := fun c => u (σ₀ c)
  let v : Fin N → C × C := fun x => (u (κ x), u x)
  let D : ℝ := #(univ.filter fun y : Fin N → C => ∀ c ∈ S, y c = x c)
  have same : ∀ z : Fin N → C, (#(univ.filter fun y : Fin N → C => ∀ c ∈ S, y c = z c) : ℝ) = D := fun z => by
    have : ∀ z : Fin N → C, (univ.filter fun y : Fin N → C => ∀ c ∈ S, y c = z c) =
        Fintype.piFinset fun c => if c ∈ S then {z c} else univ := fun z => by
      ext y
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      exact forall_congr' fun c => by split_ifs with h <;> simp [h]
    simp only [D, this, Fintype.card_piFinset]
    congr 1
    exact prod_congr rfl fun c _ => by split_ifs <;> simp
  have D0 : 0 < D := by
    simp only [D]; exact_mod_cast card_pos.mpr ⟨x, by simp⟩
  have move : ∀ ψ : (Fin N → C) → ℝ, (∀ y σ, Wears u S y σ → ψ y = ψ fun c => u (σ c)) →
      ∑ y, sends v x S y * ψ y = D * ∑ σ, (if Wears u S x σ then 1 else 0) * ψ fun c => u (κ (σ c)) := fun ψ hψ => by
    have a : ∀ y, sends v x S y * ψ y = ∑ σ, if Wears u S x σ ∧ ∀ c ∈ S, y c = u (κ (σ c)) then ψ fun c => u (κ (σ c)) else 0 := by
      intro y
      rw [sends, wears, ← sum_filter, card_eq_sum_ones, Nat.cast_sum, sum_mul]
      refine sum_congr (filter_congr fun σ _ => ?_) fun σ hσ => ?_
      · simp only [Wears, v, Prod.mk.injEq]
        exact ⟨fun h => ⟨fun c hc => (h c hc).2, fun c hc => (h c hc).1.symm⟩, fun h c hc => ⟨(h.2 c hc).symm, h.1 c hc⟩⟩
      · rw [Nat.cast_one, one_mul]
        exact hψ y (κ * σ) fun c hc => ((mem_filter.mp hσ).2.2 c hc).symm
    rw [sum_congr rfl fun y _ => a y, sum_comm, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h : Wears u S x σ
    · simp only [h, true_and, ite_true, one_mul]
      rw [← sum_filter, sum_const, nsmul_eq_mul, same]
    · simp [h]
  have bound := draw_le (v := v) (x := x) (n := room u) hS α0 α1 g0 m0 table (fun j => ?_) big ρ1 #S S S rfl subset_rfl subset_rfl
    |f σ₀| φ (fun y => top _) rel
  swap
  · have : room u j = #(univ.filter fun x => u x = j) := rfl
    rw [this, card_eq_sum_card_fiberwise (f := fun x => u (κ x)) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun i _ => ?_
    unfold room; congr 1
    ext x; simp [v, and_comm]
  have one := move (fun _ => 1) fun _ _ _ => rfl
  simp only [mul_one] at one
  rw [move φ fun y σ h => (val y σ h).trans (val _ σ fun _ _ => rfl).symm, one, abs_mul, abs_of_pos D0] at bound
  set W : ℝ := ∑ σ, if Wears u S x σ then 1 else 0 with hW
  have W0 : 0 < W := by
    rw [hW, sum_boole]
    exact_mod_cast card_pos.mpr ⟨σ₀, mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩⟩
  -- the eigenvalue equation
  have form := round_form κ f (fun σ => if Wears u S x σ then (1 : ℝ) else 0) col fun π hπ σ =>
    if_congr (forall₂_congr fun c _ => by rw [Perm.mul_apply, hπ]) rfl rfl
  have mean0 : ∑ σ, f σ = 0 := by
    have := clean_orth (S' := ∅) (h := fun _ => 1) cl (fun _ _ _ _ _ => rfl) (by rwa [card_empty])
    simpa using this
  rw [ev, mean0, mul_zero, zero_div, sub_zero] at form
  have lhs : ∑ σ, (if Wears u S x σ then (1 : ℝ) else 0) * (a • f) σ = a * f σ₀ * W := by
    rw [hW, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h : Wears u S x σ
    · simp only [h, ite_true, one_mul, mul_one, Pi.smul_apply, smul_eq_mul]
      rw [coloured_eq loc col fun c hc => h c hc]
    · simp [h]
  have rhs : ∑ σ, (if Wears u S x σ then (1 : ℝ) else 0) * f (κ * σ) =
      ∑ σ, (if Wears u S x σ then 1 else 0) * φ fun c => u (κ (σ c)) :=
    sum_congr rfl fun σ _ => congrArg _ (val (fun c => u (κ (σ c))) (κ * σ) fun _ _ => rfl).symm
  rw [← rhs, ← form, lhs, abs_mul, abs_mul, abs_of_pos W0] at bound
  refine le_of_mul_le_mul_right ?_ (mul_pos D0 (mul_pos pos W0))
  linarith

/-! ### Two routes of an even table -/

variable {p q : ℕ} {u : Fin N → Fin p}

/-- Statistics of more cards than this are rare enough. -/
def manyCards (p : ℕ) : ℕ := 2 * (p * p) + 2

/-- What bounds the distance after two routes, up to the factor `1 / q`. -/
def spread (p : ℕ) : ℕ :=
  16 * manyCards p ^ 3 * (8 * manyCards p * (p * p)) ^ manyCards p + (4 * p) ^ (2 * (p * p)) * (manyCards p).factorial

/-- **Two routes are enough**: the fourth powers of the eigenvalues of a round add up to at most `spread p / q`. -/
theorem even_fourth {r : Fin p → ℕ} (p2 : 2 ≤ p) (hq : 8 * manyCards p ^ 2 ≤ q) (hr : ∀ i, r i ≤ 2 * p) (hκ : κ * κ = 1)
    (hroom : ∀ i, room u i = p * q + r i)
    (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = evenTable q r i j) :
    powers (round_fair (u := u) hκ).symmetric (2 * (1 + 1)) ≤ spread p / q := by
  set K := manyCards p with hK
  have eK : K = 2 * (p * p) + 2 := rfl
  have K6 : 6 ≤ K := by nlinarith
  have pK : 2 * p ≤ K := by nlinarith
  have Kq : 4 * K ≤ q := by nlinarith
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have p0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have k0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have x1 : (4 * K / q : ℝ) ≤ 1 := by rw [div_le_one q0]; exact_mod_cast Kq
  have x0 : (0 : ℝ) ≤ 4 * K / q := by positivity
  set cH : ℝ := (4 * (p * q)) ^ (p * p) * (q + 1) * K.factorial / (q + 1) ^ K
  have modes := (round_fair (u := u) hκ).modes_le (t := fun _ => 16 * K ^ 2 / q) (c := fun k => (4 * K / q) ^ k)
    (cH := cH) (tN := (4 * (p * q)) ^ (p * p)) K 1 (fun k => by positivity) (by positivity)
    (fun S hS => (few_even hr hκ hroom hT p2 K6 pK hq (mem_Icc.mp hS).2).clean) (total_le (by omega) hr hκ (by omega) hroom hT)
    (fun a S hS ne => ?_) fun a S hS ne => many_even hr hκ hroom hT p2 (by omega) hS.le ne
  · refine modes.trans ?_
    have Nle : (N : ℝ) ≤ 2 * (p * p) * q := by
      have := even_size hroom; have := even_rest hr
      have : 2 * (p * p) ≤ p * p * q := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
      have : p * (p * q) = p * p * q := by ring
      exact_mod_cast (by rw [show 2 * (p * p) * q = p * p * q + p * p * q by ring]; omega : N ≤ 2 * (p * p) * q)
    have pp : (1 : ℝ) ≤ p * p := by exact_mod_cast (by nlinarith : 1 ≤ p * p)
    have one : (1 : ℝ) ≤ 8 * K * (p * p) := by
      have : (6 : ℝ) ≤ K := by exact_mod_cast K6
      nlinarith
    have few : ∑ k ∈ Icc 1 K, (N.choose k : ℝ) * (((4 * K / q) ^ k) ^ 1 * (16 * K ^ 2 / q)) ≤
        (16 * K ^ 3 * (8 * K * (p * p)) ^ K / q : ℝ) := by
      refine (sum_le_card_nsmul _ _ ((8 * K * (p * p)) ^ K * (16 * K ^ 2 / q) : ℝ) fun k hk => ?_).trans (le_of_eq ?_)
      · rw [pow_one, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc _ ≤ (N : ℝ) ^ k * (4 * K / q) ^ k := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast Nat.choose_le_pow N k
          _ = (N * (4 * K / q)) ^ k := (mul_pow _ _ _).symm
          _ ≤ (8 * K * (p * p)) ^ k := by
              refine pow_le_pow_left₀ (by positivity) ?_ k
              rw [mul_div_assoc', div_le_iff₀ q0]; nlinarith
          _ ≤ _ := pow_le_pow_right₀ one (mem_Icc.mp hk).2
      · rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    have many : cH ^ 1 * (4 * (p * q)) ^ (p * p) ≤ (4 * p) ^ (2 * (p * p)) * K.factorial / q := by
      simp only [cH, pow_one]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) q0]
      have e : (4 * (p * q) : ℝ) ^ (p * p) * (q + 1) * K.factorial * (4 * (p * q)) ^ (p * p) * q =
          (4 * p) ^ (2 * (p * p)) * K.factorial * (q ^ (2 * (p * p)) * q * (q + 1)) := by
        rw [show (4 * (p * q) : ℝ) = 4 * p * q by ring, mul_pow, two_mul, pow_add, pow_add]; ring
      rw [e, eK, pow_add _ (2 * (p * p)) 2, sq (_ + 1 : ℝ), ← mul_assoc (_ ^ _) (_ + 1 : ℝ)]
      gcongr <;> linarith
    refine (add_le_add few many).trans (le_of_eq ?_)
    rw [← add_div, spread, ← hK]; push_cast; rfl
  · -- few cards
    obtain ⟨h1, h2⟩ := mem_Icc.mp hS
    by_cases a0 : a = 0
    · rw [a0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    have pp : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    have pK' : (2 * p : ℝ) ≤ K := by exact_mod_cast pK
    have Kq' : (4 * K : ℝ) ≤ q := by exact_mod_cast Kq
    have ρ : (Fintype.card (Fin p) * (2 * p + K) / (p * q / 2) : ℝ) ≤ 4 * K / q := by
      rw [Fintype.card_fin, div_le_div_iff₀ (by positivity) q0]
      nlinarith [mul_nonneg (mul_nonneg p0.le q0.le) (sub_nonneg.mpr pK')]
    have eig := clean_eigen (u := u) (κ := κ) (K := K) (g := 2 * p) (m := p * q / 2) (α := fun _ => 1 / p) h2 h1 (fun _ => by positivity)
      (fun _ => by rw [div_le_one p0]; exact pp) (by positivity) (by positivity) (fun i j => ?_) (fun j => ?_) (ρ.trans x1) a0 ne
    · have := pow_le_pow_left₀ (abs_nonneg a) eig 2
      rw [sq_abs, ← pow_mul] at this
      refine this.trans ((pow_le_pow_left₀ (by positivity) ρ _).trans (pow_le_pow_of_le_one x0 x1 (by omega)))
    · have hr := hr i
      have r2 : (r i : ℝ) ≤ 2 * p := by exact_mod_cast hr
      have r0 : (0 : ℝ) ≤ r i := Nat.cast_nonneg _
      have rp : (r i / p : ℝ) ≤ r i := div_le_self r0 pp
      have rp0 : (0 : ℝ) ≤ r i / p := by positivity
      rw [hT, hroom]; push_cast
      rw [show (1 / p * (p * q + r i) : ℝ) = q + r i / p by field_simp]
      unfold evenTable
      split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
    · rw [hroom]; push_cast
      have := mul_le_mul pp Kq' (by positivity) p0.le
      have : (0 : ℝ) ≤ r j := Nat.cast_nonneg _
      linarith

end Shufflemath.HumanTime
