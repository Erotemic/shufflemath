module

public import Shufflemath.HumanTime.Modes

@[expose] public section

/-!
# The trace of one round, as a sum over piles

After an ideal phase a statistic of the cards `S` depends only on the pile (`colour`) of each of
them.  So the trace of the square of one round is a sum over two assignments of piles to the
cards `S`, before and after the route (`trace_colours`), and the number of decks with a
given assignment is a product of falling factorials (`count_colours`).
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-! ### Counting -/

/-- `σ` puts every card `c` of `S` at a place of colour `z c`. -/
def Wears (u : Fin N → C) (S : Finset (Fin N)) (z : Fin N → C) (σ : Perm (Fin N)) : Prop :=
  ∀ c ∈ S, u (σ c) = z c

instance (u : Fin N → C) (S : Finset (Fin N)) (z : Fin N → C) : DecidablePred (Wears u S z) :=
  fun _ => inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- Decks that fit. -/
def wears (u : Fin N → C) (S : Finset (Fin N)) (z : Fin N → C) : ℕ :=
  #(univ.filter (Wears u S z))

/-- Places of colour `a`. -/
def room (u : Fin N → C) (a : C) : ℕ := #(univ.filter fun x => u x = a)

/-- Cards of `S` that want colour `a`. -/
def want (S : Finset (Fin N)) (z : Fin N → C) (a : C) : ℕ := #(S.filter fun c => z c = a)

omit [Fintype C] in
lemma wears_insert (u : Fin N → C) {S : Finset (Fin N)} (z : Fin N → C) {c : Fin N} (hc : c ∉ S) :
    wears u (insert c S) z * (N - #S) = wears u S z * (room u (z c) - want S z (z c)) := by
  -- pairs of a deck that fits `S` and a card outside `S` at a place of colour `z c`
  have left : ∀ d ∈ Sᶜ, #((univ.filter (Wears u S z)).filter fun σ => u (σ d) = z c) =
      wears u (insert c S) z := by
    intro d hd
    have hd := mem_compl.mp hd
    refine card_bij' (fun σ _ => σ * swap c d) (fun σ _ => σ * swap c d) ?_ ?_
      (fun σ _ => by simp [mul_assoc]) (fun σ _ => by simp [mul_assoc])
    · intro σ h
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [Perm.mul_apply, swap_apply_left]; exact h.2
      · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hc) (ne_of_mem_of_not_mem hx hd)]
        exact h.1 x hx
    · intro σ h
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hc) (ne_of_mem_of_not_mem hx hd)]
        exact h x (mem_insert_of_mem hx)
      · rw [Perm.mul_apply, swap_apply_right]; exact h c (mem_insert_self _ _)
  have right : ∀ σ ∈ univ.filter (Wears u S z),
      #(Sᶜ.filter fun d => u (σ d) = z c) = room u (z c) - want S z (z c) := by
    intro σ h
    have h := (mem_filter.mp h).2
    have all : #(univ.filter fun d => u (σ d) = z c) = room u (z c) :=
      card_equiv σ fun d => by simp
    have ins : want S z (z c) = #(S.filter fun d => u (σ d) = z c) := by
      refine congrArg card (filter_congr fun d hd => ?_)
      rw [h d hd]
    have := card_union_of_disjoint (disjoint_filter_filter (p := fun d => u (σ d) = z c)
      (q := fun d => u (σ d) = z c) (disjoint_compl_right (a := S)))
    rw [← filter_union, union_compl, all, ← ins] at this
    omega
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ.filter (Wears u S z)) (t := Sᶜ)
    fun σ d => u (σ d) = z c
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [sum_congr rfl right, sum_congr rfl left, sum_const, sum_const, card_compl, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul] at this
  rw [mul_comm]; exact this.symm

/-- The number of decks that fit. -/
theorem count_colours (u : Fin N → C) (S : Finset (Fin N)) (z : Fin N → C) :
    wears u S z = (N - #S).factorial * ∏ a, (room u a).descFactorial (want S z a) := by
  induction S using Finset.induction_on with
  | empty =>
    have all : univ.filter (Wears u ∅ z) = univ :=
      filter_true_of_mem fun σ _ c hc => absurd hc (notMem_empty c)
    simp [wears, all, want, Fintype.card_perm]
  | insert c S hc ih =>
    have lt : #S < N := by
      have := card_le_univ (insert c S)
      rw [card_insert_of_notMem hc, Fintype.card_fin] at this; omega
    have step := wears_insert u z hc
    have w : ∀ a, want (insert c S) z a = want S z a + if a = z c then 1 else 0 := by
      intro a
      rw [want, filter_insert]
      by_cases h : z c = a
      · rw [ite_eq_left h, ite_eq_left h.symm, card_insert_of_notMem fun m => hc (mem_filter.mp m).1]; rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; rfl
    have prod : ∏ a, (room u a).descFactorial (want (insert c S) z a) =
        (room u (z c) - want S z (z c)) * ∏ a, (room u a).descFactorial (want S z a) := by
      rw [← mul_prod_erase univ _ (mem_univ (z c)), ← mul_prod_erase univ
        (fun a => (room u a).descFactorial (want S z a)) (mem_univ (z c)), w, ite_eq_left rfl,
        Nat.descFactorial_succ, mul_assoc]
      congr 2
      refine prod_congr rfl fun a ha => ?_
      rw [w, ite_eq_right (ne_of_mem_erase ha), add_zero]
    have pos : 0 < N - #S := by omega
    refine Nat.eq_of_mul_eq_mul_right pos ?_
    rw [step, ih, prod, card_insert_of_notMem hc]
    have : (N - #S).factorial = (N - #S) * (N - (#S + 1)).factorial := by
      rw [show N - #S = N - (#S + 1) + 1 by omega, Nat.factorial_succ]
    rw [this]; ring

/-! ### Statistics of piles -/

/-- Statistics that see only the colours of the places. -/
def Coloured (u : Fin N → C) (f : Perm (Fin N) → ℝ) : Prop :=
  ∀ π : Perm (Fin N), (∀ x, u (π x) = u x) → ∀ σ, f (π * σ) = f σ

omit [Fintype C] in
/-- Two colourings with equally many points of every colour differ by a permutation. -/
lemma exists_match {X : Type*} [Fintype X] [DecidableEq X] (f g : X → C)
    (h : ∀ a, #(univ.filter fun x => f x = a) = #(univ.filter fun x => g x = a)) :
    ∃ π : Perm X, ∀ x, g (π x) = f x := by
  have e : ∀ a, Nonempty ({x // f x = a} ≃ {x // g x = a}) := fun a =>
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])⟩
  let e : ∀ a, {x // f x = a} ≃ {x // g x = a} := fun a => (e a).some
  refine ⟨((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv g), fun x => ?_⟩
  exact (e (f x) ⟨x, rfl⟩).2

omit [Fintype C] in
/-- A coloured statistic of the cards `S` depends on the colours of their places only. -/
lemma coloured_eq {u : Fin N → C} {S : Finset (Fin N)} {f : Perm (Fin N) → ℝ} (hl : f ∈ locals S)
    (hc : Coloured u f) {σ τ : Perm (Fin N)} (h : ∀ c ∈ S, u (σ c) = u (τ c)) : f σ = f τ := by
  -- rename the other cards so that all colours agree
  have cnt : ∀ (σ : Perm (Fin N)) a, #(univ.filter fun x : {x // x ∉ S} => u (σ x) = a) +
      #(S.filter fun c => u (σ c) = a) = room u a := by
    intro σ a
    have all : #(univ.filter fun d => u (σ d) = a) = room u a := card_equiv σ fun d => by simp
    rw [← all, ← filter_union_filter_not_eq (fun x => x ∈ S) (univ.filter fun d => u (σ d) = a),
      card_union_of_disjoint (disjoint_filter_filter_not _ _ _), add_comm]
    congr 1
    · congr 1; ext x; simp [and_comm]
    · rw [← card_map (Function.Embedding.subtype _)]
      congr 1; ext x; simp [and_comm]
  obtain ⟨ρ, hρ⟩ := exists_match (fun x : {x // x ∉ S} => u (τ x)) (fun x => u (σ x)) fun a => by
    have e : S.filter (fun c => u (σ c) = a) = S.filter fun c => u (τ c) = a :=
      filter_congr fun c hc => by rw [h c hc]
    have := cnt σ a; have := cnt τ a; rw [e] at *; omega
  set π : Perm (Fin N) := Perm.ofSubtype ρ
  have fixS : ∀ c ∈ S, π c = c := fun c hc => Perm.ofSubtype_apply_of_not_mem ρ (by simpa using hc)
  have match' : ∀ x, u (σ (π x)) = u (τ x) := by
    intro x
    by_cases hx : x ∈ S
    · rw [fixS x hx, h x hx]
    · rw [Perm.ofSubtype_apply_of_mem ρ hx]; exact hρ ⟨x, hx⟩
  have a : f (σ * π) = f σ := by
    have : ∀ (ρ : Perm {x // x ∉ S}) (σ : Perm (Fin N)), f (σ * Perm.ofSubtype ρ) = f σ := by
      intro ρ
      induction ρ using Perm.swap_induction_on' with
      | one => intro σ; rw [map_one, mul_one]
      | mul_swap ρ x y _ ih =>
        intro σ
        rw [map_mul, ← mul_assoc, Perm.ofSubtype_swap_eq, hl x x.2 y y.2, ih]
    exact this ρ σ
  have b := hc (τ * (σ * π)⁻¹) (fun x => by
    have := match' ((σ * π)⁻¹ x)
    rw [Perm.mul_apply, ← this, ← Perm.mul_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply])
    (σ * π)
  rw [inv_mul_cancel_right] at b
  rw [← a, ← b]

/-! ### A round forgets statistics of very many cards -/

lemma local_rename {S : Finset (Fin N)} {f : Perm (Fin N) → ℝ} (hf : f ∈ locals S)
    (π : Perm (Fin N)) : (fun σ => f (σ * π)) ∈ locals (S.map π.toEmbedding) := by
  intro a ha b hb σ
  rw [mem_map_equiv] at ha hb
  have : σ * swap a b * π = σ * π * swap (π.symm a) (π.symm b) := by
    rw [mul_assoc, mul_assoc, Equiv.mul_swap_eq_swap_mul, apply_symm_apply, apply_symm_apply]
  change f (σ * swap a b * π) = _
  rw [this]; exact hf _ ha _ hb _

/-- A clean statistic is orthogonal to every statistic of fewer cards. -/
lemma clean_orth {S S' : Finset (Fin N)} {g h : Perm (Fin N) → ℝ} (hg : g ∈ cleans S)
    (hh : h ∈ locals S') (lt : #S' < #S) : ∑ σ, g σ * h σ = 0 := by
  induction hj : #(S' \ S) using Nat.strong_induction_on generalizing S' h with
  | _ j ih =>
  obtain ⟨c, hc, hc'⟩ : ∃ c ∈ S, c ∉ S' := not_subset.mp fun s => by have := card_le_card s; omega
  have shift : ∀ d, ∑ σ, g (σ * swap c d) * h σ = ∑ σ, g σ * h (σ * swap c d) := fun d => by
    rw [← Equiv.sum_comp (Equiv.mulRight (swap c d))]
    exact sum_congr rfl fun σ _ => by simp [mul_assoc]
  have each : ∀ d ∈ univ \ S, (∑ σ, g σ * h (σ * swap c d)) =
      if d ∈ S' then 0 else ∑ σ, g σ * h σ := by
    intro d hd
    have hd := (mem_sdiff.mp hd).2
    split_ifs with m
    · refine ih _ ?_ (local_rename hh (swap c d)) (by rwa [card_map]) rfl
      rw [← hj]
      refine card_lt_card ⟨fun x hx => ?_, fun s => ?_⟩
      · simp only [mem_sdiff, mem_map_equiv, symm_swap] at hx ⊢
        have xc : x ≠ c := fun e => hx.2 (e ▸ hc)
        have xd : x ≠ d := fun e => by rw [e, swap_apply_right] at hx; exact hc' hx.1
        rwa [swap_apply_of_ne_of_ne xc xd] at hx
      · have := s (mem_sdiff.mpr ⟨m, hd⟩)
        simp only [mem_sdiff, mem_map_equiv, symm_swap, swap_apply_right] at this
        exact hc' this.1
    · exact sum_congr rfl fun σ _ => by rw [hh c hc' d m]
  have tot : ∑ d ∈ univ \ S, ∑ σ, g σ * h (σ * swap c d) = -∑ σ, g σ * h σ := by
    simp only [← shift]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_mul, hg.mean c hc]; ring
  rw [sum_congr rfl each, ← sum_filter_add_sum_filter_not _ (· ∈ S'),
    sum_congr rfl fun d hd => ite_eq_left (mem_filter.mp hd).2, sum_const_zero, zero_add,
    sum_congr rfl fun d hd => ite_eq_right (mem_filter.mp hd).2, sum_const, nsmul_eq_mul] at tot
  have pos : (0 : ℝ) ≤ #((univ \ S).filter fun d => ¬d ∈ S') := Nat.cast_nonneg _
  have : (#((univ \ S).filter fun d => ¬d ∈ S') + 1 : ℝ) * ∑ σ, g σ * h σ = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (by positivity)

/-- Fill up an assignment for the cards `S`. -/
def paint (S : Finset (Fin N)) (a : C) (x : S → C) (c : Fin N) : C := if h : c ∈ S then x ⟨c, h⟩ else a

omit [Fintype C] [DecidableEq C] in
lemma wears_paint {u : Fin N → C} {S : Finset (Fin N)} {a : C} {x : S → C} {σ : Perm (Fin N)} :
    Wears u S (paint S a x) σ ↔ (fun c : S => u (σ c)) = x := by
  constructor
  · intro h; funext c
    have := h c c.2
    simpa [paint] using this
  · rintro rfl c hc
    simp [paint, hc]

/-- 1 if the cards `S` have the colours `x`, else 0. -/
def wearing (u : Fin N → C) (S : Finset (Fin N)) (a₀ : C) (x : S → C) (σ : Perm (Fin N)) : ℝ :=
  if Wears u S (paint S a₀ x) σ then 1 else 0

section Wearing

variable {u : Fin N → C} {S : Finset (Fin N)} {a₀ : C}

omit [Fintype C] in
lemma sum_wearing (x : S → C) : ∑ σ, wearing u S a₀ x σ = wears u S (paint S a₀ x) := by
  simp [wearing, wears]

omit [Fintype C] in
lemma wearing_local (x : S → C) : wearing u S a₀ x ∈ locals S := fun a ha b hb σ => by
  simp only [wearing, wears_paint]
  refine if_congr (Eq.congr (funext fun c => ?_) rfl) rfl rfl
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem c.2 ha) (ne_of_mem_of_not_mem c.2 hb)]

lemma wearing_one (σ : Perm (Fin N)) : ∑ x, wearing u S a₀ x σ = 1 := by simp [wearing, wears_paint]

omit [Fintype C] in
lemma wearing_coloured (x : S → C) : Coloured u (wearing u S a₀ x) := fun π hπ σ => by
  simp only [wearing, wears_paint, Perm.mul_apply, hπ]

omit [Fintype C] in
lemma wearing_zero {x : S → C} (h : wears u S (paint S a₀ x) = 0) : wearing u S a₀ x = 0 := funext fun σ => by
  have := card_eq_zero.mp h
  exact ite_eq_right fun hσ => (notMem_empty σ) (this ▸ mem_filter.mpr ⟨mem_univ _, hσ⟩)

/-- Coloured statistics of `S` are expanded in the colours of `S`. -/
lemma expand_colours {f g : Perm (Fin N) → ℝ} (hf : f ∈ locals S) (cf : Coloured u f) (hg : g ∈ locals S) (cg : Coloured u g) :
    ∑ σ, f σ * g σ = ∑ x, (∑ σ, wearing u S a₀ x σ * f σ) * (∑ σ, wearing u S a₀ x σ * g σ) / wears u S (paint S a₀ x) := by
  have part : ∀ x, (∑ σ, wearing u S a₀ x σ * f σ) * (∑ σ, wearing u S a₀ x σ * g σ) / wears u S (paint S a₀ x) =
      ∑ σ, wearing u S a₀ x σ * (f σ * g σ) := by
    intro x
    by_cases h : ∃ τ, Wears u S (paint S a₀ x) τ
    · obtain ⟨τ, hτ⟩ := h
      have val : ∀ {f}, f ∈ locals S → Coloured u f → ∀ σ, wearing u S a₀ x σ * f σ = wearing u S a₀ x σ * f τ := by
        intro f hl hc σ
        simp only [wearing]
        split_ifs with hσ
        · rw [coloured_eq hl hc fun c hcS => (hσ c hcS).trans (hτ c hcS).symm]
        · simp
      have npos : (wears u S (paint S a₀ x) : ℝ) ≠ 0 := by
        exact_mod_cast (card_pos.mpr ⟨τ, mem_filter.mpr ⟨mem_univ _, hτ⟩⟩).ne'
      have both : ∀ σ, wearing u S a₀ x σ * (f σ * g σ) = wearing u S a₀ x σ * (f τ * g τ) := fun σ => by
        rw [← mul_assoc, val hf cf, mul_right_comm, val hg cg]; ring
      rw [sum_congr rfl fun σ _ => val hf cf σ, sum_congr rfl fun σ _ => val hg cg σ, sum_congr rfl fun σ _ => both σ,
        ← sum_mul, ← sum_mul, ← sum_mul, sum_wearing]
      field_simp
    · push Not at h
      have z : ∀ σ, wearing u S a₀ x σ = 0 := fun σ => ite_eq_right (h σ)
      simp [z]
  rw [sum_congr rfl fun x _ => part x, sum_comm]
  exact sum_congr rfl fun σ _ => by rw [← sum_mul, wearing_one, one_mul]

end Wearing

/-- **The trace of an operator on colours.**  `T` treats all cards alike, sends every statistic to one of colours and
kills constants; `B` is symmetric and as large as `T` at every statistic. -/
theorem trace_by {B T : Module.End ℝ (Perm (Fin N) → ℝ)} (hB : Fair B) {u : Fin N → C}
    (size : ∀ f, ∑ σ, B f σ ^ 2 = ∑ σ, T f σ ^ 2) (rename : ∀ f (π : Perm (Fin N)), T (fun σ => f (σ * π)) = fun σ => T f (σ * π))
    (const : T (fun _ => 1) = 0) (range : ∀ f, Coloured u (T f))
    (eigen : ∀ a ≠ 0, ∀ f ∈ Module.End.eigenspace B a, Coloured u f) (S : Finset (Fin N)) (a₀ : C)
    {m : (S → C) → (S → C) → ℝ} (form : ∀ x y, ∑ σ, wearing u S a₀ y σ * T (wearing u S a₀ x) σ =
      m x y - wears u S (paint S a₀ y) * wears u S (paint S a₀ x) / N.factorial) {t : ℝ}
    (ht : ∑ x, ∑ y, m x y ^ 2 / (wears u S (paint S a₀ x) * wears u S (paint S a₀ y)) ≤ t) : TraceLe B S (t - 1) := by
  classical
  let I := wearing u S a₀
  let n : (S → C) → ℝ := fun x => wears u S (paint S a₀ x)
  let F : ℝ := N.factorial
  have F0 : 0 < F := by simp only [F]; positivity
  have n0 : ∀ x, 0 ≤ n x := fun _ => Nat.cast_nonneg _
  let e : (S → C) → Perm (Fin N) → ℝ := fun x σ => (Real.sqrt (n x))⁻¹ * I x σ
  have expand : ∀ f ∈ locals S, Coloured u f → ∑ σ, f σ * f σ = ∑ x, (∑ σ, e x σ * f σ) ^ 2 := by
    intro f hl hc
    rw [expand_colours (a₀ := a₀) hl hc hl hc]
    refine sum_congr rfl fun x _ => ?_
    simp only [e, mul_assoc, ← mul_sum]
    rw [mul_pow, inv_pow, Real.sq_sqrt (n0 x), div_eq_inv_mul, pow_two]
  have Tloc : ∀ f ∈ locals S, T f ∈ locals S := fun f hf a ha b hb σ => by
    have r := congrFun (rename f (swap a b)) σ
    have s : (fun σ => f (σ * swap a b)) = f := funext fun σ => hf a ha b hb σ
    rw [s] at r; exact r.symm
  -- the space of coloured statistics of `S`
  let L : Submodule ℝ (Perm (Fin N) → ℝ) :=
    { carrier := {f | f ∈ locals S ∧ Coloured u f}
      zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ => rfl⟩
      add_mem' := fun hf hg => ⟨Submodule.add_mem _ hf.1 hg.1, fun π h σ => by
        simp only [Pi.add_apply, hf.2 π h, hg.2 π h]⟩
      smul_mem' := fun c f hf => ⟨Submodule.smul_mem _ _ hf.1, fun π h σ => by
        simp only [Pi.smul_apply, hf.2 π h]⟩ }
  have norm_vec : ∀ f : Perm (Fin N) → ℝ, ‖vec f‖ ^ 2 = ∑ σ, f σ * f σ := fun f => by
    rw [← real_inner_self_eq_norm_sq, inner_vec]
  intro s
  have key := sum_sq_eigen_le hB.symmetric (fun x => vec (e x)) (L.map vec.toLinearMap) (by
    rintro _ ⟨f, hf, rfl⟩
    change ‖vec f‖ ^ 2 = ∑ x, inner ℝ (vec (e x)) (vec f) ^ 2
    simp only [norm_vec, inner_vec]
    exact expand f hf.1 hf.2) s
  have same : ∀ a, a ^ 2 * (Module.finrank ℝ (Module.End.eigenspace B a ⊓ locals S : Submodule ℝ _) : ℝ)
      ≤ a ^ 2 * Module.finrank ℝ (Module.End.eigenspace (onVec B) a ⊓ L.map vec.toLinearMap :
        Submodule ℝ _) := by
    intro a
    by_cases a0 : a = 0
    · subst a0; simp
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (sq_nonneg a)
    refine (le_of_eq (vec.submoduleMap (Module.End.eigenspace B a ⊓ locals S)).finrank_eq).trans
      (Submodule.finrank_mono ?_)
    rintro _ ⟨f, ⟨hf, hl⟩, rfl⟩
    rw [eigen_map]
    refine ⟨⟨f, hf, rfl⟩, f, ⟨hl, ?_⟩, rfl⟩
    exact eigen a a0 f hf
  refine (sum_le_sum fun a _ => same a).trans (key.trans ?_)
  -- the squared norms
  have entry : ∀ x y, (∑ σ, e y σ * T (e x) σ) ^ 2 = (m x y - n y * n x / F) ^ 2 / (n x * n y) := by
    intro x y
    have hx : e x = (Real.sqrt (n x))⁻¹ • I x := rfl
    have : ∑ σ, e y σ * T (e x) σ = (Real.sqrt (n y))⁻¹ * (Real.sqrt (n x))⁻¹ * (m x y - n y * n x / F) := by
      rw [hx, map_smul, ← form, mul_sum]
      exact sum_congr rfl fun σ _ => by simp only [e, I, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (n0 x), Real.sq_sqrt (n0 y)]
    rw [div_eq_mul_inv _ (n x * n y), mul_inv]; ring
  have total : ∑ x, ‖onVec B (vec (e x))‖ ^ 2 = ∑ x, ∑ y, (m x y - n y * n x / F) ^ 2 / (n x * n y) := by
    refine sum_congr rfl fun x _ => ?_
    have eL : e x ∈ locals S := Submodule.smul_mem _ _ (wearing_local x)
    have sz := size (e x)
    simp only [pow_two] at sz
    rw [onVec_vec, norm_vec, sz, expand _ (Tloc _ eL) (range _)]
    exact sum_congr rfl fun y _ => entry x y
  have ncard : ∑ x, n x = F := by
    simp only [n, ← sum_wearing (a₀ := a₀)]
    rw [sum_comm]
    simp [wearing_one, F, Fintype.card_perm]
  have m_zero : ∀ x y, n x = 0 ∨ n y = 0 → m x y = 0 := by
    intro x y h
    have f := form x y
    have z : ∑ σ, wearing u S a₀ y σ * T (wearing u S a₀ x) σ = 0 := by
      rcases h with h | h <;> rw [wearing_zero (Nat.cast_eq_zero.mp h)] <;> simp
    rw [z] at f
    rcases h with h | h <;> simp only [n] at h <;> rw [h] at f <;> simp at f <;> exact f.symm
  have msum : ∑ x, ∑ y, m x y = F := by
    have : ∀ x y, m x y = (∑ σ, I y σ * T (I x) σ) + n y * n x / F := fun x y => by
      simp only [I, n, F]; rw [form]; ring
    simp only [this, sum_add_distrib]
    have all : ∑ x, T (I x) = 0 := by
      rw [← map_sum, ← const]
      exact congrArg T (funext fun σ => by rw [Finset.sum_apply]; exact wearing_one σ)
    have z : ∑ x, ∑ y, ∑ σ, I y σ * T (I x) σ = 0 := by
      have : ∀ x, ∑ y, ∑ σ, I y σ * T (I x) σ = ∑ σ, T (I x) σ := fun x => by
        rw [sum_comm]
        exact sum_congr rfl fun σ _ => by rw [← sum_mul]; simp only [I, wearing_one, one_mul]
      rw [sum_congr rfl fun x _ => this x, sum_comm]
      refine sum_eq_zero fun σ _ => ?_
      rw [← Finset.sum_apply, all]; rfl
    rw [z, zero_add]
    simp only [← sum_div, ← sum_mul, ← mul_sum, ncard]
    field_simp
  rw [total]
  have split : ∀ x y, (m x y - n y * n x / F) ^ 2 / (n x * n y) =
      m x y ^ 2 / (n x * n y) - 2 * m x y / F + n x * n y / F ^ 2 := by
    intro x y
    by_cases hx : n x = 0
    · simp [hx, m_zero x y (.inl hx)]
    by_cases hy : n y = 0
    · simp [hy, m_zero x y (.inr hy)]
    field_simp
    ring
  simp only [split, sum_add_distrib, sum_sub_distrib]
  have s2 : ∑ x, ∑ y, 2 * m x y / F = 2 := by
    simp only [← sum_div, ← mul_sum, msum]; field_simp
  have s3 : ∑ x, ∑ y, n x * n y / F ^ 2 = 1 := by
    simp only [← sum_div, ← mul_sum, ncard, ← sum_mul]; field_simp
  rw [s2, s3]
  linarith

/-- Decks whose cards `S` have the colours `x` before the route `κ` and `y` behind it. -/
def wearsBoth (u : Fin N → C) (S : Finset (Fin N)) (a₀ : C) (κ : Perm (Fin N)) (x y : S → C) : ℕ :=
  #(univ.filter fun σ => Wears u S (paint S a₀ x) (κ * σ) ∧ Wears u S (paint S a₀ y) σ)

omit [Fintype C] in
lemma sum_wearing_both {u : Fin N → C} {S : Finset (Fin N)} {a₀ : C} (κ : Perm (Fin N)) (x y : S → C) :
    ∑ σ, wearing u S a₀ y σ * wearing u S a₀ x (κ * σ) = wearsBoth u S a₀ κ x y := by
  simp only [wearing, wearsBoth, ← ite_and, mul_ite, mul_one, mul_zero, sum_boole]

/-- **The trace of one round.**  `B` is a round minus the uniform one: it sends every statistic
to one of colours, and between statistics of colours it is the route `κ` alone. -/
theorem trace_colours {B : Module.End ℝ (Perm (Fin N) → ℝ)} (hB : Fair B) {u : Fin N → C}
    (range : ∀ f, Coloured u (B f)) {κ : Perm (Fin N)}
    (form : ∀ f g, Coloured u f → Coloured u g →
      ∑ σ, g σ * B f σ = ∑ σ, g σ * f (κ * σ) - (∑ σ, g σ) * (∑ σ, f σ) / N.factorial)
    (S : Finset (Fin N)) (a₀ : C) {T : ℝ}
    (hT : ∑ x : S → C, ∑ y : S → C,
      (#(univ.filter fun σ => Wears u S (paint S a₀ x) (κ * σ) ∧ Wears u S (paint S a₀ y) σ) : ℝ) ^ 2 /
        (wears u S (paint S a₀ x) * wears u S (paint S a₀ y)) ≤ T) :
    TraceLe B S (T - 1) := by
  refine trace_by hB (fun _ => rfl) hB.rename hB.const range (fun a a0 f hf π hπ σ => ?_) S a₀
    (m := fun x y => wearsBoth u S a₀ κ x y) (fun x y => ?_) hT
  · have ev := Module.End.mem_eigenspace_iff.mp hf
    have : f = a⁻¹ • B f := by rw [ev, smul_smul, inv_mul_cancel₀ a0, one_smul]
    rw [this, Pi.smul_apply, Pi.smul_apply, range f π hπ]
  · rw [form _ _ (wearing_coloured x) (wearing_coloured y), sum_wearing_both, sum_wearing, sum_wearing]

end Shufflemath.HumanTime
