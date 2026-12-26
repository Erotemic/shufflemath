module

public import Shufflemath.FiniteDeck.LabelFiberCount
public import Shufflemath.FiniteDeck.ExactTV
public meta import Shufflemath.FiniteDeck.ExactTV
public import Shufflemath.FiniteDeck.BinaryStableSort
public import Shufflemath.FiniteDeck.Redistribution
public import Shufflemath.BernoulliLaplace
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Fintype.Powerset
public import Shufflemath.BernoulliLaplaceFiber
public import Mathlib.Data.List.GetD

-- Only what the results use; the full file is `Earlier/FiniteDeck/EulerianBridge.lean`.

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# The semantic descent count, the triangular inversion, and the exact TV (E.3 / E.4)

Executable Eulerian counts (`eulerianCounts` in `FiniteDeck/ExactTV.lean`)
are connected here to the semantic descent fiber count — the number of
permutations of `Fin n` with exactly `d` adjacent descents — via the
shifted-subset label-fiber count (E.2, `LabelFiberCount.lean`).

* `descentMask n p i = 1` iff `i + 1 < n` and `p i > p (i + 1)` — the descent
  mask of a stable-sort-orientation permutation.
* `descentCount n p = totalIncreases n (descentMask n p)` — the number of
  adjacent descents.
* The fiber map `ℓ ↦ ⟨fun i => ℓ.val (p i), admissibility⟩` is a bijection
  between the fiber `{ℓ // (rankEquiv n a hn ℓ).symm = p}` and the
  admissible label sequences with mask `descentMask n p` — the E.1 sorted-key
  characterization (`rankEquiv_symm_iff_sorted`).
* `card {ℓ // (rankEquiv n a hn ℓ).symm = p} = Nat.choose (a + n - 1 - descentCount n p) n`
  — the exact Bayer-Diaconis fiber count (E.2 + the bijection).
* Summing over all permutations (`a^n` total labels) and grouping by descent
  count: `a^n = ∑ j, E_sem(n,j) * Nat.choose (a + n - 1 - j) n` (the E.3
  triangular inversion).
* The executable prefix recursion computes exactly the semantic counts:
  `countDesc n d = semanticDescentCount n d` for `n ≥ 1` (the E.3 bridge
  between the executable Worpitzky-style recurrence and the semantic
  permutation counts; the `n = 0` singleton case is verified separately by the
  executable theorems in `ExactTV.lean`).

* E.4 exact-TV bridge: the exact Bayer–Diaconis mass formula
  `mass (gsrPermutationLaw n a ha hn) σ = choose (a + n - 1 - descentCount n σ.symm) n / a^n`,
  pulled through the inversion `pullLaw = (gsrPermutationLaw).map (fun p => p.symm)`
  (`mass (pullLaw n a ha hn) p = choose (a + n - 1 - descentCount n p) n / a^n`),
  and the closed exact-TV identity
  `Dist.tv (pullLaw n a ha hn) (uniformDist (Equiv.Perm (Fin n))) =
    (∑ d ∈ range n, E_sem(n,d) * |n! * labelFiberNum n a d - a^n|) / (2 * n! * a^n)` —
  the exact-TV scalar formula of the E.4 layer equals the law-level `Dist.tv`
  (`localTV_eq_tv_pullLaw`).

No `native_decide` over the permutation space: only scalar exact arithmetic.
-/

/-! ## The descent statistic -/

/-- The descent mask for a permutation: `e(i) = 1` iff `i + 1 < n` and the
permutation descends at adjacent position `i` (`p i > p (i + 1)`, i.e. the card
at position `i` is larger than the card at position `i + 1` in the
stable-sort orientation). -/
def descentMask (n : Nat) (p : Equiv.Perm (Fin n)) : Nat → Nat :=
  fun i =>
    if h : i + 1 < n then
      if (p ⟨i, by omega⟩).val > (p ⟨i + 1, by omega⟩).val then 1 else 0
    else 0

/-- The descent count of a permutation — the number of adjacent descents. -/
noncomputable def descentCount (n : Nat) (p : Equiv.Perm (Fin n)) : Nat :=
  totalIncreases n (descentMask n p)

theorem descentMask_le_one (n : Nat) (p : Equiv.Perm (Fin n)) (i : Nat) :
    descentMask n p i ≤ 1 := by
  unfold descentMask
  split_ifs <;> simp

theorem descentMask_eq_one_of (n : Nat) (p : Equiv.Perm (Fin n)) (h : i + 1 < n)
    (hdesc : (p ⟨i, by omega⟩).val > (p ⟨i + 1, by omega⟩).val) :
    descentMask n p i = 1 := by
  unfold descentMask
  split_ifs <;> simp

theorem descentMask_eq_zero_of (n : Nat) (p : Equiv.Perm (Fin n)) (h : i + 1 < n)
    (hnc : ¬(p ⟨i, by omega⟩).val > (p ⟨i + 1, by omega⟩).val) :
    descentMask n p i = 0 := by
  unfold descentMask
  split_ifs <;> simp

theorem descentCount_le (n : Nat) (p : Equiv.Perm (Fin n)) :
    descentCount n p ≤ n - 1 := by
  unfold descentCount
  exact prefixIncreases_le (descentMask n p) (fun j => descentMask_le_one n p j) (n - 1)

theorem descentCount_lt (n : Nat) (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    descentCount n p < n := by
  have h := descentCount_le n p
  omega

/-! ## Semantic descent fiber count -/

/-- The semantic descent fiber count: the number of permutations of `Fin n`
with exactly `d` adjacent descents. -/
noncomputable def semanticDescentCount (n : Nat) (d : Nat) : Nat :=
  Fintype.card {p : Equiv.Perm (Fin n) // descentCount n p = d}

/-- The descent-count map into `Fin n` (valid since the count is `< n`). -/
noncomputable def descentCountF (n : Nat) (hn : 0 < n) (p : Equiv.Perm (Fin n)) : Fin n :=
  ⟨descentCount n p, descentCount_lt n hn p⟩

/-! ## The fiber bijection -/

/-- The bijection between the fiber `{ℓ // (rankEquiv n a hn ℓ).symm = p}` and
the admissible label sequences with mask `descentMask n p`. This is the exact
E.2/E.3 bridge between the stable-sort law's fiber and the shifted-subset
count. -/
noncomputable def fiberEquivAdmissibleSeq (n a : Nat) (hn : 0 < n)
    (p : Equiv.Perm (Fin n)) :
    {ℓ : Fin n → Fin a // (rankEquiv n a hn ℓ).symm = p} ≃
      AdmissibleSeq n a (descentMask n p) :=
  { toFun := fun ℓ =>
        ⟨fun i => ℓ.val (p i),
          ((rankEquiv_symm_iff_sorted n a hn ℓ.val p).mp ℓ.2).1,
          fun i hi hi1 => by
            have hk := (rankEquiv_symm_iff_sorted n a hn ℓ.val p).mp ℓ.2
            by_cases hd : (p ⟨i, hi⟩).val > (p ⟨i + 1, hi1⟩).val
            · have hlt := hk.2 ⟨i, hi⟩ ⟨i + 1, hi1⟩ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.val_mk]) hd
              have hmask : descentMask n p i = 1 := descentMask_eq_one_of n p hi1 hd
              rw [hmask]
              exact Nat.succ_le_of_lt hlt
            · have hwk := hk.1
              have hmask : descentMask n p i = 0 := descentMask_eq_zero_of n p hi1 hd
              rw [hmask]
              exact hwk ⟨i, hi⟩ ⟨i + 1, hi1⟩ (by simp only [Fin.lt_def]; omega)⟩
    invFun := fun b =>
        ⟨fun x => b.val (p.symm x),
          (rankEquiv_symm_iff_sorted n a hn (fun x => b.val (p.symm x)) p).mpr
            ⟨fun i j hij => by
                simp only [Equiv.symm_apply_apply]
                exact b.2.1 i j hij,
              fun i j hij hji hdesc => by
                have hi : i.val < n := i.2
                have hi1 : i.val + 1 < n := by omega
                have heq_i : (i : Fin n) = ⟨i.val, hi⟩ := by apply Fin.ext; rfl
                have heq_j : (j : Fin n) = ⟨i.val + 1, hi1⟩ := by
                  apply Fin.ext
                  omega
                have hdesc' : (p ⟨i.val, hi⟩).val > (p ⟨i.val + 1, hi1⟩).val := by
                  rw [heq_i, heq_j] at hdesc
                  exact hdesc
                have hmask : descentMask n p i.val = 1 := descentMask_eq_one_of n p hi1 hdesc'
                have hreq : (b.val ⟨i.val + 1, hi1⟩).val ≥ (b.val ⟨i.val, hi⟩).val + descentMask n p i.val :=
                  b.2.2 i.val hi hi1
                rw [hmask] at hreq
                have h4 : (b.val ⟨i.val, hi⟩).val = (b.val i).val := by rw [← heq_i]
                have h5 : (b.val ⟨i.val + 1, hi1⟩).val = (b.val j).val := by rw [← heq_j]
                rw [h4, h5] at hreq
                simp only [Equiv.symm_apply_apply]
                exact hreq⟩⟩
    left_inv := fun ℓ => by
      apply Subtype.ext
      funext x
      show ℓ.val (p (p.symm x)) = ℓ.val x
      rw [Equiv.apply_symm_apply]
    right_inv := fun b => by
      apply Subtype.ext
      funext i
      show b.val (p.symm (p i)) = b.val i
      rw [Equiv.symm_apply_apply] }

theorem fiber_card_eq_admissibleSeq (n a : Nat) (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    Fintype.card {ℓ : Fin n → Fin a // (rankEquiv n a hn ℓ).symm = p} =
      Fintype.card (AdmissibleSeq n a (descentMask n p)) :=
  Fintype.card_congr (fiberEquivAdmissibleSeq n a hn p)

/-- The exact Bayer-Diaconis fiber count: the number of label sequences whose
stable-sort puts permutation `p` in the pullback orientation equals
`choose (a + n - 1 - d) n` where `d = descentCount n p`. -/
theorem fiber_count_eq_choose (n a : Nat) (hn : 0 < n) (ha : 0 < a) (p : Equiv.Perm (Fin n)) :
    Fintype.card {ℓ : Fin n → Fin a // (rankEquiv n a hn ℓ).symm = p} =
      Nat.choose (a + n - 1 - descentCount n p) n := by
  rw [fiber_card_eq_admissibleSeq n a hn p]
  rw [card_admissible_seq n a hn ha (descentMask n p) (fun j => descentMask_le_one n p j)]
  rfl

/-! ## Finite-observation grouping and the semantic identity -/

theorem sum_fiber_constant {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (g : Y → Nat) :
    ∑ x : X, g (f x) = ∑ y : Y, Fintype.card {x : X // f x = y} * g y := by
  classical
  have h : ∑ x : X, g (f x) = ∑ s : Σ y : Y, {x : X // f x = y}, g s.1 := by
    let e : X ≃ Σ y : Y, {x : X // f x = y} :=
      { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
        invFun := fun z => z.2.val
        left_inv := fun x => rfl
        right_inv := fun ⟨y, x, hx⟩ => by subst y; rfl }
    exact Fintype.sum_equiv e (fun x => g (f x)) (fun s => g s.1) (fun x => rfl)
  rw [h, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro y _
  simp [Finset.sum_const, smul_eq_mul]

/-- The Bayer-Diaconis identity: `a^n = ∑ j, E_sem(n,j) * choose (a + n - 1 - j) n`. -/
theorem total_labels_eq_sum_fiber {n a : Nat} (ha : 0 < a) (hn : 0 < n) :
    a ^ n = ∑ j : Fin n, semanticDescentCount n j.val * Nat.choose (a + n - 1 - j.val) n := by
  classical
  have h1 : Fintype.card (Fin n → Fin a) = a ^ n := by
    simp [Fintype.card_fun]
  have h2 : Fintype.card (Fin n → Fin a) = ∑ p : Equiv.Perm (Fin n),
      Fintype.card {ℓ : Fin n → Fin a // (rankEquiv n a hn ℓ).symm = p} :=
    card_as_fiber_sum (fun ℓ => (rankEquiv n a hn ℓ).symm)
  have h3 : ∑ p : Equiv.Perm (Fin n),
      Fintype.card {ℓ : Fin n → Fin a // (rankEquiv n a hn ℓ).symm = p} =
      ∑ p : Equiv.Perm (Fin n), Nat.choose (a + n - 1 - descentCount n p) n :=
    Finset.sum_congr rfl (fun p _ => fiber_count_eq_choose n a hn ha p)
  have h4 : ∑ p : Equiv.Perm (Fin n), Nat.choose (a + n - 1 - descentCount n p) n =
      ∑ j : Fin n, semanticDescentCount n j.val * Nat.choose (a + n - 1 - j.val) n := by
    classical
    have key := sum_fiber_constant (descentCountF n hn) (fun j => Nat.choose (a + n - 1 - j.val) n)
    rw [show (fun x : Equiv.Perm (Fin n) => Nat.choose (a + n - 1 - ↑(descentCountF n hn x)) n) =
        (fun p : Equiv.Perm (Fin n) => Nat.choose (a + n - 1 - descentCount n p) n) from rfl] at key
    rw [key]
    apply Finset.sum_congr rfl
    intro j _
    have hsub : {p : Equiv.Perm (Fin n) // descentCountF n hn p = j} ≃
        {p : Equiv.Perm (Fin n) // descentCount n p = j.val} :=
      { toFun := fun x => ⟨x.val, Fin.ext_iff.mp x.2⟩
        invFun := fun x => ⟨x.val, Fin.ext_iff.mpr x.2⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    rw [Fintype.card_congr hsub]
    rfl
  rw [← h4, ← h3, ← h2, ← h1]

/-! ## E.3 bridge — the executable Eulerian count agrees with the semantic count

The triangular system inverted by `total_labels_eq_sum_fiber` is exactly the
system the executable `eulerianPrefix` recursion solves by forward
substitution.  The induction below pushes the semantic invariant through the
recursion: for every `t ≤ n` and `j < t`, `(eulerianPrefix n t).getD j 0` is
the semantic descent count `semanticDescentCount n j`.  Combined with the
length invariant, this gives the exact agreement `countDesc n d =
semanticDescentCount n d` — the certified bridge between the executable
Worpitzky-style recurrence and the semantic permutation counts, with no
`native_decide` over the permutation space. -/

/-- The semantic triangular identity in range form: with `a = t + 1`, the
sum over `Fin n` rewrites to the sum over `Finset.range n`. -/
theorem range_sum_of_fin_sum (n a : Nat) (ha : 0 < a) (hn : 0 < n) :
    a ^ n = ∑ j ∈ Finset.range n, semanticDescentCount n j * Nat.choose (a + n - 1 - j) n := by
  rw [total_labels_eq_sum_fiber ha hn]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < n := by simp [Finset.mem_range] at hj; exact hj
  split_ifs
  rfl

/-- The semantic invariant of the executable prefix recursion. -/
theorem eulerianPrefix_aux (n : Nat) (hn : 0 < n) :
    ∀ t : Nat, t ≤ n → ∀ j : Nat, j < t → (eulerianPrefix n t).getD j 0 = semanticDescentCount n j := by
  intro t
  induction t with
  | zero =>
    intro ht j hj
    exact absurd hj (Nat.not_lt_zero j)
  | succ s ih =>
    intro ht j hj
    unfold eulerianPrefix
    have hlen : (eulerianPrefix n s).length = s := eulerianPrefix_length n s
    by_cases hjlt : j < s
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hjlt)]
      exact ih (by omega : s ≤ n) j hjlt
    · have hj_eq : j = s := by omega
      subst hj_eq
      rw [List.getD_append_right _ _ _ _ (by rw [hlen])]
      rw [hlen, Nat.sub_self, List.getD_cons_zero]
      have hIH : ∀ i < j, (eulerianPrefix n j).getD i 0 = semanticDescentCount n i :=
        ih (by omega : j ≤ n)
      have hsum : ∑ x ∈ Finset.range j, (eulerianPrefix n j).getD x 0 * Nat.choose (n + j - x) n =
          ∑ x ∈ Finset.range j, semanticDescentCount n x * Nat.choose (j + n - x) n := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hIH x (by simp [Finset.mem_range] at hx; exact hx)]
        rw [show n + j - x = j + n - x from by omega]
      have hident : (j + 1)^n = ∑ x ∈ Finset.range n, semanticDescentCount n x * Nat.choose (j + n - x) n :=
        (range_sum_of_fin_sum n (j + 1) (by omega) hn).trans
          (Finset.sum_congr rfl fun x _ =>
            by rw [show (j + 1) + n - 1 - x = j + n - x from by omega])
      have hsplit := Finset.sum_subset
        (f := fun x => semanticDescentCount n x * Nat.choose (j + n - x) n)
        (s₁ := Finset.range (j + 1)) (s₂ := Finset.range n)
        (by simp [Finset.mem_range]; omega)
        (fun x hx hxnot => by
          have hxge : j + 1 ≤ x := by simp [Finset.mem_range] at hxnot; omega
          have hchoose : Nat.choose (j + n - x) n = 0 :=
            Nat.choose_eq_zero_of_lt (by omega : j + n - x < n)
          rw [hchoose]
          simp)
      rw [hsplit.symm] at hident
      rw [Finset.sum_range_succ] at hident
      have hjj : j + n - j = n := by omega
      have hself : Nat.choose (j + n - j) n = 1 := by
        rw [hjj]
        exact Nat.choose_self n
      rw [hself, mul_one] at hident
      rw [hsum]
      omega

/-- **E.3 bridge**: the executable Eulerian count equals the semantic count. -/
theorem countDesc_eq_semanticDescentCount (n : Nat) (hn : 0 < n) (d : Nat) :
    countDesc n d = semanticDescentCount n d := by
  have hmax : max 1 n = n := by omega
  unfold countDesc
  rw [eulerianCounts, hmax]
  by_cases hd : d < n
  · exact eulerianPrefix_aux n hn n (by omega) d hd
  · have h1 : (eulerianPrefix n n).getD d 0 = 0 := by
      have hlen : (eulerianPrefix n n).length = n := eulerianPrefix_length n n
      have h : (eulerianPrefix n n).length ≤ d := by omega
      exact List.getD_eq_default (eulerianPrefix n n) 0 h
    have h2 : semanticDescentCount n d = 0 := by
      unfold semanticDescentCount
      apply Fintype.card_eq_zero_iff.mpr
      refine ⟨fun x => ?_⟩
      have h3 : descentCount n x.val = d := x.2
      have h4 := descentCount_le n x.val
      omega
    rw [h1, h2]

/-! ## E.4 bridge — the exact Bayer–Diaconis mass of the permutation law and the exact TV

The E.4 layer: the exact-TV / exact-mass identity with `Dist.tv` over the
pullback (stable-sort) law. The executable scalar bridge (`localTVNum`/
`localTVDen` in `ExactTV.lean`) is tied to the law-level `Dist.tv` exactly:
the mass of the GSR rank law at a permutation is the exact Bayer–Diaconis fiber
mass, pulled through the inversion into the pullback orientation, and the TV
of the pullback law to the uniform law is the closed scalar expression of the
E.4 formula.

* `gsrPermutationLaw_mass_eq_fiber` — the mass of the rank law at `σ` is the
  fiber-count divided by the total label space (`a^n`).
* `gsrPermutationLaw_mass` — the exact choose-form mass of the rank law.
* `pullLaw_mass` — the exact choose-form mass of the pullback law.
* `tv_pullLaw_uniform` / `tv_pullLaw_uniform_range` — the semantic exact-TV
  identity, in `Fin n` and `Finset.range` forms.
* `localTV_eq_tv_pullLaw` — the E.4 bridge proper: the executable scalar
  TV equals the law-level TV.

No `native_decide` over the permutation space: only scalar exact arithmetic.
-/

theorem sum_fiber_constant_rat {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (g : Y → Rat) :
    ∑ x : X, g (f x) = ∑ y : Y, (Fintype.card {x : X // f x = y} : Rat) * g y := by
  classical
  have h : ∑ x : X, g (f x) = ∑ s : Σ y : Y, {x : X // f x = y}, g s.1 := by
    let e : X ≃ Σ y : Y, {x : X // f x = y} :=
      { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
        invFun := fun z => z.2.val
        left_inv := fun x => rfl
        right_inv := fun ⟨y, x, hx⟩ => by subst y; rfl }
    exact Fintype.sum_equiv e (fun x => g (f x)) (fun s => g s.1) (fun x => rfl)
  rw [h, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro y _
  simp [Finset.sum_const]

/-- mass of the GSR rank law at σ, as a fiber count over the total label space. -/
theorem gsrPermutationLaw_mass_eq_fiber (n a : Nat) (ha : 0 < a) (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    Dist.mass (PermutationLaw.gsrPermutationLaw n a ha hn) σ =
      (Fintype.card {ℓ : Fin n → Fin a // rankEquiv n a hn ℓ = σ} : Rat) / (a ^ n) := by
  unfold PermutationLaw.gsrPermutationLaw
  rw [Dist.map_mass_eq_univ_fiber]
  have hmass : ∀ ℓ : Fin n → Fin a, Dist.mass (GSR.uniformLabels n a ha) ℓ = (a ^ n : Rat)⁻¹ := by
    intro ℓ
    simp [GSR.uniformLabels, GSR.mass_uniformDist]
  simp only [hmass]
  rw [← Finset.sum_filter, Finset.sum_const]
  simp [Fintype.card_subtype]
  field_simp

/-- The exact choose-form mass of the rank law. -/
theorem gsrPermutationLaw_mass (n a : Nat) (ha : 0 < a) (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    Dist.mass (PermutationLaw.gsrPermutationLaw n a ha hn) σ =
      (Nat.choose (a + n - 1 - descentCount n σ.symm) n : Rat) / (a ^ n) := by
  rw [gsrPermutationLaw_mass_eq_fiber n a ha hn σ]
  have h2 : Fintype.card {ℓ : Fin n → Fin a // rankEquiv n a hn ℓ = σ} =
      Fintype.card {ℓ : Fin n → Fin a // (rankEquiv n a hn ℓ).symm = σ.symm} := by
    apply Fintype.card_congr
    exact {
      toFun := fun ℓ => ⟨ℓ.1, congrArg (fun e => e.symm) ℓ.2⟩
      invFun := fun ℓ => ⟨ℓ.1, by
        have h := congrArg (fun e => e.symm) ℓ.2
        rwa [Equiv.symm_symm, Equiv.symm_symm] at h⟩
      left_inv := fun ℓ => Subtype.ext rfl
      right_inv := fun ℓ => Subtype.ext rfl }
  rw [h2, fiber_count_eq_choose n a hn ha σ.symm]

/-- The exact choose-form mass of the pullback (stable-sort) law — the E.0 / E.4
main target. -/
theorem pullLaw_mass (n a : Nat) (ha : 0 < a) (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    Dist.mass (BinaryStableSort.pullLaw n a ha hn) p =
      (Nat.choose (a + n - 1 - descentCount n p) n : Rat) / (a ^ n) := by
  unfold BinaryStableSort.pullLaw
  rw [Dist.map_mass_eq_univ_fiber]
  have hsing : (∑ x : Equiv.Perm (Fin n), if x.symm = p then Dist.mass (PermutationLaw.gsrPermutationLaw n a ha hn) x else 0) =
      Dist.mass (PermutationLaw.gsrPermutationLaw n a ha hn) p.symm := by
    rw [Finset.sum_eq_single_of_mem p.symm (Finset.mem_univ p.symm) (fun b _ hb => by
      by_cases h : b.symm = p
      · exfalso
        have h1 := congrArg (fun e => e.symm) h
        rw [Equiv.symm_symm] at h1
        exact hb h1
      · simp [h])]
    simp
  rw [hsing, gsrPermutationLaw_mass n a ha hn p.symm]
  simp [Equiv.symm_symm]
/-- The semantic exact-TV identity. -/
theorem tv_pullLaw_uniform (n a : Nat) (ha : 0 < a) (hn : 0 < n) :
    Dist.tv (BinaryStableSort.pullLaw n a ha hn) (GSR.uniformDist (Equiv.Perm (Fin n))) =
      (∑ j : Fin n, (semanticDescentCount n j.val : Rat) * |(n.factorial : Rat) * (Nat.choose (a + n - 1 - j.val) n : Rat) - (a ^ n : Rat)|) /
        (2 * (n.factorial : Rat) * (a ^ n : Rat)) := by
  have hmtp : ∀ p : Equiv.Perm (Fin n), Dist.mass (BinaryStableSort.pullLaw n a ha hn) p =
      (Nat.choose (a + n - 1 - descentCount n p) n : Rat) / (a ^ n) := by
    intro p; exact pullLaw_mass n a ha hn p
  have hmup : ∀ p : Equiv.Perm (Fin n), Dist.mass (GSR.uniformDist (Equiv.Perm (Fin n))) p = (n.factorial : Rat)⁻¹ := by
    intro p
    rw [GSR.mass_uniformDist]
    have hcard : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by simp [Fintype.card_perm]
    rw [hcard]
  have habs : ∀ d : Nat, |(Nat.choose (a + n - 1 - d) n : Rat) / (a ^ n) - (n.factorial : Rat)⁻¹| =
      |(n.factorial : Rat) * (Nat.choose (a + n - 1 - d) n : Rat) - (a ^ n : Rat)| / ((n.factorial : Rat) * (a ^ n : Rat)) := by
    intro d
    have hnum : (Nat.choose (a + n - 1 - d) n : Rat) / (a ^ n) - (n.factorial : Rat)⁻¹ =
        ((n.factorial : Rat) * (Nat.choose (a + n - 1 - d) n : Rat) - (a ^ n : Rat)) / ((n.factorial : Rat) * (a ^ n : Rat)) := by
      field_simp
    rw [hnum, abs_div, abs_of_pos (by positivity : (0 : Rat) < (n.factorial : Rat) * (a ^ n : Rat))]
  have hgroup : ∑ p : Equiv.Perm (Fin n),
      |(n.factorial : Rat) * (Nat.choose (a + n - 1 - descentCount n p) n : Rat) - (a ^ n : Rat)| =
      ∑ j : Fin n, (semanticDescentCount n j.val : Rat) * |(n.factorial : Rat) * (Nat.choose (a + n - 1 - j.val) n : Rat) - (a ^ n : Rat)| := by
    classical
    have key := sum_fiber_constant_rat (descentCountF n hn)
      (fun j => |(n.factorial : Rat) * (Nat.choose (a + n - 1 - j.val) n : Rat) - (a ^ n : Rat)|)
    rw [show (fun x : Equiv.Perm (Fin n) => |(n.factorial : Rat) * (Nat.choose (a + n - 1 - ↑(descentCountF n hn x)) n : Rat) - (a ^ n : Rat)|) =
        (fun p : Equiv.Perm (Fin n) => |(n.factorial : Rat) * (Nat.choose (a + n - 1 - descentCount n p) n : Rat) - (a ^ n : Rat)|) from rfl] at key
    rw [key]
    apply Finset.sum_congr rfl
    intro j _
    symm
    have hsub : {p : Equiv.Perm (Fin n) // descentCountF n hn p = j} ≃
        {p : Equiv.Perm (Fin n) // descentCount n p = j.val} :=
      { toFun := fun x => ⟨x.val, Fin.ext_iff.mp x.2⟩
        invFun := fun x => ⟨x.val, Fin.ext_iff.mpr x.2⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    rw [Fintype.card_congr hsub]
    simp [semanticDescentCount]
  unfold Dist.tv vectorTV
  simp only [hmtp, hmup]
  -- step 1: rewrite each abs
  have hsimp : ∑ p : Equiv.Perm (Fin n),
      |(Nat.choose (a + n - 1 - descentCount n p) n : Rat) / (a ^ n) - (n.factorial : Rat)⁻¹| =
      ∑ p : Equiv.Perm (Fin n),
        |(n.factorial : Rat) * (Nat.choose (a + n - 1 - descentCount n p) n : Rat) - (a ^ n : Rat)| / ((n.factorial : Rat) * (a ^ n : Rat)) := by
    apply Finset.sum_congr rfl
    intro p _
    exact habs (descentCount n p)
  rw [hsimp]
  -- step 2: pull the constant 1/(F*A) out of the sum
  rw [← Finset.sum_div]
  -- step 3: group the inner sum
  rw [hgroup]
  -- step 4: assemble
  field_simp

/-- Abs diff as a Rat. -/
theorem absDiff_eq_abs_cast (x y : Nat) : (absDiff x y : Rat) = |(x : Rat) - y| := by
  unfold absDiff
  by_cases h : x ≤ y
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h]
    have hle : (x : Rat) ≤ y := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith [hle] : (x : Rat) - y ≤ 0)]
    ring
  · have hyx : y ≤ x := by omega
    rw [max_eq_left hyx, min_eq_right hyx, Nat.cast_sub hyx]
    have hle : (y : Rat) ≤ x := by exact_mod_cast hyx
    rw [abs_of_nonneg (by linarith [hle] : (x : Rat) - y ≥ 0)]

/-- For n ≥ 1, the localTVNum sum runs over `Finset.range n`. -/
theorem localTVNum_range (n a : Nat) (hn : 0 < n) :
    localTVNum n a = ∑ d ∈ Finset.range n, (eulerianCounts n).getD d 0 * absDiff (n.factorial * labelFiberNum n a d) (a ^ n) := by
  unfold localTVNum
  rw [show (max 1 n : Nat) = n from Nat.max_eq_right hn]

/-- The Range form of the semantic exact-TV identity. -/
theorem tv_pullLaw_uniform_range (n a : Nat) (ha : 0 < a) (hn : 0 < n) :
    Dist.tv (BinaryStableSort.pullLaw n a ha hn) (GSR.uniformDist (Equiv.Perm (Fin n))) =
      (∑ d ∈ Finset.range n, (semanticDescentCount n d : Rat) * |(n.factorial : Rat) * (Nat.choose (a + n - 1 - d) n : Rat) - (a ^ n : Rat)|) /
        (2 * (n.factorial : Rat) * (a ^ n : Rat)) := by
  have h := tv_pullLaw_uniform n a ha hn
  rw [show (∑ j : Fin n, (semanticDescentCount n j.val : Rat) * |(n.factorial : Rat) * (Nat.choose (a + n - 1 - j.val) n : Rat) - (a ^ n : Rat)|) =
      ∑ d ∈ Finset.range n, (semanticDescentCount n d : Rat) * |(n.factorial : Rat) * (Nat.choose (a + n - 1 - d) n : Rat) - (a ^ n : Rat)| from
      (Finset.sum_range (f := fun d => (semanticDescentCount n d : Rat) * |(n.factorial : Rat) * (Nat.choose (a + n - 1 - d) n : Rat) - (a ^ n : Rat)|)).symm] at h
  exact h

/-- The semantic exact-TV identity for the GSR rank law itself (the law whose
inversion-pushforward is `pullLaw`; both have the same descent-class mass
multiset, and `pullLaw_mass`/`gsrPermutationLaw_mass` differ only by the
`σ ↦ σ.symm` reindexing of `descentCount`). -/
theorem tv_gsrPermutationLaw_uniform (n a : Nat) (ha : 0 < a) (hn : 0 < n) :
    Dist.tv (PermutationLaw.gsrPermutationLaw n a ha hn) (GSR.uniformDist (Equiv.Perm (Fin n))) =
      (∑ j : Fin n, (semanticDescentCount n j.val : Rat) * |(n.factorial : Rat) * (Nat.choose (a + n - 1 - j.val) n : Rat) - (a ^ n : Rat)|) /
        (2 * (n.factorial : Rat) * (a ^ n : Rat)) := by
  have hmtp : ∀ p : Equiv.Perm (Fin n), Dist.mass (PermutationLaw.gsrPermutationLaw n a ha hn) p =
      (Nat.choose (a + n - 1 - descentCount n p.symm) n : Rat) / (a ^ n) := by
    intro p; exact gsrPermutationLaw_mass n a ha hn p
  have hmup : ∀ p : Equiv.Perm (Fin n), Dist.mass (GSR.uniformDist (Equiv.Perm (Fin n))) p = (n.factorial : Rat)⁻¹ := by
    intro p
    rw [GSR.mass_uniformDist]
    have hcard : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by simp [Fintype.card_perm]
    rw [hcard]
  have habs : ∀ d : Nat, |(Nat.choose (a + n - 1 - d) n : Rat) / (a ^ n) - (n.factorial : Rat)⁻¹| =
      |(n.factorial : Rat) * (Nat.choose (a + n - 1 - d) n : Rat) - (a ^ n : Rat)| / ((n.factorial : Rat) * (a ^ n : Rat)) := by
    intro d
    have hnum : (Nat.choose (a + n - 1 - d) n : Rat) / (a ^ n) - (n.factorial : Rat)⁻¹ =
        ((n.factorial : Rat) * (Nat.choose (a + n - 1 - d) n : Rat) - (a ^ n : Rat)) / ((n.factorial : Rat) * (a ^ n : Rat)) := by
      field_simp
    rw [hnum, abs_div, abs_of_pos (by positivity : (0 : Rat) < (n.factorial : Rat) * (a ^ n : Rat))]
  have hgroup : ∑ p : Equiv.Perm (Fin n),
      |(n.factorial : Rat) * (Nat.choose (a + n - 1 - descentCount n p.symm) n : Rat) - (a ^ n : Rat)| =
      ∑ j : Fin n, (semanticDescentCount n j.val : Rat) * |(n.factorial : Rat) * (Nat.choose (a + n - 1 - j.val) n : Rat) - (a ^ n : Rat)| := by
    classical
    have key := sum_fiber_constant_rat (fun σ : Equiv.Perm (Fin n) => descentCountF n hn σ.symm)
      (fun j : Fin n => |(n.factorial : Rat) * (Nat.choose (a + n - 1 - j.val) n : Rat) - (a ^ n : Rat)|)
    rw [show (fun σ : Equiv.Perm (Fin n) => |(n.factorial : Rat) * (Nat.choose (a + n - 1 - ↑(descentCountF n hn σ.symm)) n : Rat) - (a ^ n : Rat)|) =
        (fun p : Equiv.Perm (Fin n) => |(n.factorial : Rat) * (Nat.choose (a + n - 1 - descentCount n p.symm) n : Rat) - (a ^ n : Rat)|) from rfl] at key
    rw [key]
    apply Finset.sum_congr rfl
    intro j _
    symm
    have hsub : {σ : Equiv.Perm (Fin n) // descentCountF n hn σ.symm = j} ≃
        {p : Equiv.Perm (Fin n) // descentCount n p = j.val} :=
      { toFun := fun x => ⟨x.val.symm, Fin.ext_iff.mp x.2⟩
        invFun := fun x => ⟨x.val.symm, Fin.ext x.2⟩
        left_inv := fun x => Subtype.ext (Equiv.symm_symm x.val)
        right_inv := fun x => Subtype.ext (Equiv.symm_symm x.val) }
    rw [Fintype.card_congr hsub]
    simp [semanticDescentCount]
  unfold Dist.tv vectorTV
  simp only [hmtp, hmup]
  have hsimp : ∑ p : Equiv.Perm (Fin n),
      |(Nat.choose (a + n - 1 - descentCount n p.symm) n : Rat) / (a ^ n) - (n.factorial : Rat)⁻¹| =
      ∑ p : Equiv.Perm (Fin n),
        |(n.factorial : Rat) * (Nat.choose (a + n - 1 - descentCount n p.symm) n : Rat) - (a ^ n : Rat)| / ((n.factorial : Rat) * (a ^ n : Rat)) := by
    apply Finset.sum_congr rfl
    intro p _
    exact habs (descentCount n p.symm)
  rw [hsimp, ← Finset.sum_div, hgroup]
  field_simp

/-- The E.4 exact-TV bridge: the executable scalar TV equals the Law-level TV. -/
theorem localTV_eq_tv_pullLaw (n a : Nat) (ha : 0 < a) (hn : 0 < n) :
    (localTVNum n a : Rat) / localTVDen n a =
      Dist.tv (BinaryStableSort.pullLaw n a ha hn) (GSR.uniformDist (Equiv.Perm (Fin n))) := by
  rw [tv_pullLaw_uniform_range n a ha hn, localTVNum_range n a hn]
  -- recast the numerator sum to Rat
  have hcastSum : (↑(∑ d ∈ Finset.range n, (eulerianCounts n).getD d 0 * absDiff (n.factorial * labelFiberNum n a d) (a ^ n)) : Rat) =
      ∑ d ∈ Finset.range n, ((eulerianCounts n).getD d 0 : Rat) * (absDiff (n.factorial * labelFiberNum n a d) (a ^ n) : Rat) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.cast_mul]
  rw [hcastSum]
  -- rewrite the descent counts to the semantic ones
  have hcounts : (∑ d ∈ Finset.range n, ((eulerianCounts n).getD d 0 : Rat) * (absDiff (n.factorial * labelFiberNum n a d) (a ^ n) : Rat)) =
      ∑ d ∈ Finset.range n, (semanticDescentCount n d : Rat) * (absDiff (n.factorial * labelFiberNum n a d) (a ^ n) : Rat) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [show (eulerianCounts n).getD d 0 = countDesc n d from rfl]
    rw [countDesc_eq_semanticDescentCount n hn d]
  rw [hcounts]
  -- recast the absDiff as a Rat abs
  have habsCast : (∑ d ∈ Finset.range n, (semanticDescentCount n d : Rat) * (absDiff (n.factorial * labelFiberNum n a d) (a ^ n) : Rat)) =
      ∑ d ∈ Finset.range n, (semanticDescentCount n d : Rat) * |(n.factorial : Rat) * (labelFiberNum n a d : Rat) - (a ^ n : Rat)| := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [absDiff_eq_abs_cast]
    norm_cast
  rw [habsCast]
  -- denominator
  have hden : (↑(localTVDen n a) : Rat) = 2 * (n.factorial : Rat) * (a ^ n : Rat) := by
    unfold localTVDen
    norm_cast
  rw [hden]
  rfl

end FiniteDeck

end Shufflemath
