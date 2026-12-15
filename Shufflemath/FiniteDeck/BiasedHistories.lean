module

public import Shufflemath.Finite
public import Shufflemath.GSR
public import Shufflemath.TotalVariation
public import Shufflemath.FiniteDeck.BiasedRankLaw
public import Shufflemath.FiniteDeck.BinaryStableSort
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath.FiniteDeck

/-!
# O1 — biased independent histories: multi-pass rank law, composition, and the
collision union bound

This module certifies the finite-model obligation O1 of goal
`20261203162023-wiz03m`: biased independent label histories over T passes of
**actual** stable sorts.

* `histNum` / `histKey` — the newest-first lexicographic key of a card's
  history (per-pass labels, newest pass most significant, stable index
  tie-break), and `keyRankVal` / `keyRankEquiv` — the rank machinery for an
  arbitrary injective natural-key function;
* `histFoldPos` — the position fold of the **actual** pass sequence: each
  `List.foldl` stage applies one real stable-sort pass (sort the current
  positions by the fresh per-pass labels);
* `histFold_eq_keyRank` — the composition identity: the fold of actual passes
  equals the single-shot newest-first lexicographic rank;
* `biasedHistoryLaw` — the iid history product law (per-card product of
  per-pass label laws);
* `histSortStepPerm` / `histRankStepKernel` / `histSeqRankLaw` — the
  **independently specified sequential construction**: a per-pass kernel that
  draws fresh biased position-label vectors from the production one-pass law
  `biasedLabels` and applies the actual stable-sort step to the current
  permutation, iterated by `FiniteKernel.apply`; `biasedLabels_map_precompEquiv`
  is the conditional-preservation lemma (a fresh label vector pulled back
  through a fixed card-to-position permutation is again product law);
* `histSeqRankLaw_eq_map_histPermOfFold` — the bridge theorem: the sequential
  law equals the history-product law pushed through the fold permutation of
  the actual stable sorts (induction over the passes; rank orientation);
* `biasedMultiRankLaw` — the multi-pass rank law, the history-product
  pushforward (definitionally equal to the sequential law by the bridge);
* `histDeckMass` / `histPermOfFold_eq_iff` / `histDeckMass_eq_mass_map` — the
  computable deck mass: the pushforward mass of a permutation, restated as a
  pointwise sum over histories via `histFoldPos` (the condition
  `∀ i, histFoldPos … = (π i).val` is equivalent to `histPermOfFold h = π`
  but computable), which makes the fixture mass and total-variation pins in
  the acceptance consumer kernel-computable;
* `biasedCollisionProd` / `biasedPairCollisionProb` — the per-pass coincidence
  product `∏_t Σ_a p_t(a)²`, including zero-probability labels;
* `biasedPairCollision_prob` — the fixed-pair collision probability under the
  history law is exactly the collision product (independence, fiber sum);
* `biasedRankLaw_tv_le_collision` — `TV(biasedMultiRankLaw, uniform) ≤
  min 1 (choose(N,2) · collision)`: the good part of the rank law is exactly
  uniform (card-relabeling equivariance on distinct histories), so the TV
  reduces to the bad mass, and the bad event is union-bounded by the pair
  collisions.
-/

open Finset

section Basic

variable {N T a : Nat}

/-- The base-`a` history number of a card's label timeline
`h i : Fin T → Fin a`: `∑_t (h i t).val * a^t` — the **newest** pass (largest
`t`) is the most significant digit. -/
def histNum (h : Fin N → Fin T → Fin a) (i : Fin N) : Nat :=
  ∑ t : Fin T, (h i t).val * a ^ t.val

/-- The full multi-pass key of card `i`: history number times deck size plus
the card index — newest-first lexicographic order with stable index
tie-break. -/
def histKey (h : Fin N → Fin T → Fin a) (i : Fin N) : Nat :=
  histNum h i * N + i.val

/-- The set of cards whose `key` is strictly below card `i`'s. -/
def keyBelowSet (N : Nat) (key : Fin N → Nat) (i : Fin N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter (fun k => key k < key i)

/-- The rank of card `i` under the key function `key`: how many cards have a
strictly smaller key. -/
def keyRankVal (N : Nat) (key : Fin N → Nat) (i : Fin N) : Nat :=
  (keyBelowSet N key i).card

/-- The key comparison for the low-digit tie-break: for `x, y < M`,
`d * M + x < e * M + y` iff `d < e` or (`d = e` and `x < y`). -/
theorem natKey_cmp (M d e x y : Nat) (hx : x < M) (hy : y < M) :
    d * M + x < e * M + y ↔ d < e ∨ (d = e ∧ x < y) := by
  constructor
  · intro h
    rcases lt_trichotomy d e with hde | hde | hde
    · exact Or.inl hde
    · refine Or.inr ⟨hde, ?_⟩
      subst hde
      omega
    · exfalso
      have h1 : d * M ≥ (e + 1) * M := Nat.mul_le_mul_right M (by omega)
      nlinarith
  · rintro (hde | ⟨hde, hxy⟩)
    · have h1 : d * M + x < (e + 1) * M := by nlinarith
      have h2 : (e + 1) * M = e * M + M := by ring
      nlinarith
    · subst hde; omega

/-- For `x, y < M`, `d * M + x = e * M + y` iff `d = e` and `x = y`. -/
theorem natKey_eq (M d e x y : Nat) (hx : x < M) (hy : y < M) :
    d * M + x = e * M + y ↔ d = e ∧ x = y := by
  constructor
  · intro h
    have h1 : ¬ (d < e) := by
      intro hde
      have h2 : d * M + x < e * M + y := by
        have h3 : d + 1 ≤ e := by omega
        have h4 : (d + 1) * M ≤ e * M := Nat.mul_le_mul_right M h3
        have h5 : (d + 1) * M = d * M + M := by ring
        have h6 : d * M + x < d * M + M := by omega
        have h7 : d * M + x < e * M := by omega
        have h8 : e * M ≤ e * M + y := by omega
        omega
      omega
    have h2 : ¬ (e < d) := by
      intro hed
      have h3 : e * M + y < d * M + x := by
        have h4 : e + 1 ≤ d := by omega
        have h5 : (e + 1) * M ≤ d * M := Nat.mul_le_mul_right M h4
        have h6 : (e + 1) * M = e * M + M := by ring
        have h7 : e * M + y < e * M + M := by omega
        have h8 : e * M + y < d * M := by omega
        have h9 : d * M ≤ d * M + x := by omega
        omega
      omega
    have hde : d = e := by omega
    have hxy : x = y := by subst hde; omega
    exact ⟨hde, hxy⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The rank of an injective key is strictly order-reflecting. -/
theorem keyRankVal_lt_of_key_lt (N : Nat) {key : Fin N → Nat}
    (i j : Fin N) (hk : key i < key j) :
    keyRankVal N key i < keyRankVal N key j := by
  have hsub : keyBelowSet N key i ⊆ keyBelowSet N key j := by
    intro k hk'
    simp only [keyBelowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    exact lt_trans hk' hk
  have him : i ∈ keyBelowSet N key j := by
    simp only [keyBelowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hk
  have him2 : i ∉ keyBelowSet N key i := by
    simp only [keyBelowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_irrefl _
  have hssub : keyBelowSet N key i ⊂ keyBelowSet N key j :=
    Finset.ssubset_iff_of_subset hsub |>.mpr ⟨i, him, him2⟩
  exact Finset.card_lt_card hssub

/-- An injective key has injective ranks. -/
theorem keyRankVal_injective (N : Nat) {key : Fin N → Nat}
    (hinj : Function.Injective key) (i j : Fin N)
    (h : keyRankVal N key i = keyRankVal N key j) : i = j := by
  by_contra hne
  have hkey : key i ≠ key j := fun hh => hne (hinj hh)
  rcases lt_trichotomy (key i) (key j) with hk | hk | hk
  · have : keyRankVal N key i < keyRankVal N key j :=
      keyRankVal_lt_of_key_lt N i j hk
    omega
  · exact hne (hinj hk)
  · have : keyRankVal N key j < keyRankVal N key i :=
      keyRankVal_lt_of_key_lt N j i hk
    omega

/-- The rank of an injective key is below `N`. -/
theorem keyRankVal_lt (N : Nat) {key : Fin N → Nat} (i : Fin N) :
    keyRankVal N key i < N := by
  have him : i ∉ keyBelowSet N key i := by
    simp only [keyBelowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_irrefl _
  have hssub : keyBelowSet N key i ⊂ (Finset.univ : Finset (Fin N)) :=
    Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
      ⟨i, Finset.mem_univ i, him⟩
  have hcardU : (Finset.univ : Finset (Fin N)).card = N := Finset.card_fin N
  have hcard : (keyBelowSet N key i).card < (Finset.univ : Finset (Fin N)).card :=
    Finset.card_lt_card hssub
  have hcardN : (keyBelowSet N key i).card < N := by omega
  exact hcardN

/-- The sorted-key permutation of an injective natural key. -/
noncomputable def keyRankEquiv (N : Nat) {key : Fin N → Nat}
    (hinj : Function.Injective key) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun i => Fin.mk (keyRankVal N key i) (keyRankVal_lt N i))
    ⟨by
      intro i j hij
      exact keyRankVal_injective N hinj i j (congrArg Fin.val hij),
      Finite.surjective_of_injective (by
        intro i j hij
        exact keyRankVal_injective N hinj i j (congrArg Fin.val hij))⟩

end Basic

section Helpers

variable {N T a : Nat}

/-- Product interchange over a pi type with per-coordinate factors:
`∑_h ∏_i G i (h i) = ∏_i ∑_x G i x`. -/
theorem sum_pi_factor {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    (G : ι → V → Rat) :
    (∑ h : ι → V, ∏ i, G i (h i)) = ∏ i, ∑ x : V, G i x := by
  have huniv : (Finset.univ : Finset (ι → V)) =
      Fintype.piFinset (fun _ : ι ↦ Finset.univ) :=
    (Finset.eq_univ_of_forall fun h =>
      Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _)
  rw [huniv]
  rw [Finset.sum_prod_piFinset]

/-- The diagonal indicator trick: `∑_g 1[x = g] * 1[y = g] = 1[x = y]`. -/
theorem diag_indicator (V : Type*) [Fintype V] [DecidableEq V] (x y : V) :
    (∑ g : V, (if x = g then (1 : Rat) else 0) * (if y = g then 1 else 0))
      = (if x = y then 1 else 0) := by
  by_cases h : x = y
  · subst h
    have hid : (∑ g : V, (if x = g then (1 : Rat) else 0) * (if x = g then 1 else 0))
        = ∑ g : V, (if x = g then (1 : Rat) else 0) :=
      Finset.sum_congr rfl (fun g _ => by
        by_cases h1 : x = g <;> simp [h1])
    rw [hid, Finset.sum_ite_eq Finset.univ x (fun _ => (1 : Rat))]
    simp
  · have hz : ∀ g : V, (if x = g then (1 : Rat) else 0) * (if y = g then 1 else 0) = 0 := by
      intro g
      by_cases h1 : x = g
      · have h2 : ¬ (y = g) := fun hh => h (h1.trans hh.symm)
        simp [h1, h2]
      · simp [h1]
    have hsum : (∑ g : V, (if x = g then (1 : Rat) else 0) * (if y = g then 1 else 0)) = 0 :=
      Finset.sum_eq_zero (fun g _ => hz g)
    rw [hsum]
    by_cases hxy : x = y
    · exact (h hxy).elim
    · simp [hxy]

/-- The count of `Fin N` elements with value below `i.val` is `i.val`
(GSRF42 `rankVal_a1` pattern). -/
theorem card_fin_lt (N : Nat) (i : Fin N) :
    ((Finset.univ : Finset (Fin N)).filter (fun k => k.val < i.val)).card = i.val := by
  have hinj : Function.Injective (Fin.val : Fin N → ℕ) := fun x y h => Fin.ext h
  have himg : ((Finset.univ : Finset (Fin N)).filter (fun k => k.val < i.val)).image
      Fin.val = Finset.range i.val := by
    apply Finset.ext
    intro k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · rintro (hk : k < i.val)
      exact ⟨⟨k, Nat.lt_trans hk i.isLt⟩, hk, rfl⟩
  rw [← Finset.card_image_of_injective _ hinj, himg, Finset.card_range]

/-- For an arbitrary key function, comparing ranks is the same as comparing keys. -/
theorem keyRankVal_lt_iff (N : Nat) (key : Fin N → Nat) (i j : Fin N) :
    keyRankVal N key i < keyRankVal N key j ↔ key i < key j := by
  constructor
  · intro h
    by_contra hge
    rcases lt_trichotomy (key i) (key j) with hk | hk | hk
    · exact hge hk
    · have hset : keyBelowSet N key i = keyBelowSet N key j := by
        ext m
        simp only [keyBelowSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hk]
      have hr : keyRankVal N key i = keyRankVal N key j := by
        show (keyBelowSet N key i).card = (keyBelowSet N key j).card
        rw [hset]
      omega
    · have : keyRankVal N key j < keyRankVal N key i := keyRankVal_lt_of_key_lt N j i hk
      omega
  · intro hk
    exact keyRankVal_lt_of_key_lt N i j hk

/-- Splitting the history number: the newest pass (index `Fin.last T`)
contributes its digit at scale `a ^ T`, and the remaining passes form the
history number of the restricted history. -/
theorem histNum_succ (h : Fin N → Fin (T + 1) → Fin a) (i : Fin N) :
    histNum h i = (h i (Fin.last T)).val * a ^ T
      + histNum (fun j t => h j (Fin.castSucc t)) i := by
  simp only [histNum]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  ring

/-- The history number is strictly below `a ^ T` (base-`a` digit bound). -/
theorem histNum_lt (ha : 0 < a) :
    ∀ (M : Nat) (h : Fin N → Fin M → Fin a), ∀ i : Fin N, histNum h i < a ^ M := by
  intro M
  induction M with
  | zero =>
    intro h i
    have hempty : (Finset.univ : Finset (Fin 0)) = ∅ :=
      Finset.card_eq_zero.mp (by rw [Finset.card_univ, Fintype.card_fin])
    rw [histNum, hempty, Finset.sum_empty]
    simp
  | succ M ih =>
    intro h i
    rw [histNum_succ h i]
    calc (h i (Fin.last M)).val * a ^ M + histNum (fun j t => h j (Fin.castSucc t)) i
        ≤ (a - 1) * a ^ M + histNum (fun j t => h j (Fin.castSucc t)) i := by
          apply Nat.add_le_add_right
          have hle : (h i (Fin.last M)).val ≤ a - 1 := by
            have := (h i (Fin.last M)).isLt
            omega
          exact Nat.mul_le_mul_right _ hle
      _ < (a - 1) * a ^ M + a ^ M := by
          apply Nat.add_lt_add_left
          exact ih _ _
      _ = a * a ^ M := by
          have h1 : (a - 1) * a ^ M + a ^ M = (a - 1 + 1) * a ^ M := by
            rw [Nat.add_mul, Nat.one_mul]
          have h2 : a - 1 + 1 = a := by omega
          rw [h1, h2]
      _ = a ^ (M + 1) := by
          rw [Nat.mul_comm a (a ^ M), pow_succ]

/-- The comparison step of the composition theorem: with the prefix rank
comparison available (`hF1`), the pass-key comparison `dX * N + rk < dY * N + ri`
is equivalent to the full-key comparison `(dX * a^M + Xk) * N + x < (dY * a^M + Xi) * N + y`,
where `Xk, Xi < a^M` are the prefix history numbers. -/
theorem histCmp_step (N M a : Nat) (x y rk ri Xk Xi dX dY : Nat)
    (hx : x < N) (hy : y < N) (hrk : rk < N) (hri : ri < N)
    (hXk : Xk < a ^ M) (hXi : Xi < a ^ M)
    (hF1 : (rk < ri ↔ Xk * N + x < Xi * N + y)) :
    (dX * N + rk < dY * N + ri)
      ↔ ((dX * a ^ M + Xk) * N + x < (dY * a ^ M + Xi) * N + y) := by
  have h1 : (dX * N + rk < dY * N + ri)
      ↔ (dX < dY ∨ (dX = dY ∧ Xk * N + x < Xi * N + y)) := by
    rw [natKey_cmp N dX dY rk ri hrk hri, hF1]
  have h2 : ((dX * a ^ M + Xk) * N + x < (dY * a ^ M + Xi) * N + y)
      ↔ ((dX * a ^ M + Xk < dY * a ^ M + Xi)
        ∨ (dX * a ^ M + Xk = dY * a ^ M + Xi ∧ x < y)) :=
    natKey_cmp N (dX * a ^ M + Xk) (dY * a ^ M + Xi) x y hx hy
  have h3 : (dX * a ^ M + Xk < dY * a ^ M + Xi)
      ↔ (dX < dY ∨ (dX = dY ∧ Xk < Xi)) :=
    natKey_cmp (a ^ M) dX dY Xk Xi hXk hXi
  have h4 : (dX * a ^ M + Xk = dY * a ^ M + Xi) ↔ (dX = dY ∧ Xk = Xi) :=
    natKey_eq (a ^ M) dX dY Xk Xi hXk hXi
  have h5 : (Xk * N + x < Xi * N + y) ↔ (Xk < Xi ∨ (Xk = Xi ∧ x < y)) :=
    natKey_cmp N Xk Xi x y hx hy
  rw [h1, h5, h2, h3, h4]
  constructor
  · rintro (hde | ⟨hde, hrest⟩)
    · exact Or.inl (Or.inl hde)
    · rcases hrest with hxk | ⟨hxk, hxy⟩
      · exact Or.inl (Or.inr ⟨hde, hxk⟩)
      · exact Or.inr ⟨⟨hde, hxk⟩, hxy⟩
  · rintro (h | ⟨⟨hde, hxk⟩, hxy⟩)
    · rcases h with hde | ⟨hde, hxk⟩
      · exact Or.inl hde
      · exact Or.inr ⟨hde, Or.inl hxk⟩
    · exact Or.inr ⟨hde, Or.inr ⟨hxk, hxy⟩⟩

end Helpers

section Fold

variable {N T a : Nat}

/-- One actual stable-sort pass: sort the current positions `s` by the fresh
per-pass labels `ℓ`. The new position of card `i` is the number of cards `j`
whose pass key `(ℓ j).val * N + s j` is strictly smaller. -/
def histPassStep (N : Nat) (ℓ : Fin N → Fin a) (s : Fin N → Nat) : Fin N → Nat :=
  fun i => keyRankVal N (fun j => (ℓ j).val * N + s j) i

/-- The pass key is injective when the current positions are injective and
bounded by `N`. -/
theorem histPassKey_injective (N : Nat) {ℓ : Fin N → Fin a} {s : Fin N → Nat}
    (hs : ∀ i, s i < N) (hsinj : Function.Injective s) :
    Function.Injective (fun j => (ℓ j).val * N + s j) := by
  intro j j' hj
  have h5 := (natKey_eq N (ℓ j).val (ℓ j').val (s j) (s j') (hs j) (hs j')).mp hj
  exact hsinj h5.2

/-- The position fold of the actual pass sequence: recursion on the number of
passes, where each stage applies one real stable-sort pass with that pass's
fresh labels. -/
def histFoldPos (N a : Nat) : (T : Nat) → (Fin N → Fin T → Fin a) → Fin N → Nat
  | 0, _h => fun i => i.val
  | T + 1, h =>
    histPassStep N (fun j => h j (Fin.last T))
      (histFoldPos N a T (fun i t => h i (Fin.castSucc t)))

/-- The folded positions are bounded by `N`. -/
theorem histFoldPos_lt (N a : Nat) :
    ∀ (M : Nat) (h : Fin N → Fin M → Fin a) (i : Fin N), histFoldPos N a M h i < N := by
  intro M
  induction M with
  | zero => intro h i; exact i.isLt
  | succ M ih =>
    intro h i
    simp only [histFoldPos, histPassStep]
    exact keyRankVal_lt N i

/-- The actual-pass fold is injective: each pass sorts by an injective key. -/
theorem histFoldPos_injective (N a : Nat) :
    ∀ (M : Nat) (h : Fin N → Fin M → Fin a),
      Function.Injective (histFoldPos N a M h) := by
  intro M
  induction M with
  | zero => intro h; exact fun i j hij => Fin.ext hij
  | succ M ih =>
    intro h
    have hinj : Function.Injective (histFoldPos N a M (fun i t => h i (Fin.castSucc t))) :=
      ih _
    have hlt : ∀ i, histFoldPos N a M (fun i t => h i (Fin.castSucc t)) i < N :=
      fun i => histFoldPos_lt N a M _ i
    have hkey : Function.Injective (fun j => (h j (Fin.last M)).val * N
        + histFoldPos N a M (fun i t => h i (Fin.castSucc t)) j) :=
      histPassKey_injective N hlt hinj
    intro i j hij
    simp only [histFoldPos, histPassStep] at hij
    exact keyRankVal_injective N hkey i j hij

/-- Splitting the full key: the newest pass contributes its digit at scale
`a ^ T`, and the remaining passes form the prefix key. -/
theorem histKey_succ (h : Fin N → Fin (T + 1) → Fin a) (i : Fin N) :
    histKey h i = ((h i (Fin.last T)).val * a ^ T
      + histNum (fun j t => h j (Fin.castSucc t)) i) * N + i.val := by
  simp only [histKey, histNum_succ h i]

/-- The full multi-pass key is injective (history comparison or index
tie-break). -/
theorem histKey_injective (h : Fin N → Fin T → Fin a) :
    Function.Injective (histKey h) := by
  intro i j hij
  have h1 := (natKey_eq N (histNum h i) (histNum h j) i.val j.val i.isLt j.isLt).mp hij
  exact Fin.ext h1.2

/-- **The composition identity**: the fold of the actual stable-sort passes
equals the single-shot newest-first lexicographic rank. -/
theorem histFold_eq_keyRank (ha : 0 < a) :
    ∀ (M : Nat) (h : Fin N → Fin M → Fin a) (i : Fin N),
      histFoldPos N a M h i = keyRankVal N (histKey h) i := by
  intro M
  induction M with
  | zero =>
    intro h i
    have hnum0 : ∀ j : Fin N, histNum h j = 0 := by
      intro j
      have hempty : (Finset.univ : Finset (Fin 0)) = ∅ :=
        Finset.card_eq_zero.mp (by rw [Finset.card_univ, Fintype.card_fin])
      rw [histNum, hempty, Finset.sum_empty]
    have hkey : histKey h = fun j => j.val := by
      funext j
      simp [histKey, hnum0]
    rw [show histFoldPos N a 0 h = fun i => i.val from rfl, hkey]
    show i.val = ((Finset.univ : Finset (Fin N)).filter (fun k => k.val < i.val)).card
    exact (card_fin_lt N i).symm
  | succ M ih =>
    intro h i
    have hfold : histFoldPos N a (M + 1) h i
        = keyRankVal N (fun j => (h j (Fin.last M)).val * N
            + keyRankVal N (histKey (fun i t => h i (Fin.castSucc t))) j) i := by
      simp only [histFoldPos, histPassStep]
      have hih : ∀ j, histFoldPos N a M (fun i t => h i (Fin.castSucc t)) j
          = keyRankVal N (histKey (fun i t => h i (Fin.castSucc t))) j :=
        fun j => ih _ j
      simp only [hih]
    rw [hfold]
    have hset : keyBelowSet N (fun j => (h j (Fin.last M)).val * N
        + keyRankVal N (histKey (fun i t => h i (Fin.castSucc t))) j) i
        = keyBelowSet N (histKey h) i := by
      ext k
      simp only [keyBelowSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hF1 : keyRankVal N (histKey (fun i t => h i (Fin.castSucc t))) k
          < keyRankVal N (histKey (fun i t => h i (Fin.castSucc t))) i
          ↔ histKey (fun i t => h i (Fin.castSucc t)) k
            < histKey (fun i t => h i (Fin.castSucc t)) i :=
        keyRankVal_lt_iff N _ k i
      have hsplit : ∀ x : Fin N, histKey h x
          = ((h x (Fin.last M)).val * a ^ M
            + histNum (fun i t => h i (Fin.castSucc t)) x) * N + x.val :=
        histKey_succ h
      simp only [hsplit]
      exact histCmp_step N M a k.val i.val
        (keyRankVal N (histKey (fun i t => h i (Fin.castSucc t))) k)
        (keyRankVal N (histKey (fun i t => h i (Fin.castSucc t))) i)
        (histNum (fun i t => h i (Fin.castSucc t)) k)
        (histNum (fun i t => h i (Fin.castSucc t)) i)
        (h k (Fin.last M)).val (h i (Fin.last M)).val
        k.isLt i.isLt (keyRankVal_lt N k) (keyRankVal_lt N i)
        (histNum_lt ha M _ k) (histNum_lt ha M _ i) hF1
    show (keyBelowSet N (fun j => (h j (Fin.last M)).val * N
        + keyRankVal N (histKey (fun i t => h i (Fin.castSucc t))) j) i).card
        = (keyBelowSet N (histKey h) i).card
    rw [hset]

end Fold

section Laws

variable {N T a : Nat}

/-- The product law on histories: each card's history is drawn independently
from the per-pass label laws, so the weight of a history table is
`∏_i ∏_t laws t (h i t)`. -/
def histLawMass (laws : Fin T → Fin a → Rat) (h : Fin N → Fin T → Fin a) : Rat :=
  ∏ i : Fin N, ∏ t : Fin T, laws t (h i t)

theorem histLawMass_nonneg (laws : Fin T → Fin a → Rat) (hnonneg : ∀ t x, 0 ≤ laws t x)
    (h : Fin N → Fin T → Fin a) : 0 ≤ histLawMass laws h :=
  Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun t _ => hnonneg t (h i t)

/-- The history product law is normalized: the double interchange
`∑_h ∏_i = ∏_i ∑_x` and `∑_x ∏_t = ∏_t ∑_y` collapses every factor to one. -/
theorem histLawMass_total (laws : Fin T → Fin a → Rat) (htotal : ∀ t, ∑ x, laws t x = 1) :
    ∑ h : Fin N → Fin T → Fin a, histLawMass laws h = 1 := by
  have hfold : (∑ h : Fin N → Fin T → Fin a, histLawMass laws h)
      = ∑ h : Fin N → Fin T → Fin a, ∏ i : Fin N, ∏ t : Fin T, laws t (h i t) :=
    Finset.sum_congr rfl fun h _ => rfl
  have h1 : (∑ h : Fin N → Fin T → Fin a, ∏ i : Fin N, ∏ t : Fin T, laws t (h i t))
      = ∏ i : Fin N, ∑ x : Fin T → Fin a, ∏ t : Fin T, laws t (x t) :=
    @sum_pi_factor (Fin N) (Fin T → Fin a) _ _ _ (fun i x => ∏ t : Fin T, laws t (x t))
  rw [hfold, h1]
  have h2 : (∑ x : Fin T → Fin a, ∏ t : Fin T, laws t (x t)) = 1 := by
    have h3 : (∑ x : Fin T → Fin a, ∏ t : Fin T, laws t (x t))
        = ∏ t : Fin T, ∑ y : Fin a, laws t y :=
      @sum_pi_factor (Fin T) (Fin a) _ _ _ (fun t y => laws t y)
    rw [h3]
    simp [htotal]
  rw [h2]
  simp

/-- The history product law as a `Dist`. -/
noncomputable def histLaw (laws : Fin T → Fin a → Rat) (hnonneg : ∀ t x, 0 ≤ laws t x)
    (htotal : ∀ t, ∑ x, laws t x = 1) : Dist (Fin N → Fin T → Fin a) :=
  Dist.ofFun (histLawMass laws) (fun h => histLawMass_nonneg laws hnonneg h)
    (histLawMass_total laws htotal)

theorem mass_histLaw (laws : Fin T → Fin a → Rat) (hnonneg : ∀ t x, 0 ≤ laws t x)
    (htotal : ∀ t, ∑ x, laws t x = 1) (h : Fin N → Fin T → Fin a) :
    Dist.mass (histLaw laws hnonneg htotal) h = histLawMass laws h :=
  Dist.mass_ofFun _ _ _ _

/-- The permutation that the actual stable-sort fold applies: card `i` moves to
its folded position. -/
noncomputable def histPermOfFold (h : Fin N → Fin T → Fin a) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun i => Fin.mk (histFoldPos N a T h i) (histFoldPos_lt N a T h i))
    ⟨fun _i _j hij => histFoldPos_injective N a T h (congrArg Fin.val hij),
     Finite.surjective_of_injective
       (fun _i _j hij => histFoldPos_injective N a T h (congrArg Fin.val hij))⟩

/-- The single-shot newest-first lexicographic rank permutation. -/
noncomputable def histPermOfKey (h : Fin N → Fin T → Fin a) : Equiv.Perm (Fin N) :=
  keyRankEquiv N (histKey_injective h)

/-- **The composition identity at the permutation level**: the actual fold and
the single-shot lexicographic rank are the same permutation. -/
theorem histPermOfFold_eq (ha : 0 < a) (h : Fin N → Fin T → Fin a) :
    histPermOfFold h = histPermOfKey h := by
  apply Equiv.ext
  intro i
  have h1 : (histPermOfFold h) i
      = Fin.mk (histFoldPos N a T h i) (histFoldPos_lt N a T h i) := rfl
  have h2 : (histPermOfKey h) i
      = Fin.mk (keyRankVal N (histKey h) i) (keyRankVal_lt N i) := rfl
  rw [h1, h2]
  refine Fin.val_injective ?_
  exact histFold_eq_keyRank ha T h i

end Laws

section GoodPart

variable {N T a : Nat}

/-- A history is **good** when distinct cards have distinct label timelines.
On good histories the stable-sort order depends only on the history numbers
(the index tie-break never fires), and card relabeling acts equivariantly. -/
def histGood (h : Fin N → Fin T → Fin a) : Prop :=
  ∀ i j : Fin N, i ≠ j → h i ≠ h j

/-- Goodness is invariant under card relabeling. -/
theorem histGood_comp (S : Equiv.Perm (Fin N)) (h : Fin N → Fin T → Fin a) :
    histGood (h ∘ S) ↔ histGood h := by
  constructor
  · intro hG i j hij hh
    have hh' : (h ∘ S) (S.symm i) = (h ∘ S) (S.symm j) := by
      show h (S (S.symm i)) = h (S (S.symm j))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hh
    exact hG (S.symm i) (S.symm j) (S.symm.injective.ne hij) hh'
  · intro hG i j hij
    exact hG (S i) (S j) (S.injective.ne hij)

/-- Card relabeling by a permutation, as an equivalence of history tables
(mirroring `BinaryStableSort.precompEquiv`). -/
noncomputable def histRelabelEquiv (S : Equiv.Perm (Fin N)) :
    (Fin N → Fin T → Fin a) ≃ (Fin N → Fin T → Fin a) where
  toFun := fun h => h ∘ S
  invFun := fun h => h ∘ S.symm
  left_inv := fun h => by
    funext i
    show h (S (S.symm i)) = h i
    rw [Equiv.apply_symm_apply]
  right_inv := fun h => by
    funext i
    show h (S.symm (S i)) = h i
    rw [Equiv.symm_apply_apply]

/-- Histories with equal history numbers agree (uniqueness of base-`a`
positional representation, digits `< a`). -/
theorem histNum_inj (ha : 0 < a) :
    ∀ (M : Nat) (h : Fin N → Fin M → Fin a) (i j : Fin N),
      histNum h i = histNum h j → h i = h j := by
  intro M
  induction M with
  | zero =>
    intro h i j _
    funext t
    exact absurd t.isLt (Nat.not_lt_zero _)
  | succ M ih =>
    intro h i j hij
    rw [histNum_succ h i, histNum_succ h j] at hij
    have hde := (natKey_eq (a ^ M) (h i (Fin.last M)).val (h j (Fin.last M)).val
        (histNum (fun k t => h k (Fin.castSucc t)) i)
        (histNum (fun k t => h k (Fin.castSucc t)) j)
        (histNum_lt ha M _ i) (histNum_lt ha M _ j)).mp hij
    have hlast : h i (Fin.last M) = h j (Fin.last M) := Fin.val_injective hde.1
    have hpre : histNum (fun k t => h k (Fin.castSucc t)) i
        = histNum (fun k t => h k (Fin.castSucc t)) j := hde.2
    funext t
    have htv : t.val < M ∨ t.val = M := by omega
    rcases htv with htv | htv
    · have hcast : t = Fin.castSucc ⟨t.val, htv⟩ := Fin.ext rfl
      rw [hcast]
      exact congrFun (ih (fun k t' => h k (Fin.castSucc t')) i j hpre) ⟨t.val, htv⟩
    · have hlastt : t = Fin.last M := Fin.ext htv
      rw [hlastt]
      exact hlast

/-- Under a good history, key order is history-number order: the index
tie-break in `histKey` never fires. -/
theorem histKey_lt_iff_histNum_lt_of_good (ha : 0 < a) {h : Fin N → Fin T → Fin a}
    (hG : histGood h) (i j : Fin N) :
    histKey h i < histKey h j ↔ histNum h i < histNum h j := by
  simp only [histKey]
  rw [natKey_cmp N (histNum h i) (histNum h j) i.val j.val i.isLt j.isLt]
  constructor
  · rintro (hlt | ⟨heq, hij⟩)
    · exact hlt
    · exfalso
      have hid : h i = h j := histNum_inj ha T h i j heq
      by_cases hv : i = j
      · subst hv
        exact lt_irrefl _ hij
      · exact hG i j hv hid
  · intro hlt
    exact Or.inl hlt

/-- On good histories, relabeling by `S` shifts the actual fold: the folded
position of card `i` under `h ∘ S` is the folded position of `S i` under `h`. -/
theorem histFoldPos_comp_of_good (ha : 0 < a) {h : Fin N → Fin T → Fin a}
    (hG : histGood h) (S : Equiv.Perm (Fin N)) (i : Fin N) :
    histFoldPos N a T (h ∘ S) i = histFoldPos N a T h (S i) := by
  have hGS : histGood (h ∘ S) := (histGood_comp S h).mpr hG
  rw [histFold_eq_keyRank ha, histFold_eq_keyRank ha]
  have himg : (keyBelowSet N (histKey (h ∘ S)) i).image S
      = keyBelowSet N (histKey h) (S i) := by
    ext m
    simp only [Finset.mem_image, keyBelowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hkm⟩
      rw [← hkm, histKey_lt_iff_histNum_lt_of_good ha hG]
      exact (histKey_lt_iff_histNum_lt_of_good ha hGS k i).mp hk
    · rintro hm
      refine ⟨S.symm m, ?_, Equiv.apply_symm_apply S m⟩
      rw [histKey_lt_iff_histNum_lt_of_good ha hGS]
      have hm' := (histKey_lt_iff_histNum_lt_of_good ha hG m (S i)).mp hm
      have h1 : histNum (h ∘ S) (S.symm m) = histNum h m := by
        show histNum h (S (S.symm m)) = histNum h m
        rw [Equiv.apply_symm_apply]
      rw [h1]
      exact hm'
  simp only [keyRankVal]
  rw [← himg, Finset.card_image_of_injective _ S.injective]

/-- Equivariance of the fold permutation on good histories. -/
theorem histPermOfFold_comp_of_good (ha : 0 < a) {h : Fin N → Fin T → Fin a}
    (hG : histGood h) (S : Equiv.Perm (Fin N)) :
    histPermOfFold (h ∘ S) = histPermOfFold h * S := by
  have hpt : ∀ i : Fin N, histPermOfFold (h ∘ S) i = histPermOfFold h (S i) := by
    intro i
    have e1 : histPermOfFold (h ∘ S) i
        = Fin.mk (histFoldPos N a T (h∘S) i) (histFoldPos_lt N a T (h∘S) i) := rfl
    have e2 : histPermOfFold h (S i)
        = Fin.mk (histFoldPos N a T h (S i)) (histFoldPos_lt N a T h (S i)) := rfl
    rw [e1, e2]
    refine Fin.val_injective ?_
    exact histFoldPos_comp_of_good ha hG S i
  apply Equiv.ext
  intro i
  rw [Equiv.Perm.mul_apply]
  exact hpt i

/-- The product law is invariant under card relabeling. -/
theorem histLawMass_comp (laws : Fin T → Fin a → Rat) (S : Equiv.Perm (Fin N))
    (h : Fin N → Fin T → Fin a) : histLawMass laws (h ∘ S) = histLawMass laws h := by
  simp only [histLawMass]
  exact Equiv.prod_comp S (fun i => ∏ t : Fin T, laws t (h i t))

end GoodPart

section FiberUniform

variable {N T a : Nat}

noncomputable local instance (priority := 1000) (p : Prop) : Decidable p :=
  Classical.propDecidable _

/-- Total mass of good histories. -/
noncomputable def histGMass (laws : Fin T → Fin a → Rat) : Rat :=
  ∑ h : Fin N → Fin T → Fin a,
    if histGood h then histLawMass laws h else 0

/-- Total mass of bad histories. -/
noncomputable def histBadMass (laws : Fin T → Fin a → Rat) : Rat :=
  ∑ h : Fin N → Fin T → Fin a,
    if histGood h then 0 else histLawMass laws h

/-- The mass of good histories whose fold permutation is `τ`. -/
noncomputable def histGoodFiberMass (laws : Fin T → Fin a → Rat)
    (τ : Equiv.Perm (Fin N)) : Rat :=
  ∑ h : Fin N → Fin T → Fin a,
    if histGood h ∧ histPermOfFold h = τ then histLawMass laws h else 0

/-- **Transport**: relabeling cards by `S` moves the fiber condition
`σ_h = τ` to `σ_h * S = τ`, preserving goodness and the product law. -/
theorem histGoodFiberMass_transport (ha : 0 < a) (laws : Fin T → Fin a → Rat)
    (τ S : Equiv.Perm (Fin N)) :
    histGoodFiberMass laws τ
    = ∑ h : Fin N → Fin T → Fin a,
      if histGood h ∧ histPermOfFold h * S = τ then histLawMass laws h else 0 := by
  have hpoint : ∀ g : Fin N → Fin T → Fin a,
      (if histGood (g ∘ S) ∧ histPermOfFold (g ∘ S) = τ
        then histLawMass laws (g ∘ S) else 0)
      = (if histGood g ∧ histPermOfFold g * S = τ then histLawMass laws g else 0) := by
    intro g
    by_cases hG : histGood g
    · have hgood : histGood (g ∘ S) := (histGood_comp S g).mpr hG
      have hcomp : histPermOfFold (g ∘ S) = histPermOfFold g * S :=
        histPermOfFold_comp_of_good ha hG S
      have hmass : histLawMass laws (g ∘ S) = histLawMass laws g :=
        histLawMass_comp laws S g
      by_cases hτ : histPermOfFold g * S = τ
      · simp [hG, hgood, hcomp, hmass, hτ]
      · simp [hG, hgood, hcomp, hτ]
    · have hgood' : ¬ histGood (g ∘ S) := fun hh => hG ((histGood_comp S g).mp hh)
      simp [hG, hgood']
  calc histGoodFiberMass laws τ
      = ∑ g : Fin N → Fin T → Fin a,
        (if histGood (g ∘ S) ∧ histPermOfFold (g ∘ S) = τ
          then histLawMass laws (g ∘ S) else 0) :=
        (Equiv.sum_comp (histRelabelEquiv S)
          (fun h => if histGood h ∧ histPermOfFold h = τ
            then histLawMass laws h else 0)).symm
    _ = ∑ h : Fin N → Fin T → Fin a,
        (if histGood h ∧ histPermOfFold h * S = τ then histLawMass laws h else 0) :=
        Finset.sum_congr rfl fun g _ => hpoint g

/-- One-step form of the transport: multiplying on the right by `R` replaces
the fiber target `τ` by `τ * R⁻¹`. -/
theorem histGoodFiberMass_mul (ha : 0 < a) (laws : Fin T → Fin a → Rat)
    (τ R : Equiv.Perm (Fin N)) :
    histGoodFiberMass laws τ
    = ∑ h : Fin N → Fin T → Fin a,
      if histGood h ∧ histPermOfFold h = τ * R then histLawMass laws h else 0 := by
  rw [histGoodFiberMass_transport ha laws τ R⁻¹]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hG : histGood h
  · by_cases hσ : histPermOfFold h = τ * R
    · simp [hG, hσ]
    · have hbad : ¬ (histPermOfFold h * R⁻¹ = τ) := by
        intro hh
        apply hσ
        rw [← hh, mul_assoc, inv_mul_cancel, mul_one]
      simp [hG, hσ, hbad]
  · simp [hG]

/-- The good-fiber mass is constant across all target permutations. -/
theorem histGoodFiberMass_const (ha : 0 < a) (laws : Fin T → Fin a → Rat)
    (τ τ' : Equiv.Perm (Fin N)) :
    histGoodFiberMass laws τ = histGoodFiberMass laws τ' := by
  have hred : τ * (τ⁻¹ * τ') = τ' := by
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  calc histGoodFiberMass laws τ
      = ∑ h : Fin N → Fin T → Fin a,
        (if histGood h ∧ histPermOfFold h = τ * (τ⁻¹ * τ')
          then histLawMass laws h else 0) :=
        histGoodFiberMass_mul ha laws τ (τ⁻¹ * τ')
    _ = ∑ h : Fin N → Fin T → Fin a,
        (if histGood h ∧ histPermOfFold h = τ' then histLawMass laws h else 0) :=
        Finset.sum_congr rfl fun h _ => by simp [hred]
    _ = histGoodFiberMass laws τ' := rfl

/-- Summing the good-fiber masses over all targets recovers the total good mass. -/
theorem histGoodFiberMass_sum (laws : Fin T → Fin a → Rat) :
    ∑ τ : Equiv.Perm (Fin N), histGoodFiberMass laws τ = histGMass (N := N) laws := by
  simp only [histGoodFiberMass, histGMass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hG : histGood h
  · calc (∑ τ : Equiv.Perm (Fin N),
        (if histGood h ∧ histPermOfFold h = τ then histLawMass laws h else 0))
        = ∑ τ : Equiv.Perm (Fin N),
          (if histPermOfFold h = τ then histLawMass laws h else 0) :=
          Finset.sum_congr rfl fun τ _ => by simp [hG]
      _ = histLawMass laws h := by
          rw [Finset.sum_ite_eq]
          simp
      _ = if histGood h then histLawMass laws h else 0 := by simp [hG]
  · simp [hG]

/-- The mass of bad histories whose fold permutation is `τ`. -/
noncomputable def histBadFiberMass (laws : Fin T → Fin a → Rat)
    (τ : Equiv.Perm (Fin N)) : Rat :=
  ∑ h : Fin N → Fin T → Fin a,
    if ¬ histGood h ∧ histPermOfFold h = τ then histLawMass laws h else 0

theorem histBadFiberMass_nonneg (laws : Fin T → Fin a → Rat)
    (hnonneg : ∀ t x, 0 ≤ laws t x) (τ : Equiv.Perm (Fin N)) :
    0 ≤ histBadFiberMass laws τ :=
  Finset.sum_nonneg fun h _ => by
    by_cases hc : ¬ histGood h ∧ histPermOfFold h = τ
    · rw [ite_eq_left hc]; exact histLawMass_nonneg laws hnonneg h
    · rw [ite_eq_right hc]

theorem histBadFiberMass_sum (laws : Fin T → Fin a → Rat) :
    ∑ τ : Equiv.Perm (Fin N), histBadFiberMass laws τ
        = histBadMass (N := N) laws := by
  simp only [histBadFiberMass, histBadMass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hG : histGood h
  · simp [hG]
  · calc (∑ τ : Equiv.Perm (Fin N),
        (if ¬ histGood h ∧ histPermOfFold h = τ then histLawMass laws h else 0))
        = ∑ τ : Equiv.Perm (Fin N),
          (if histPermOfFold h = τ then histLawMass laws h else 0) :=
          Finset.sum_congr rfl fun τ _ => by simp [hG]
      _ = histLawMass laws h := by
          rw [Finset.sum_ite_eq]
          simp
      _ = if histGood h then 0 else histLawMass laws h := by simp [hG]

theorem histGMass_add_histBadMass (laws : Fin T → Fin a → Rat)
    (htotal : ∀ t, ∑ x, laws t x = 1) :
    histGMass (N := N) laws + histBadMass (N := N) laws = 1 := by
  have hpt : ∀ h ∈ (Finset.univ : Finset (Fin N → Fin T → Fin a)),
      (if histGood h then histLawMass laws h else 0)
        + (if histGood h then 0 else histLawMass laws h)
      = histLawMass laws h := by
    intro h _
    by_cases hG : histGood h <;> simp [hG]
  have hkey : (∑ h : Fin N → Fin T → Fin a,
        ((if histGood h then histLawMass laws h else 0)
          + (if histGood h then 0 else histLawMass laws h)))
      = 1 := by
    rw [Finset.sum_congr rfl hpt, histLawMass_total laws htotal]
  have hsplit : (∑ h : Fin N → Fin T → Fin a,
        ((if histGood h then histLawMass laws h else 0)
          + (if histGood h then 0 else histLawMass laws h)))
      = histGMass (N := N) laws + histBadMass (N := N) laws := by
    simp only [histGMass, histBadMass]
    exact Finset.sum_add_distrib
  rw [← hsplit]
  exact hkey

/-- By exchangeability, the good-fiber mass is the same for every target
permutation, so it equals the total good mass spread uniformly over the
`N!` permutations. -/
theorem histGoodFiberMass_eq_div (ha : 0 < a) (laws : Fin T → Fin a → Rat)
    (τ : Equiv.Perm (Fin N)) :
    histGoodFiberMass laws τ
      = histGMass (N := N) laws * (Nat.factorial N : Rat)⁻¹ := by
  have h1 : histGMass (N := N) laws
      = (Nat.factorial N : Rat) * histGoodFiberMass laws τ := by
    calc histGMass (N := N) laws
        = ∑ u : Equiv.Perm (Fin N), histGoodFiberMass laws u :=
          (histGoodFiberMass_sum laws).symm
      _ = ∑ u : Equiv.Perm (Fin N), histGoodFiberMass laws τ :=
          Finset.sum_congr rfl fun u _ => histGoodFiberMass_const ha laws u τ
      _ = Fintype.card (Equiv.Perm (Fin N)) • histGoodFiberMass laws τ := by
          rw [Finset.sum_const, Finset.card_univ]
      _ = (Fintype.card (Equiv.Perm (Fin N)) : Rat) * histGoodFiberMass laws τ := by
          rw [nsmul_eq_mul]
      _ = (Nat.factorial N : Rat) * histGoodFiberMass laws τ := by
          rw [Fintype.card_perm, Fintype.card_fin]
  have hne : (Nat.factorial N : Rat) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc histGoodFiberMass laws τ
      = (Nat.factorial N : Rat)⁻¹ * histGMass (N := N) laws := by
        rw [h1, inv_mul_cancel_left₀ hne]
    _ = histGMass (N := N) laws * (Nat.factorial N : Rat)⁻¹ := mul_comm _ _

end FiberUniform

section PairCollision

variable {N T a : Nat}

-- Classical decidability fallback for this section.  NOTE: with a *targeted*
-- `Decidable (histGood h)` instance instead, Mathlib's real Pi-decidability
-- instance for `h i = h j` (Fintype-based, containing `Finset.univ : Finset
-- (Fin T)`) wins for equality conditions, and `simp`'s `decide` path then
-- tries to evaluate that univ for a symbolic `T` — an unbounded whnf loop.
-- The blanket classical instance keeps `decide` failing fast.
noncomputable local instance (priority := 1000) (p : Prop) : Decidable p :=
  Classical.propDecidable _

/-- Splitting a product over `Fin N` off the two distinguished indices. -/
theorem histProd_split_offdiag (f : Fin N → Rat) (i j : Fin N) (hij : i ≠ j) :
    (∏ k : Fin N, f k)
      = (∏ k ∈ (Finset.univ : Finset (Fin N)) \ {i, j}, f k) * (f i * f j) := by
  rw [← Finset.prod_sdiff (Finset.subset_univ ({i, j} : Finset (Fin N))),
    Finset.prod_pair hij]

/-- The modified per-card law used in the pair-marginalization: cards `i` and
`j` are pinned to the label sequence `ℓ`, all other cards keep law `m`. -/
def histPinLaw (m : (Fin T → Fin a) → Rat) (i j : Fin N) (ℓ : Fin T → Fin a)
    (k : Fin N) (x : Fin T → Fin a) : Rat :=
  if i = k ∨ j = k then (if x = ℓ then m ℓ else 0) else m x

theorem histPinLaw_sum_i (m : (Fin T → Fin a) → Rat) (i j : Fin N) (ℓ : Fin T → Fin a) :
    ∑ x : Fin T → Fin a, histPinLaw m i j ℓ i x = m ℓ := by
  have hpt : ∀ x ∈ (Finset.univ : Finset (Fin T → Fin a)),
      histPinLaw m i j ℓ i x = if x = ℓ then m ℓ else 0 := by
    intro x _
    show (if i = i ∨ j = i then (if x = ℓ then m ℓ else (0:Rat)) else m x)
        = (if x = ℓ then m ℓ else 0)
    rw [ite_eq_left (Or.inl rfl)]
  rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
  simp

theorem histPinLaw_sum_j (m : (Fin T → Fin a) → Rat) (i j : Fin N) (ℓ : Fin T → Fin a) :
    ∑ x : Fin T → Fin a, histPinLaw m i j ℓ j x = m ℓ := by
  have hpt : ∀ x ∈ (Finset.univ : Finset (Fin T → Fin a)),
      histPinLaw m i j ℓ j x = if x = ℓ then m ℓ else 0 := by
    intro x _
    show (if i = j ∨ j = j then (if x = ℓ then m ℓ else (0:Rat)) else m x)
        = (if x = ℓ then m ℓ else 0)
    rw [ite_eq_left (Or.inr rfl)]
  rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
  simp

theorem histPinLaw_sum_eq (m : (Fin T → Fin a) → Rat) (hm1 : ∑ x : Fin T → Fin a, m x = 1)
    (i j : Fin N) (ℓ : Fin T → Fin a) (k : Fin N) (hki : i ≠ k) (hkj : j ≠ k) :
    ∑ x : Fin T → Fin a, histPinLaw m i j ℓ k x = 1 := by
  have hnd : ¬ (i = k ∨ j = k) := fun hh => by
    rcases hh with h1 | h2
    · exact hki h1
    · exact hkj h2
  have hpt : ∀ x ∈ (Finset.univ : Finset (Fin T → Fin a)),
      histPinLaw m i j ℓ k x = m x := by
    intro x _
    show (if i = k ∨ j = k then (if x = ℓ then m ℓ else (0:Rat)) else m x) = m x
    rw [ite_eq_right hnd]
  rw [Finset.sum_congr rfl hpt, hm1]

theorem histPinLaw_prod (m : (Fin T → Fin a) → Rat) (hm1 : ∑ x : Fin T → Fin a, m x = 1)
    (i j : Fin N) (hij : i ≠ j) (ℓ : Fin T → Fin a) :
    ∏ k : Fin N, ∑ x : Fin T → Fin a, histPinLaw m i j ℓ k x = m ℓ * m ℓ := by
  have hrest : (∏ k ∈ (Finset.univ : Finset (Fin N)) \ {i, j},
      ∑ x : Fin T → Fin a, histPinLaw m i j ℓ k x) = 1 := by
    have hpt : ∀ k ∈ (Finset.univ : Finset (Fin N)) \ {i, j},
        (∑ x : Fin T → Fin a, histPinLaw m i j ℓ k x) = 1 := by
      intro k hk
      have hknd : k ∉ ({i, j} : Finset (Fin N)) := (Finset.mem_sdiff.mp hk).2
      exact histPinLaw_sum_eq m hm1 i j ℓ k
        (fun hh => hknd (by simp [hh.symm])) (fun hh => hknd (by simp [hh.symm]))
    rw [Finset.prod_congr rfl hpt]
    simp
  rw [histProd_split_offdiag (fun k => ∑ x : Fin T → Fin a, histPinLaw m i j ℓ k x) i j hij,
    histPinLaw_sum_i m i j ℓ, histPinLaw_sum_j m i j ℓ, hrest, one_mul]

/-- **Pair marginalization**: for distinct cards `i`, `j`, the mass of histories
in which they share a label sequence is the product of the per-pass collision
probabilities `∑_x laws t x * laws t x`. -/
theorem histPairCollision_eq (laws : Fin T → Fin a → Rat)
    (htotal : ∀ t, ∑ x, laws t x = 1) (i j : Fin N) (hij : i ≠ j) :
    ∑ h : Fin N → Fin T → Fin a,
      (if h i = h j then histLawMass laws h else 0)
    = ∏ t : Fin T, ∑ x : Fin a, laws t x * laws t x := by
  have hm1 : (∑ ℓ : Fin T → Fin a, ∏ t : Fin T, laws t (ℓ t)) = 1 := by
    have h3 : (∑ ℓ : Fin T → Fin a, ∏ t : Fin T, laws t (ℓ t))
        = ∏ t : Fin T, ∑ y : Fin a, laws t y :=
      @sum_pi_factor (Fin T) (Fin a) _ _ _ (fun t y => laws t y)
    rw [h3]
    simp [htotal]
  calc (∑ h : Fin N → Fin T → Fin a,
        (if h i = h j then histLawMass laws h else 0))
      = ∑ h : Fin N → Fin T → Fin a,
        ∑ ℓ : Fin T → Fin a,
          (if h i = ℓ then (1:Rat) else 0) * (if h j = ℓ then 1 else 0)
            * histLawMass laws h := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have hd : (∑ ℓ : Fin T → Fin a,
            (if h i = ℓ then (1:Rat) else 0) * (if h j = ℓ then 1 else 0))
            = (if h i = h j then (1:Rat) else 0) :=
          diag_indicator (Fin T → Fin a) (h i) (h j)
        rw [← Finset.sum_mul, hd]
        by_cases h2 : h i = h j <;> simp [h2]
    _ = ∑ ℓ : Fin T → Fin a,
        ∑ h : Fin N → Fin T → Fin a,
          (if h i = ℓ then (1:Rat) else 0) * (if h j = ℓ then 1 else 0)
            * histLawMass laws h := Finset.sum_comm
    _ = ∑ ℓ : Fin T → Fin a,
        ∑ h : Fin N → Fin T → Fin a,
        ∏ k : Fin N, histPinLaw (fun ℓ' => ∏ t : Fin T, laws t (ℓ' t)) i j ℓ k (h k) := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hM : ∀ hhh : Fin N → Fin T → Fin a,
            (if hhh i = ℓ then (1:Rat) else 0) * (if hhh j = ℓ then 1 else 0)
              * histLawMass laws hhh
            = ∏ k : Fin N,
              histPinLaw (fun ℓ' => ∏ t : Fin T, laws t (ℓ' t)) i j ℓ k (hhh k) := by
          intro hhh
          have hlaw : histLawMass laws hhh
              = ∏ k : Fin N, ∏ t : Fin T, laws t (hhh k t) := rfl
          have hrestp : (∏ k ∈ (Finset.univ : Finset (Fin N)) \ {i, j},
                ∏ t : Fin T, laws t (hhh k t))
              = ∏ k ∈ (Finset.univ : Finset (Fin N)) \ {i, j},
                histPinLaw (fun ℓ' => ∏ t : Fin T, laws t (ℓ' t)) i j ℓ k (hhh k) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            have hknd : k ∉ ({i, j} : Finset (Fin N)) := (Finset.mem_sdiff.mp hk).2
            have hki : i ≠ k := fun hh => hknd (by simp [hh.symm])
            have hkj : j ≠ k := fun hh => hknd (by simp [hh.symm])
            have hnd2 : ¬ (i = k ∨ j = k) := fun hh => by
              rcases hh with h1 | h2
              · exact hki h1
              · exact hkj h2
            show (∏ t : Fin T, laws t (hhh k t))
                = (if i = k ∨ j = k
                    then (if hhh k = ℓ then ∏ t : Fin T, laws t (ℓ t) else (0:Rat))
                    else ∏ t : Fin T, laws t (hhh k t))
            rw [ite_eq_right hnd2]
          have hpi : histPinLaw (fun ℓ' => ∏ t : Fin T, laws t (ℓ' t)) i j ℓ i (hhh i)
              = (if hhh i = ℓ then ∏ t : Fin T, laws t (ℓ t) else (0:Rat)) := by
            show (if i = i ∨ j = i
                  then (if hhh i = ℓ then ∏ t : Fin T, laws t (ℓ t) else (0:Rat))
                  else _)
                = (if hhh i = ℓ then ∏ t : Fin T, laws t (ℓ t) else (0:Rat))
            rw [ite_eq_left (Or.inl rfl)]
          have hpj : histPinLaw (fun ℓ' => ∏ t : Fin T, laws t (ℓ' t)) i j ℓ j (hhh j)
              = (if hhh j = ℓ then ∏ t : Fin T, laws t (ℓ t) else (0:Rat)) := by
            show (if i = j ∨ j = j
                  then (if hhh j = ℓ then ∏ t : Fin T, laws t (ℓ t) else (0:Rat))
                  else _)
                = (if hhh j = ℓ then ∏ t : Fin T, laws t (ℓ t) else (0:Rat))
            rw [ite_eq_left (Or.inr rfl)]
          rw [histProd_split_offdiag
            (fun k => histPinLaw (fun ℓ' => ∏ t : Fin T, laws t (ℓ' t)) i j ℓ k (hhh k))
            i j hij, ← hrestp, hlaw,
            histProd_split_offdiag (fun k => ∏ t : Fin T, laws t (hhh k t)) i j hij,
            hpi, hpj]
          by_cases hi : hhh i = ℓ
          · by_cases hj : hhh j = ℓ
            · simp [hi, hj]
            · simp [hj]
          · simp [hi]
        rw [Finset.sum_congr rfl fun hhh _ => hM hhh]
    _ = ∑ ℓ : Fin T → Fin a,
        ∏ k : Fin N, ∑ x : Fin T → Fin a,
          histPinLaw (fun ℓ' => ∏ t : Fin T, laws t (ℓ' t)) i j ℓ k x := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        exact @sum_pi_factor (Fin N) (Fin T → Fin a) _ _ _
          (fun k x => histPinLaw (fun ℓ' => ∏ t : Fin T, laws t (ℓ' t)) i j ℓ k x)
    _ = ∑ ℓ : Fin T → Fin a,
        (∏ t : Fin T, laws t (ℓ t)) * (∏ t : Fin T, laws t (ℓ t)) := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [histPinLaw_prod _ hm1 i j hij]
    _ = ∏ t : Fin T, ∑ x : Fin a, laws t x * laws t x := by
        have h5 : (∑ ℓ : Fin T → Fin a,
            (∏ t : Fin T, laws t (ℓ t)) * (∏ t : Fin T, laws t (ℓ t)))
            = ∑ ℓ : Fin T → Fin a, ∏ t : Fin T, laws t (ℓ t) * laws t (ℓ t) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [← Finset.prod_mul_distrib]
        rw [h5]
        exact @sum_pi_factor (Fin T) (Fin a) _ _ _ (fun t x => laws t x * laws t x)

/-- **Union bound**: the bad mass is at most `C(N,2)` times the product of the
per-pass collision probabilities.

The pair set is written as a product of two `Fin N` universes rather than as a
filter of `Finset.univ : Finset (Fin N × Fin N)`: with a symbolic `N`, whnf of
the product-type `Fintype` instance churns far past the heartbeat budget during
unification, while `Finset.product` needs no such instance. -/
theorem histBadMass_le_pair_collision (laws : Fin T → Fin a → Rat)
    (hnonneg : ∀ t x, 0 ≤ laws t x) (htotal : ∀ t, ∑ x, laws t x = 1) :
    histBadMass (N := N) laws
      ≤ (Nat.choose N 2 : Rat) * ∏ t : Fin T, ∑ x : Fin a, laws t x * laws t x := by
  have hcard : (((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
      (fun p => p.1 < p.2)).card = Nat.choose N 2 := by
    have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin N)))
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hpoint : ∀ h : Fin N → Fin T → Fin a,
      (if histGood h then (0:Rat) else histLawMass laws h)
      ≤ ∑ p ∈ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
          (fun p => p.1 < p.2),
        (if h p.1 = h p.2 then histLawMass laws h else 0) := by
    intro h
    have hnn : ∀ p ∈ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p => p.1 < p.2),
        (0:Rat) ≤ (if h p.1 = h p.2 then histLawMass laws h else 0) := by
      intro p _
      by_cases hc : h p.1 = h p.2
      · rw [ite_eq_left hc]
        exact histLawMass_nonneg laws hnonneg h
      · rw [ite_eq_right hc]
    by_cases hG : histGood h
    · rw [ite_eq_left hG]
      exact Finset.sum_nonneg hnn
    · have hcoll : ∃ u v : Fin N, u ≠ v ∧ h u = h v := by
        by_contra hnc
        apply hG
        intro a_ b hab hh
        exact hnc ⟨a_, b, hab, hh⟩
      obtain ⟨u, v, huv, heq⟩ := hcoll
      rw [ite_eq_right hG]
      rcases lt_or_lt_iff_ne.mpr huv with hlt | hlt
      · have hmem : (u, v) ∈ ((Finset.univ : Finset (Fin N)) ×ˢ
            (Finset.univ : Finset (Fin N))).filter (fun p => p.1 < p.2) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩
        have hsingle : (if h u = h v then histLawMass laws h else 0)
            = ∑ p ∈ ({(u, v)} : Finset (Fin N × Fin N)),
              (if h p.1 = h p.2 then histLawMass laws h else 0) := by
          rw [Finset.sum_singleton]
        have hstep : (∑ p ∈ ({(u, v)} : Finset (Fin N × Fin N)),
              (if h p.1 = h p.2 then histLawMass laws h else 0))
            ≤ ∑ p ∈ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
              (fun p => p.1 < p.2),
              (if h p.1 = h p.2 then histLawMass laws h else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.singleton_subset_iff.mpr hmem)
            (fun p hp _ => hnn p hp)
        calc (histLawMass laws h)
            = (if h u = h v then histLawMass laws h else 0) := (ite_eq_left heq).symm
          _ = ∑ p ∈ ({(u, v)} : Finset (Fin N × Fin N)),
              (if h p.1 = h p.2 then histLawMass laws h else 0) := hsingle
          _ ≤ ∑ p ∈ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
              (fun p => p.1 < p.2),
              (if h p.1 = h p.2 then histLawMass laws h else 0) := hstep
      · have hmem : (v, u) ∈ ((Finset.univ : Finset (Fin N)) ×ˢ
            (Finset.univ : Finset (Fin N))).filter (fun p => p.1 < p.2) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩
        have hsingle : (if h v = h u then histLawMass laws h else 0)
            = ∑ p ∈ ({(v, u)} : Finset (Fin N × Fin N)),
              (if h p.1 = h p.2 then histLawMass laws h else 0) := by
          rw [Finset.sum_singleton]
        have hstep : (∑ p ∈ ({(v, u)} : Finset (Fin N × Fin N)),
              (if h p.1 = h p.2 then histLawMass laws h else 0))
            ≤ ∑ p ∈ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
              (fun p => p.1 < p.2),
              (if h p.1 = h p.2 then histLawMass laws h else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.singleton_subset_iff.mpr hmem)
            (fun p hp _ => hnn p hp)
        calc (histLawMass laws h)
            = (if h v = h u then histLawMass laws h else 0) := (ite_eq_left heq.symm).symm
          _ = ∑ p ∈ ({(v, u)} : Finset (Fin N × Fin N)),
              (if h p.1 = h p.2 then histLawMass laws h else 0) := hsingle
          _ ≤ ∑ p ∈ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
              (fun p => p.1 < p.2),
              (if h p.1 = h p.2 then histLawMass laws h else 0) := hstep
  calc histBadMass (N := N) laws
      = ∑ h : Fin N → Fin T → Fin a,
        (if histGood h then (0:Rat) else histLawMass laws h) := rfl
    _ ≤ ∑ h : Fin N → Fin T → Fin a,
        ∑ p ∈ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
          (fun p => p.1 < p.2),
          (if h p.1 = h p.2 then histLawMass laws h else 0) :=
        Finset.sum_le_sum fun h _ => hpoint h
    _ = ∑ p ∈ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p => p.1 < p.2),
        ∑ h : Fin N → Fin T → Fin a,
          (if h p.1 = h p.2 then histLawMass laws h else 0) := Finset.sum_comm
    _ = ∑ p ∈ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p => p.1 < p.2),
        ∏ t : Fin T, ∑ x : Fin a, laws t x * laws t x := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpl : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        exact histPairCollision_eq laws htotal p.1 p.2 (ne_of_lt hpl)
    _ = (((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p => p.1 < p.2)).card
        • ∏ t : Fin T, ∑ x : Fin a, laws t x * laws t x := Finset.sum_const _
    _ = (Nat.choose N 2 : Rat) * ∏ t : Fin T, ∑ x : Fin a, laws t x * laws t x := by
        rw [hcard, nsmul_eq_mul]

end PairCollision

section TVBound

variable {N T a : Nat}

-- Classical decidability fallback for this section (same rationale as in
-- `FiberUniform`/`PairCollision`: a *targeted* `Decidable (histGood h)`
-- instance lets Mathlib's real Pi-decidability instance win for equality
-- conditions, and `simp`'s `decide` path then evaluates
-- `Finset.univ : Finset (Fin T)` for symbolic `T` — an unbounded whnf loop).
noncomputable local instance (priority := 1000) (p : Prop) : Decidable p :=
  Classical.propDecidable _

theorem histGMass_nonneg (laws : Fin T → Fin a → Rat)
    (hnonneg : ∀ t x, 0 ≤ laws t x) : 0 ≤ histGMass (N := N) laws := by
  simp only [histGMass]
  refine Finset.sum_nonneg fun h _ => ?_
  by_cases hc : histGood h
  · rw [ite_eq_left hc]
    exact histLawMass_nonneg laws hnonneg h
  · rw [ite_eq_right hc]

theorem histBadMass_nonneg (laws : Fin T → Fin a → Rat)
    (hnonneg : ∀ t x, 0 ≤ laws t x) : 0 ≤ histBadMass (N := N) laws := by
  simp only [histBadMass]
  refine Finset.sum_nonneg fun h _ => ?_
  by_cases hc : histGood h
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc]
    exact histLawMass_nonneg laws hnonneg h

/-- Fiber split: the mass of histories whose fold permutation is `τ` is the sum
of the good and bad fiber masses. -/
theorem histFiberMass_split (laws : Fin T → Fin a → Rat)
    (τ : Equiv.Perm (Fin N)) :
    (∑ h : Fin N → Fin T → Fin a,
      if histPermOfFold h = τ then histLawMass laws h else 0)
    = histGoodFiberMass laws τ + histBadFiberMass laws τ := by
  have hpt : ∀ h : Fin N → Fin T → Fin a,
      (if histPermOfFold h = τ then histLawMass laws h else 0)
      = (if histGood h ∧ histPermOfFold h = τ then histLawMass laws h else 0)
        + (if ¬ histGood h ∧ histPermOfFold h = τ then histLawMass laws h else 0) := by
    intro h
    by_cases hG : histGood h <;> simp [hG]
  rw [Finset.sum_congr rfl (fun h _ => hpt h)]
  simp only [histGoodFiberMass, histBadFiberMass]
  exact Finset.sum_add_distrib

/-- **TV bound**: the rank law of the history product pushed through the actual
stable-sort fold is within the bad mass of the uniform law on `Perm (Fin N)`.
The good part of the law is exactly uniform (fiber exchangeability), so only
the bad histories contribute. -/
theorem histRankLaw_tv_le_badMass (ha : 0 < a) (laws : Fin T → Fin a → Rat)
    (hnonneg : ∀ t x, 0 ≤ laws t x) (htotal : ∀ t, ∑ x, laws t x = 1) :
    Dist.tv ((histLaw laws hnonneg htotal).map histPermOfFold)
        (GSR.uniformDist (Equiv.Perm (Fin N))) ≤ histBadMass (N := N) laws := by
  have hmassp : ∀ τ : Equiv.Perm (Fin N),
      Dist.mass ((histLaw laws hnonneg htotal).map histPermOfFold) τ
        = histGoodFiberMass laws τ + histBadFiberMass laws τ := by
    intro τ
    rw [Dist.map_mass_eq_univ_fiber]
    simp only [mass_histLaw]
    rw [histFiberMass_split]
  have hmassu : ∀ τ : Equiv.Perm (Fin N),
      Dist.mass (GSR.uniformDist (Equiv.Perm (Fin N))) τ = (Nat.factorial N : Rat)⁻¹ := by
    intro τ
    rw [GSR.mass_uniformDist, Fintype.card_perm, Fintype.card_fin]
  have hpoint : ∀ τ : Equiv.Perm (Fin N),
      abs (Dist.mass ((histLaw laws hnonneg htotal).map histPermOfFold) τ
        - Dist.mass (GSR.uniformDist (Equiv.Perm (Fin N))) τ)
      ≤ histBadFiberMass laws τ
        + histBadMass (N := N) laws * (Nat.factorial N : Rat)⁻¹ := by
    intro τ
    have hB : 0 ≤ histBadFiberMass laws τ := histBadFiberMass_nonneg laws hnonneg τ
    have hc : (0 : Rat) ≤ histBadMass (N := N) laws * (Nat.factorial N : Rat)⁻¹ :=
      mul_nonneg (histBadMass_nonneg laws hnonneg)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hkey : histGoodFiberMass laws τ + histBadFiberMass laws τ
        - (Nat.factorial N : Rat)⁻¹
        = histBadFiberMass laws τ - histBadMass (N := N) laws * (Nat.factorial N : Rat)⁻¹ := by
      rw [histGoodFiberMass_eq_div ha laws τ]
      have hsum : histGMass (N := N) laws + histBadMass (N := N) laws = 1 :=
        histGMass_add_histBadMass laws htotal
      have h2 : histGMass (N := N) laws - 1 = -histBadMass (N := N) laws := by
        linarith
      calc histGMass (N := N) laws * (Nat.factorial N : Rat)⁻¹
            + histBadFiberMass laws τ - (Nat.factorial N : Rat)⁻¹
          = histBadFiberMass laws τ
            + (histGMass (N := N) laws - 1) * (Nat.factorial N : Rat)⁻¹ := by ring
        _ = histBadFiberMass laws τ + (-histBadMass (N := N) laws)
            * (Nat.factorial N : Rat)⁻¹ := by rw [h2]
        _ = histBadFiberMass laws τ - histBadMass (N := N) laws
            * (Nat.factorial N : Rat)⁻¹ := by ring
    rw [hmassp τ, hmassu τ, hkey]
    rcases le_total (histBadFiberMass laws τ)
        (histBadMass (N := N) laws * (Nat.factorial N : Rat)⁻¹) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
  have hne : (Nat.factorial N : Rat) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc Dist.tv ((histLaw laws hnonneg htotal).map histPermOfFold)
        (GSR.uniformDist (Equiv.Perm (Fin N)))
      = (1 / 2 : Rat) * ∑ τ : Equiv.Perm (Fin N),
        abs (Dist.mass ((histLaw laws hnonneg htotal).map histPermOfFold) τ
          - Dist.mass (GSR.uniformDist (Equiv.Perm (Fin N))) τ) := rfl
    _ ≤ (1 / 2 : Rat) * ∑ τ : Equiv.Perm (Fin N),
        (histBadFiberMass laws τ
          + histBadMass (N := N) laws * (Nat.factorial N : Rat)⁻¹) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => hpoint τ)
          (by norm_num)
    _ = (1 / 2 : Rat) * (∑ τ : Equiv.Perm (Fin N), histBadFiberMass laws τ
        + ∑ τ : Equiv.Perm (Fin N),
          histBadMass (N := N) laws * (Nat.factorial N : Rat)⁻¹) := by
        rw [Finset.sum_add_distrib]
    _ = (1 / 2 : Rat) * (histBadMass (N := N) laws
        + Fintype.card (Equiv.Perm (Fin N)) •
          (histBadMass (N := N) laws * (Nat.factorial N : Rat)⁻¹)) := by
        rw [histBadFiberMass_sum, Finset.sum_const, Finset.card_univ]
    _ = (1 / 2 : Rat) * (histBadMass (N := N) laws + histBadMass (N := N) laws) := by
        rw [Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
          mul_inv_cancel₀ hne, mul_one]
    _ = histBadMass (N := N) laws := by ring

end TVBound

section Consumers

variable {a : Nat}

/-- The per-pass label laws of a list of pass laws, indexed by pass. -/
def histLaws (pList : List (Fin a → Rat)) : Fin pList.length → Fin a → Rat :=
  fun t x => pList.get t x

theorem histLaws_nonneg (pList : List (Fin a → Rat))
    (hp : ∀ p ∈ pList, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1)
    (t : Fin pList.length) (x : Fin a) : 0 ≤ histLaws pList t x :=
  (hp (pList.get t) (by
    rw [List.get_eq_getElem]
    exact List.getElem_mem t.isLt)).1 x

theorem histLaws_total (pList : List (Fin a → Rat))
    (hp : ∀ p ∈ pList, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1)
    (t : Fin pList.length) : ∑ x : Fin a, histLaws pList t x = 1 :=
  (hp (pList.get t) (by
    rw [List.get_eq_getElem]
    exact List.getElem_mem t.isLt)).2

/-- **O1** — the multi-pass biased rank law: the iid history-product law pushed
forward through the fold permutation of the actual stable sorts. -/
noncomputable def biasedMultiRankLaw (_ha : 0 < a) (pList : List (Fin a → Rat))
    (hp : ∀ p ∈ pList, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) (N : Nat) (_hn : 0 < N) :
    Dist (Equiv.Perm (Fin N)) :=
  (histLaw (histLaws pList) (histLaws_nonneg pList hp) (histLaws_total pList hp)).map
    histPermOfFold

/-- The totalized rank law of the iid history product: the same pushforward,
defined without a normalization hypothesis (the history law is totalized on the
list hypothesis, falling back to a point mass otherwise). -/
noncomputable def biasedHistoryRankLaw (_ha : 0 < a) (pList : List (Fin a → Rat))
    (N : Nat) (_hn : 0 < N) : Dist (Equiv.Perm (Fin N)) :=
  if hhp : ∀ p ∈ pList, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 then
    (histLaw (histLaws pList) (histLaws_nonneg pList hhp)
      (histLaws_total pList hhp)).map histPermOfFold
  else
    Dist.pointMass (1 : Equiv.Perm (Fin N))

/-- **O1** — the pair-collision product `∏_t Σ_a p_t(a)²`, including
zero-probability labels. -/
def biasedCollisionProd (pList : List (Fin a → Rat)) : Rat :=
  ∏ t : Fin pList.length, ∑ x : Fin a, histLaws pList t x * histLaws pList t x

/-- **O1** — the fixed-pair collision probability: the mass of history
timelines that coincide in every pass. -/
def biasedPairCollisionProb (pList : List (Fin a → Rat)) : Rat :=
  ∑ ℓ : Fin pList.length → Fin a,
    ∏ t : Fin pList.length, histLaws pList t (ℓ t) * histLaws pList t (ℓ t)

/-- **O1** — the fixed-pair collision probability equals the collision product
(independence across passes, including zero-probability labels). -/
theorem biasedCollision_prob {pList : List (Fin a → Rat)} :
    biasedPairCollisionProb pList = biasedCollisionProd pList :=
  @sum_pi_factor (Fin pList.length) (Fin a) _ _ _
    (fun t x => histLaws pList t x * histLaws pList t x)

/-- **O1** — composition identity (totalized form): the multi-pass rank law
equals the totalized rank law of the iid history product. This identity is
*definitional* — both sides are the history-product pushforward — so on its own
it carries no sequential content. The substantive correspondence to an
*independently specified* sequential process (iterating the actual stable sorts
with a fresh biased label draw per pass, via `histRankStepKernel`) is the bridge
theorem `histSeqRankLaw_eq_map_histPermOfFold` in the `SequentialBridge`
section: `histSeqRankLaw N a ha hn T laws hnn htot =
(histLaw laws hnn htot).map (fun h => histPermOfFold h)`. -/
theorem biasedHistories_comp_pullLaw (_ha : 0 < a) (pList : List (Fin a → Rat))
    (hp : ∀ p ∈ pList, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) (N : Nat) (_hn : 0 < N) :
    biasedMultiRankLaw _ha pList hp N _hn = biasedHistoryRankLaw _ha pList N _hn := by
  have hred : biasedHistoryRankLaw _ha pList N _hn
      = (histLaw (histLaws pList) (histLaws_nonneg pList hp)
        (histLaws_total pList hp)).map histPermOfFold :=
    dite_eq_left hp
  rw [hred]
  rfl

/-- **O1** — TV bound by the collision union bound: `TV ≤ bad mass ≤
min(1, choose(N,2) · ∏_t Σ_a p_t(a)²)`. -/
theorem biasedRankLaw_tv_le_collision (ha : 0 < a) (pList : List (Fin a → Rat))
    (hp : ∀ p ∈ pList, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) (N : Nat) (_hn : 0 < N) :
    Dist.tv (biasedMultiRankLaw ha pList hp N _hn)
        (GSR.uniformDist (Equiv.Perm (Fin N)))
      ≤ min (1 : Rat) ((N.choose 2 : Rat) * biasedCollisionProd pList) := by
  have hlaw : biasedMultiRankLaw ha pList hp N _hn
      = (histLaw (histLaws pList) (histLaws_nonneg pList hp)
        (histLaws_total pList hp)).map histPermOfFold := rfl
  have hprod : biasedCollisionProd pList
      = ∏ t : Fin pList.length, ∑ x : Fin a, histLaws pList t x * histLaws pList t x := rfl
  rw [hlaw]
  refine le_min ?_ ?_
  · exact Dist.tv_le_one _ _
  · calc Dist.tv ((histLaw (histLaws pList) (histLaws_nonneg pList hp)
          (histLaws_total pList hp)).map histPermOfFold)
          (GSR.uniformDist (Equiv.Perm (Fin N)))
        ≤ histBadMass (N := N) (histLaws pList) :=
          histRankLaw_tv_le_badMass ha (histLaws pList)
            (histLaws_nonneg pList hp) (histLaws_total pList hp)
      _ ≤ (Nat.choose N 2 : Rat) * ∏ t : Fin pList.length,
          ∑ x : Fin a, histLaws pList t x * histLaws pList t x :=
          histBadMass_le_pair_collision (histLaws pList)
            (histLaws_nonneg pList hp) (histLaws_total pList hp)
      _ = (N.choose 2 : Rat) * biasedCollisionProd pList := by
          rw [hprod]

end Consumers

section SequentialBridge
/-! ## The independently specified sequential construction (O1 bridge)

The `Consumers` section defines `biasedMultiRankLaw` as the history-product law
pushed through the fold permutation. That pushforward is a *closed form*: the
sequential content — iterating the actual stable sorts, drawing a fresh
per-position label vector at each pass — was not independently specified, so
any identity between a "sequential" side and this pushforward would be
reflexivity. This section supplies the missing independent side:

* `histSortStepPerm` — one actual stable-sort step as a permutation of cards,
  given card-indexed fresh labels and the current card-to-position permutation;
* `histSortStepPerm_eq_rankEquiv_mul` — the reindexing identity
  `sortStep ℓ σ = rankEquiv (ℓ ∘ σ⁻¹) * σ`: substituting `j = σ⁻¹ q` in the
  rank count turns the pass key into the production GSR key of the pulled-back
  labels;
* `biasedLabels_map_precompEquiv` — **conditional preservation**: for a fixed
  card-to-position permutation `S`, the fresh position-label vector `L` induces
  the card-label vector `L ∘ S = precompEquiv S L`, and this reindexing
  preserves the biased product law (via `biasedLabels_mass` and permutation
  reindexing of the finite product);
* `histRankStepKernel` — the per-pass kernel: draw `L ~ biasedLabels`, pull it
  back through the current permutation, apply the actual sort step;
* `histSeqRankLaw` — the sequential law: `FiniteKernel.apply` iteration of the
  per-pass kernels, starting from the identity deck permutation;
* `histSeqRankLaw_eq_map_histPermOfFold` — the bridge: the sequential law
  equals the history-product pushforward (induction over the passes);
* `histDeckMass` / `histPermOfFold_eq_iff` / `histDeckMass_eq_mass_map` — the
  computable deck mass: the pointwise reformulation of the pushforward mass
  via `histFoldPos`, which makes the fixture mass and total-variation pins in
  the acceptance consumer kernel-computable (the deck-level masses route
  through the noncomputable fold permutation, so a computable restatement is
  needed for evaluation).
-/

/-- **The actual one-pass sort step as a permutation.** Given card-indexed
fresh labels `ℓ` and the current card-to-position permutation `σ`, the new
position of card `i` is the rank of its pass key `(ℓ i).val * N + (σ i).val`
(the actual stable-sort step of `histPassStep`, packaged as a permutation). -/
noncomputable def histSortStepPerm (N a : Nat) (ℓ : Fin N → Fin a)
    (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective
    (fun i => Fin.mk (histPassStep N ℓ (fun j => (σ j).val) i) (keyRankVal_lt N i))
    ⟨fun _i _j hij =>
      keyRankVal_injective N
        (histPassKey_injective N (fun i => (σ i).isLt)
          (fun _ _ hij => σ.injective (Fin.val_injective hij)))
        _i _j (congrArg Fin.val hij),
     Finite.surjective_of_injective
       (fun _i _j hij =>
         keyRankVal_injective N
           (histPassKey_injective N (fun i => (σ i).isLt)
             (fun _ _ hij => σ.injective (Fin.val_injective hij)))
           _i _j (congrArg Fin.val hij))⟩

/-- Pointwise unfolding of the sort-step permutation. -/
theorem histSortStepPerm_apply (N a : Nat) (ℓ : Fin N → Fin a) (σ : Equiv.Perm (Fin N))
    (i : Fin N) :
    histSortStepPerm N a ℓ σ i
      = Fin.mk (histPassStep N ℓ (fun j => (σ j).val) i) (keyRankVal_lt N i) :=
  rfl

/-- **The reindexing identity.** The actual sort step with card-indexed labels
`ℓ` and current positions `σ` equals the production GSR sorted-key permutation
of the *pulled-back* labels `ℓ ∘ σ⁻¹`, postcomposed with `σ`: substituting
`j = σ⁻¹ q` in the rank count, the pass key `(ℓ j).val * N + (σ j).val` becomes
the GSR key `(ℓ (σ⁻¹ q)).val * N + q`. -/
theorem histSortStepPerm_eq_rankEquiv_mul (N a : Nat) (hn : 0 < N) (ℓ : Fin N → Fin a)
    (σ : Equiv.Perm (Fin N)) :
    histSortStepPerm N a ℓ σ = rankEquiv N a hn (ℓ ∘ σ.symm) * σ := by
  have hcard : ∀ i : Fin N,
      (keyBelowSet N (fun j => (ℓ j).val * N + (σ j).val) i).card
        = (keyBelow N a (ℓ ∘ σ.symm) (σ i)).card := by
    intro i
    apply Finset.card_bij (fun (j : Fin N) _ => σ j)
    · intro j hj
      have hj' : (ℓ j).val * N + (σ j).val < (ℓ i).val * N + (σ i).val := by
        simp only [keyBelowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj
      simp only [keyBelow]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [keyNat, Function.comp_apply, Equiv.symm_apply_apply]
      exact hj'
    · intro j₁ _ j₂ _ h
      exact σ.injective h
    · intro k hk
      refine ⟨σ.symm k, ?_, Equiv.apply_symm_apply σ k⟩
      have hk' : (ℓ (σ.symm k)).val * N + k.val < (ℓ i).val * N + (σ i).val := by
        simp only [keyBelow] at hk
        rw [Finset.mem_filter] at hk
        obtain ⟨_, hk⟩ := hk
        simp only [keyNat, Function.comp_apply, Equiv.symm_apply_apply] at hk
        exact hk
      simp only [keyBelowSet]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Equiv.apply_symm_apply]
      exact hk'
  apply Equiv.ext
  intro i
  have hL : histSortStepPerm N a ℓ σ i
      = Fin.mk (keyRankVal N (fun j => (ℓ j).val * N + (σ j).val) i) (keyRankVal_lt N i) :=
    rfl
  have hR : (rankEquiv N a hn (ℓ ∘ σ.symm) * σ) i
      = Fin.mk (rankVal N a (ℓ ∘ σ.symm) (σ i)) (rankVal_lt_n N a hn (ℓ ∘ σ.symm) (σ i)) := by
    rw [perm_mul_eq_trans_flip, Equiv.trans_apply]
    rfl
  rw [hL, hR]
  refine Fin.val_injective ?_
  show (keyBelowSet N (fun j => (ℓ j).val * N + (σ j).val) i).card
      = (keyBelow N a (ℓ ∘ σ.symm) (σ i)).card
  exact hcard i

/-- **Conditional preservation of the biased product law.** For a fixed
card-to-position permutation `S`, the fresh position-label vector `L` induces
the card-label vector `L ∘ S` (via `BinaryStableSort.precompEquiv`), and this
reindexing preserves the biased product law: the pushforward of
`biasedLabels` along `precompEquiv S` is `biasedLabels` itself. -/
theorem biasedLabels_map_precompEquiv (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < N)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) (S : Equiv.Perm (Fin N)) :
    (biasedLabels p ha hn hp_nonneg hp_total).map
        (BinaryStableSort.precompEquiv N a S)
      = biasedLabels p ha hn hp_nonneg hp_total := by
  ext ℓ'
  change Dist.mass ((biasedLabels p ha hn hp_nonneg hp_total).map
      (BinaryStableSort.precompEquiv N a S)) ℓ'
    = Dist.mass (biasedLabels p ha hn hp_nonneg hp_total) ℓ'
  rw [Dist.map_mass_eq_univ_fiber, biasedLabels_mass]
  -- The fiber `{L | L ∘ S = ℓ'}` is the singleton `{ℓ' ∘ S⁻¹}`; collapse the sum.
  have hcollapse : (∑ L : Fin N → Fin a,
      (if BinaryStableSort.precompEquiv N a S L = ℓ'
        then (∏ i, p (L i)) else 0))
      = ∏ i, p (ℓ' i) := by
    rw [Finset.sum_eq_single_of_mem (ℓ' ∘ S.symm) (Finset.mem_univ _)]
    · -- value at L = ℓ' ∘ S⁻¹: precomp S (ℓ' ∘ S⁻¹) = ℓ', and the product reindexes
      have hpre : BinaryStableSort.precompEquiv N a S (ℓ' ∘ S.symm) = ℓ' := by
        funext j
        show (ℓ' ∘ S.symm) (S j) = ℓ' j
        rw [Function.comp_apply, Equiv.symm_apply_apply]
      rw [ite_eq_left hpre]
      -- ∏ i, p ((ℓ' ∘ S⁻¹) i) = ∏ i, p (ℓ' (S⁻¹ i)) = ∏ q, p (ℓ' q)
      have hprod : (∏ i : Fin N, p ((ℓ' ∘ S.symm) i)) = ∏ i : Fin N, p (ℓ' i) := by
        have := Equiv.prod_comp S.symm (fun i => p (ℓ' i))
        -- ∏ i, f (S.symm i) = ∏ i, f i
        simpa [Function.comp_apply] using this
      exact hprod
    · intro L _ hL
      rw [ite_eq_right]
      intro hpre
      apply hL
      -- L ∘ S = ℓ' → L = ℓ' ∘ S⁻¹ (evaluate at S⁻¹ j)
      funext j
      have h2 : (BinaryStableSort.precompEquiv N a S L) (S.symm j) = L j := by
        show L (S (S.symm j)) = L j
        rw [Equiv.apply_symm_apply]
      rw [← h2, Function.comp_apply]
      exact congrFun hpre (S.symm j)
  exact hcollapse

/-- **The per-pass rank kernel.** Given the current card-to-position permutation
`σ`, draw a fresh position-label vector `L ~ biasedLabels(p)` (independent of
the current deck), induce the card-label vector `L ∘ σ` (via
`BinaryStableSort.precompEquiv`), and apply the actual stable-sort step
`histSortStepPerm`. -/
noncomputable def histRankStepKernel (N a : Nat) (ha : 0 < a) (hn : 0 < N)
    (p : Fin a → Rat) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    FiniteKernel (Equiv.Perm (Fin N)) (Equiv.Perm (Fin N)) :=
  fun σ => (biasedLabels p ha hn hp_nonneg hp_total).map
    (fun L => histSortStepPerm N a (BinaryStableSort.precompEquiv N a σ L) σ)

/-- **Card-label form of the per-pass kernel.** Equivalently: draw a fresh
*card-indexed* label vector `u ~ biasedLabels(p)` and apply the sort step
directly (no pullback through `σ`). The two forms agree because pulling labels
back through a fixed permutation preserves the biased product law
(`biasedLabels_map_precompEquiv`). -/
theorem histRankStepKernel_eq_cardForm (N a : Nat) (ha : 0 < a) (hn : 0 < N)
    (p : Fin a → Rat) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1)
    (σ : Equiv.Perm (Fin N)) :
    histRankStepKernel N a ha hn p hp_nonneg hp_total σ
      = (biasedLabels p ha hn hp_nonneg hp_total).map (fun u => histSortStepPerm N a u σ) := by
  show (biasedLabels p ha hn hp_nonneg hp_total).map
      ((fun u => histSortStepPerm N a u σ) ∘ BinaryStableSort.precompEquiv N a σ)
    = (biasedLabels p ha hn hp_nonneg hp_total).map (fun u => histSortStepPerm N a u σ)
  rw [Convexity.StdSimplex.map_comp']
  show ((biasedLabels p ha hn hp_nonneg hp_total).map (BinaryStableSort.precompEquiv N a σ)).map
      (fun u => histSortStepPerm N a u σ)
    = (biasedLabels p ha hn hp_nonneg hp_total).map (fun u => histSortStepPerm N a u σ)
  rw [biasedLabels_map_precompEquiv p ha hn hp_nonneg hp_total σ]

/-- **The sequential law of iterated rank shuffles.** Start from the identity
deck permutation; at each pass `t`, draw a fresh position-label vector
`L_t ~ biasedLabels(p_t)`, independently of the current deck, and apply the
actual stable-sort step `histSortStepPerm`. This is the `FiniteKernel.apply`
iteration of `histRankStepKernel` — an independently specified sequential
process, not a pushforward of any history-product law. -/
noncomputable def histSeqRankLaw (N a : Nat) (ha : 0 < a) (hn : 0 < N) :
    (T : Nat) → (laws : Fin T → Fin a → Rat)
      → (∀ t x, 0 ≤ laws t x) → (∀ t, ∑ x, laws t x = 1)
      → Dist (Equiv.Perm (Fin N))
  | 0, _, _, _ => Dist.pointMass 1
  | T + 1, laws, hnn, htot =>
    FiniteKernel.apply
      (histSeqRankLaw N a ha hn T (fun t => laws (Fin.castSucc t))
        (fun t x => hnn (Fin.castSucc t) x) (fun t => htot (Fin.castSucc t)))
      (histRankStepKernel N a ha hn (laws (Fin.last T)) (fun x => hnn (Fin.last T) x)
        (htot (Fin.last T)))

/-- The sequential law with no passes is the identity deck permutation. -/
theorem histSeqRankLaw_zero (N a : Nat) (ha : 0 < a) (hn : 0 < N)
    (laws : Fin 0 → Fin a → Rat) (hnn : ∀ t x, 0 ≤ laws t x)
    (htot : ∀ t, ∑ x, laws t x = 1) :
    histSeqRankLaw N a ha hn 0 laws hnn htot = Dist.pointMass 1 := rfl

/-- The sequential law unfolds one pass at a time. -/
theorem histSeqRankLaw_succ (N a : Nat) (ha : 0 < a) (hn : 0 < N)
    (T : Nat) (laws : Fin (T + 1) → Fin a → Rat)
    (hnn : ∀ t x, 0 ≤ laws t x) (htot : ∀ t, ∑ x, laws t x = 1) :
    histSeqRankLaw N a ha hn (T + 1) laws hnn htot
      = FiniteKernel.apply
          (histSeqRankLaw N a ha hn T (fun t => laws (Fin.castSucc t))
            (fun t x => hnn (Fin.castSucc t) x) (fun t => htot (Fin.castSucc t)))
          (histRankStepKernel N a ha hn (laws (Fin.last T)) (fun x => hnn (Fin.last T) x)
            (htot (Fin.last T))) := rfl

/-- **History split.** A history of `T+1` passes splits into its prefix (the
first `T` passes) and the final-pass label vector; the inverse glues a prefix
and a final vector back together coordinatewise. -/
def histSplitEquiv (N T a : Nat) :
    (Fin N → Fin (T + 1) → Fin a)
      ≃ (Fin N → Fin T → Fin a) × (Fin N → Fin a) where
  toFun h := (fun i => h i ∘ Fin.castSucc, fun i => h i (Fin.last T))
  invFun uℓ i t :=
    if hlt : t.val < T then uℓ.1 i ⟨t.val, hlt⟩ else uℓ.2 i
  left_inv h := by
    funext i t
    show (if hlt : t.val < T
        then (fun i => h i ∘ Fin.castSucc) i ⟨t.val, hlt⟩
        else (fun i => h i (Fin.last T)) i) = h i t
    split
    · rename_i hlt
      show h i (Fin.castSucc ⟨t.val, hlt⟩) = h i t
      congr 1
    · rename_i hneg
      have ht : t = Fin.last T := by
        refine Fin.ext ?_
        show t.val = T
        omega
      rw [ht]
  right_inv uℓ := by
    refine Prod.ext ?_ ?_
    · funext i t
      show (if hlt : (Fin.castSucc t).val < T
          then uℓ.1 i ⟨(Fin.castSucc t).val, hlt⟩ else uℓ.2 i) = uℓ.1 i t
      split
      · congr 1
      · rename_i hneg
        exfalso
        exact absurd t.isLt hneg
    · funext i
      show (if hlt : (Fin.last T).val < T
          then uℓ.1 i ⟨(Fin.last T).val, hlt⟩ else uℓ.2 i) = uℓ.2 i
      split
      · rename_i hneg
        exfalso
        have hval : (Fin.last T).val = T := rfl
        omega
      · rfl

/-- The split inverse reads the prefix at `castSucc` coordinates. -/
theorem histSplitEquiv_invFun_castSucc (N T a : Nat)
    (uℓ : (Fin N → Fin T → Fin a) × (Fin N → Fin a)) (i : Fin N) (t : Fin T) :
    (histSplitEquiv N T a).invFun uℓ i (Fin.castSucc t) = uℓ.1 i t := by
  show (if hlt : (Fin.castSucc t).val < T
      then uℓ.1 i ⟨(Fin.castSucc t).val, hlt⟩ else uℓ.2 i) = uℓ.1 i t
  split
  · congr 1
  · rename_i hneg
    exfalso
    exact absurd t.isLt hneg

/-- The split inverse reads the final pass at `Fin.last`. -/
theorem histSplitEquiv_invFun_last (N T a : Nat)
    (uℓ : (Fin N → Fin T → Fin a) × (Fin N → Fin a)) (i : Fin N) :
    (histSplitEquiv N T a).invFun uℓ i (Fin.last T) = uℓ.2 i := by
  show (if hlt : (Fin.last T).val < T
      then uℓ.1 i ⟨(Fin.last T).val, hlt⟩ else uℓ.2 i) = uℓ.2 i
  split
  · rename_i hneg
    exfalso
    have hval : (Fin.last T).val = T := rfl
    omega
  · rfl

/-- The split inverse reads the prefix at `castSucc` coordinates (statement in
terms of `Equiv.symm`, for reindexing sums). -/
theorem histSplitEquiv_symm_apply_castSucc (N T a : Nat)
    (uℓ : (Fin N → Fin T → Fin a) × (Fin N → Fin a)) (i : Fin N) (t : Fin T) :
    (histSplitEquiv N T a).symm uℓ i (Fin.castSucc t) = uℓ.1 i t :=
  histSplitEquiv_invFun_castSucc N T a uℓ i t

/-- The split inverse reads the final pass at `Fin.last` (statement in terms of
`Equiv.symm`, for reindexing sums). -/
theorem histSplitEquiv_symm_apply_last (N T a : Nat)
    (uℓ : (Fin N → Fin T → Fin a) × (Fin N → Fin a)) (i : Fin N) :
    (histSplitEquiv N T a).symm uℓ i (Fin.last T) = uℓ.2 i :=
  histSplitEquiv_invFun_last N T a uℓ i

/-- **Fold recursion across the split.** Peeling the final pass off a history
and applying one sort step is the same as folding the prefix and then sorting
by the final-pass labels: `fold(split⁻¹(u, ℓ)) = sortStep ℓ (fold u)`. -/
theorem histPermOfFold_split (N a : Nat) (T : Nat)
    (uℓ : (Fin N → Fin T → Fin a) × (Fin N → Fin a)) :
    histPermOfFold ((histSplitEquiv N T a).symm uℓ)
      = histSortStepPerm N a uℓ.2 (histPermOfFold uℓ.1) := by
  apply Equiv.ext
  intro i
  refine Fin.val_injective ?_
  show histFoldPos N a (T + 1) ((histSplitEquiv N T a).symm uℓ) i
      = histPassStep N uℓ.2 (fun j => (histPermOfFold uℓ.1 j).val) i
  rw [show (fun j => (histPermOfFold uℓ.1 j).val) = histFoldPos N a T uℓ.1 from by
        funext j
        rfl]
  show histFoldPos N a (T + 1) ((histSplitEquiv N T a).invFun uℓ) i
      = histPassStep N uℓ.2 (histFoldPos N a T uℓ.1) i
  simp only [histFoldPos]
  rw [show (fun j => (histSplitEquiv N T a).invFun uℓ j (Fin.last T)) = uℓ.2 from
        funext fun j => histSplitEquiv_invFun_last N T a uℓ j]
  rw [show (fun i t => (histSplitEquiv N T a).invFun uℓ i (Fin.castSucc t)) = uℓ.1 from
        funext fun i => funext fun t => histSplitEquiv_invFun_castSucc N T a uℓ i t]

/-- **Mass split across the history split.** The history-product mass of a
glued history factors into the prefix mass times the final-pass label product. -/
theorem histLawMass_split (N a : Nat) (T : Nat) (laws : Fin (T + 1) → Fin a → Rat)
    (uℓ : (Fin N → Fin T → Fin a) × (Fin N → Fin a)) :
    histLawMass laws ((histSplitEquiv N T a).symm uℓ)
      = histLawMass (fun t => laws (Fin.castSucc t)) uℓ.1
          * ∏ i : Fin N, laws (Fin.last T) (uℓ.2 i) := by
  have hcard : ∀ i : Fin N,
      (∏ t : Fin (T + 1), laws t ((histSplitEquiv N T a).symm uℓ i t))
        = (∏ t : Fin T, laws (Fin.castSucc t) (uℓ.1 i t))
            * laws (Fin.last T) (uℓ.2 i) := by
    intro i
    have hsplit : (∏ t : Fin (T + 1), laws t ((histSplitEquiv N T a).symm uℓ i t))
        = (∏ t : Fin T, laws (Fin.castSucc t) ((histSplitEquiv N T a).symm uℓ i
              (Fin.castSucc t)))
            * laws (Fin.last T) ((histSplitEquiv N T a).symm uℓ i (Fin.last T)) :=
      Fin.prod_univ_castSucc (fun t => laws t ((histSplitEquiv N T a).symm uℓ i t))
    rw [hsplit,
      show (fun t => laws (Fin.castSucc t) ((histSplitEquiv N T a).symm uℓ i
            (Fin.castSucc t)))
        = (fun t => laws (Fin.castSucc t) (uℓ.1 i t)) from
        funext fun t => congrArg (laws (Fin.castSucc t))
          (histSplitEquiv_symm_apply_castSucc N T a uℓ i t),
      histSplitEquiv_symm_apply_last N T a uℓ i]
  show (∏ i : Fin N, ∏ t : Fin (T + 1), laws t ((histSplitEquiv N T a).symm uℓ i t))
      = (∏ i : Fin N, ∏ t : Fin T, laws (Fin.castSucc t) (uℓ.1 i t))
          * ∏ i : Fin N, laws (Fin.last T) (uℓ.2 i)
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hcard i

/-- **Zero-pass bridge.** With no passes, the sequential law is the identity
deck permutation, and the history-product pushforward is too: the history type
is a singleton, every history folds to the identity permutation, and the
history-product mass is `1`. -/
theorem histSeqRankLaw_zero_eq_map_histPermOfFold (N a : Nat) (ha : 0 < a) (hn : 0 < N)
    (laws : Fin 0 → Fin a → Rat) (hnn : ∀ t x, 0 ≤ laws t x)
    (htot : ∀ t, ∑ x, laws t x = 1) :
    histSeqRankLaw N a ha hn 0 laws hnn htot
      = (histLaw laws hnn htot).map (fun h => histPermOfFold h) := by
  rw [histSeqRankLaw_zero N a ha hn laws hnn htot]
  have hfold1 : ∀ h : Fin N → Fin 0 → Fin a, histPermOfFold h = 1 := by
    intro h
    apply Equiv.ext
    intro i
    have h1 : histPermOfFold h i
        = Fin.mk (histFoldPos N a 0 h i) (histFoldPos_lt N a 0 h i) := rfl
    rw [h1]
    refine Fin.ext ?_
    rfl
  have hmass : ∀ h : Fin N → Fin 0 → Fin a,
      Dist.mass (histLaw laws hnn htot) h = 1 := by
    intro h
    rw [mass_histLaw laws hnn htot h]
    have hinner : ∀ i : Fin N, (∏ t : Fin 0, laws t (h i t)) = 1 := by
      intro i
      have hempty : (Finset.univ : Finset (Fin 0)) = ∅ :=
        Finset.card_eq_zero.mp (by rw [Finset.card_univ, Fintype.card_fin])
      rw [hempty, Finset.prod_empty]
    show (∏ i : Fin N, ∏ t : Fin 0, laws t (h i t)) = 1
    simp only [hinner, Finset.prod_const_one]
  have hf : (fun h => histPermOfFold h) = fun _ => (1 : Equiv.Perm (Fin N)) :=
    funext hfold1
  rw [hf]
  ext π
  change Dist.mass (Dist.pointMass (1 : Equiv.Perm (Fin N))) π
      = Dist.mass ((histLaw laws hnn htot).map (fun _ => (1 : Equiv.Perm (Fin N)))) π
  rw [Dist.mass_pointMass, Dist.map_mass_eq_univ_fiber]
  simp only [hmass]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Fin N → Fin 0 → Fin a) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨fun i => fun t => Fin.elim0 t, ?_⟩
    intro y
    funext i t
    exfalso
    exact absurd t.isLt (Nat.not_succ_le_zero t.val)
  rw [hcard]
  simp
  by_cases h : π = (1 : Equiv.Perm (Fin N))
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]

/-- **The bridge theorem.** The sequential law of iterated actual stable-sort
steps equals the history-product pushforward. The mass at `π` is computed
twice: once by unfolding the kernel iteration (induction hypothesis at the
prefix, per-pass kernel fiber, collapse at `j = histPermOfFold h`), and once
by splitting the history and folding — both computations meet at the
split-indexed sum. -/
theorem histSeqRankLaw_eq_map_histPermOfFold (N a : Nat) (ha : 0 < a) (hn : 0 < N) :
    ∀ (T : Nat) (laws : Fin T → Fin a → Rat)
      (hnn : ∀ t x, 0 ≤ laws t x) (htot : ∀ t, ∑ x, laws t x = 1),
      histSeqRankLaw N a ha hn T laws hnn htot
        = (histLaw laws hnn htot).map (fun h => histPermOfFold h) := by
  intro T
  induction T with
  | zero =>
      intro laws hnn htot
      exact histSeqRankLaw_zero_eq_map_histPermOfFold N a ha hn laws hnn htot
  | succ T ih =>
      intro laws hnn htot
      -- The two mass computations meet in the middle:
      have key : ∀ (π : Equiv.Perm (Fin N)),
          Dist.mass (histSeqRankLaw N a ha hn (T + 1) laws hnn htot) π
            = ∑ h : Fin N → Fin T → Fin a,
              ∑ ℓ : Fin N → Fin a,
                (if histSortStepPerm N a ℓ (histPermOfFold h) = π
                  then histLawMass (fun t => laws (Fin.castSucc t)) h
                    * ∏ i : Fin N, laws (Fin.last T) (ℓ i)
                  else 0) := by
        intro π
        rw [histSeqRankLaw_succ N a ha hn T laws hnn htot, FiniteKernel.apply_mass]
        have ihw : ∀ σ : Equiv.Perm (Fin N),
            Dist.mass (histSeqRankLaw N a ha hn T (fun t => laws (Fin.castSucc t))
                (fun t x => hnn (Fin.castSucc t) x) (fun t => htot (Fin.castSucc t))) σ
              = ∑ h : Fin N → Fin T → Fin a,
                (if histPermOfFold h = σ
                  then Dist.mass (histLaw (fun t => laws (Fin.castSucc t))
                      (fun t x => hnn (Fin.castSucc t) x)
                      (fun t => htot (Fin.castSucc t))) h
                  else 0) := by
          intro σ
          rw [ih (fun t => laws (Fin.castSucc t)) (fun t x => hnn (Fin.castSucc t) x)
            (fun t => htot (Fin.castSucc t)), Dist.map_mass_eq_univ_fiber]
        have kw : ∀ σ : Equiv.Perm (Fin N),
            Dist.mass (histRankStepKernel N a ha hn (laws (Fin.last T))
                (fun x => hnn (Fin.last T) x) (htot (Fin.last T)) σ) π
              = ∑ ℓ : Fin N → Fin a,
                (if histSortStepPerm N a ℓ σ = π
                  then Dist.mass (biasedLabels (laws (Fin.last T)) ha hn
                      (fun x => hnn (Fin.last T) x) (htot (Fin.last T))) ℓ
                  else 0) := by
          intro σ
          rw [histRankStepKernel_eq_cardForm N a ha hn (laws (Fin.last T))
            (fun x => hnn (Fin.last T) x) (htot (Fin.last T)) σ,
            Dist.map_mass_eq_univ_fiber]
        simp only [ihw, kw]
        have hz : ∀ (h : Fin N → Fin T → Fin a) (b : Equiv.Perm (Fin N)),
            b ≠ histPermOfFold h →
              (if histPermOfFold h = b
                  then Dist.mass (histLaw (fun t => laws (Fin.castSucc t))
                      (fun t x => hnn (Fin.castSucc t) x)
                      (fun t => htot (Fin.castSucc t))) h
                  else 0)
                * (∑ ℓ : Fin N → Fin a,
                  if histSortStepPerm N a ℓ b = π
                    then Dist.mass (biasedLabels (laws (Fin.last T)) ha hn
                        (fun x => hnn (Fin.last T) x) (htot (Fin.last T))) ℓ
                    else 0) = 0 := by
          intro h b hb
          rw [ite_eq_right (Ne.symm hb), zero_mul]
        have hcollapse : ∀ (h : Fin N → Fin T → Fin a),
            (∑ j : Equiv.Perm (Fin N),
              (if histPermOfFold h = j
                  then Dist.mass (histLaw (fun t => laws (Fin.castSucc t))
                      (fun t x => hnn (Fin.castSucc t) x)
                      (fun t => htot (Fin.castSucc t))) h
                  else 0)
                * (∑ ℓ : Fin N → Fin a,
                  if histSortStepPerm N a ℓ j = π
                    then Dist.mass (biasedLabels (laws (Fin.last T)) ha hn
                        (fun x => hnn (Fin.last T) x) (htot (Fin.last T))) ℓ
                    else 0))
              = Dist.mass (histLaw (fun t => laws (Fin.castSucc t))
                  (fun t x => hnn (Fin.castSucc t) x)
                  (fun t => htot (Fin.castSucc t))) h
                * (∑ ℓ : Fin N → Fin a,
                  if histSortStepPerm N a ℓ (histPermOfFold h) = π
                    then Dist.mass (biasedLabels (laws (Fin.last T)) ha hn
                        (fun x => hnn (Fin.last T) x) (htot (Fin.last T))) ℓ
                    else 0) := by
          intro h
          have hsplit : (∑ j : Equiv.Perm (Fin N),
              (if histPermOfFold h = j
                  then Dist.mass (histLaw (fun t => laws (Fin.castSucc t))
                      (fun t x => hnn (Fin.castSucc t) x)
                      (fun t => htot (Fin.castSucc t))) h
                  else 0)
                * (∑ ℓ : Fin N → Fin a,
                  if histSortStepPerm N a ℓ j = π
                    then Dist.mass (biasedLabels (laws (Fin.last T)) ha hn
                        (fun x => hnn (Fin.last T) x) (htot (Fin.last T))) ℓ
                    else 0))
              = (if histPermOfFold h = histPermOfFold h
                  then Dist.mass (histLaw (fun t => laws (Fin.castSucc t))
                      (fun t x => hnn (Fin.castSucc t) x)
                      (fun t => htot (Fin.castSucc t))) h
                  else 0)
                * (∑ ℓ : Fin N → Fin a,
                  if histSortStepPerm N a ℓ (histPermOfFold h) = π
                    then Dist.mass (biasedLabels (laws (Fin.last T)) ha hn
                        (fun x => hnn (Fin.last T) x) (htot (Fin.last T))) ℓ
                    else 0) :=
            Finset.sum_eq_single_of_mem (histPermOfFold h) (Finset.mem_univ _)
              (fun b _ hne => hz h b hne)
          rw [hsplit, ite_eq_left rfl]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [hcollapse]
        simp only [Finset.mul_sum, mass_histLaw, biasedLabels_mass, mul_ite, mul_zero]

      ext π
      change Dist.mass (histSeqRankLaw N a ha hn (T + 1) laws hnn htot) π
          = Dist.mass ((histLaw laws hnn htot).map (fun h => histPermOfFold h)) π
      rw [key π]
      rw [Dist.map_mass_eq_univ_fiber]
      simp only [mass_histLaw laws hnn htot]
      rw [← Equiv.sum_comp (histSplitEquiv N T a).symm]
      simp only [histPermOfFold_split N a T, histLawMass_split N a T laws]
      exact (Fintype.sum_prod_type (f := fun uℓ =>
          (if histSortStepPerm N a uℓ.2 (histPermOfFold uℓ.1) = π
            then histLawMass (fun t => laws (Fin.castSucc t)) uℓ.1
              * ∏ i : Fin N, laws (Fin.last T) (uℓ.2 i)
            else 0))).symm

/-- **The computable deck mass.** The mass a permutation `π` carries under the
history-product law, computed pointwise: the sum of `histLawMass laws h` over
the histories `h` whose fold permutation agrees with `π` at every card. The
pointwise condition `∀ i, histFoldPos N a T h i = (π i).val` is equivalent to
`histPermOfFold h = π` (permutation extensionality; the pointwise value of
`histPermOfFold` is definitionally `Fin.mk (histFoldPos …)`), but unlike the
permutation comparison it is computable, so this mass can be evaluated by
kernel computation. The fixture mass and total-variation pins in the
acceptance consumer rely on it. -/
def histDeckMass (N T a : Nat) (laws : Fin T → Fin a → Rat)
    (π : Equiv.Perm (Fin N)) : Rat :=
  ∑ h : Fin N → Fin T → Fin a,
    if (∀ i, histFoldPos N a T h i = (π i).val) then histLawMass laws h else 0

theorem histPermOfFold_eq_iff (N a T : Nat) (h : Fin N → Fin T → Fin a)
    (π : Equiv.Perm (Fin N)) :
    histPermOfFold h = π ↔ ∀ i, histFoldPos N a T h i = (π i).val := by
  constructor
  · intro hc i
    have hpi : (histPermOfFold h) i = π i := by rw [hc]
    exact congrArg Fin.val hpi
  · intro hpoint
    apply Equiv.ext
    intro i
    exact Fin.val_injective (hpoint i)

theorem histDeckMass_eq_mass_map (N T a : Nat)
    (laws : Fin T → Fin a → Rat) (hnonneg : ∀ t x, 0 ≤ laws t x)
    (htotal : ∀ t, ∑ x, laws t x = 1) (π : Equiv.Perm (Fin N)) :
    histDeckMass N T a laws π
      = Dist.mass ((histLaw laws hnonneg htotal).map histPermOfFold) π := by
  rw [Dist.map_mass_eq_univ_fiber]
  simp only [mass_histLaw laws hnonneg htotal]
  show (∑ h : Fin N → Fin T → Fin a,
      if (∀ i, histFoldPos N a T h i = (π i).val) then histLawMass laws h else 0)
    = ∑ x : Fin N → Fin T → Fin a,
      if histPermOfFold x = π then histLawMass laws x else 0
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hc : histPermOfFold h = π
  · rw [ite_eq_left ((histPermOfFold_eq_iff N a T h π).mp hc), ite_eq_left hc]
  · rw [ite_eq_right (mt (histPermOfFold_eq_iff N a T h π).mpr hc), ite_eq_right hc]

end SequentialBridge

end Shufflemath.FiniteDeck