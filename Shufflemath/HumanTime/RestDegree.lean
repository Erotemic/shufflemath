module

public import Shufflemath.HumanTime.RestLaw
public import Shufflemath.HumanTime.RestingPile

@[expose] public section

/-!
# Plans for a pile of `s` cards and two resting ones, by degree

`resting_degree` turns `runs_near` into conditions on whole numbers: `CardOk` for the law of one place, `PairOk` for that of the two at rest after
every end of the plan, and bounds `χ` and `ν` for the phases.
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

variable {s : ℕ}

/-- The packing base: digits below `2 ^ (s + K)`. -/
def base (s K : ℕ) : ℕ := 2 ^ (s + K + 1)

/-- The law of one place is within `c`, in units of `2 ^ -K / (s + 2)`, of uniform: root of the sum of squares over all starts. -/
def CardOk (s K : ℕ) (l : List ℕ) (c : ℕ) : Prop :=
  ∑ x ∈ range (s + 2), ∑ z ∈ range (s + 2),
    (((s + 2) * floorDigit s (base s K) (runBeats (cardStep s (base s K)) (2 ^ (s + K) * base s K ^ x) (beats l)) z : ℕ) - (2 ^ K : ℕ) : ℤ) ^ 2 ≤ (c : ℤ) ^ 2

/-- The law of the two places at rest is within `c`, in units of `2 ^ -K`, of `α + β`. -/
def PairOk (s K : ℕ) (l : List ℕ) (α β : List ℤ) (c : ℕ) : Prop :=
  ∑ x ∈ range (s + 2), ∑ y ∈ range (s + 2), (if x = y then 0 else
    (pairDigit s (base s K) (runBeats (pairStep s (base s K)) (2 ^ (s + K) * base s K ^ (s + 1 + (s + 2) * s)) (beats l)) x y : ℤ) -
      (α.getD x 0 + β.getD y 0)) ^ 2 ≤ (c : ℤ) ^ 2

instance (s K : ℕ) (l : List ℕ) (c : ℕ) : Decidable (CardOk s K l c) := inferInstanceAs (Decidable (_ ≤ _))
instance (s K : ℕ) (l : List ℕ) (α β : List ℤ) (c : ℕ) : Decidable (PairOk s K l α β c) := inferInstanceAs (Decidable (_ ≤ _))

variable {ι : Perm (Fin s) →* Perm (Fin (s + 2))} {t : Perm (Fin (s + 2))} {K : ℕ}

lemma base_gt : 2 ^ (s + K) < base s K := Nat.pow_lt_pow_right (by norm_num) (by omega)

lemma First.rests (hι : First ι) : Rests ι ⟨s, by omega⟩ ⟨s + 1, by omega⟩ where
  ne := by simp [Fin.ext_iff]
  size := rfl
  inj p q h := by
    ext x
    have := congrArg (fun π : Perm (Fin (s + 2)) => (π ⟨x, by omega⟩ : ℕ)) h
    simpa [hι.low _ (x := ⟨x, by omega⟩) x.isLt] using this
  full q h h' := by
    have stay : ∀ x : Fin (s + 2), (x : ℕ) < s → (q x : ℕ) < s := fun x hx => by
      by_contra c
      have := (q x).isLt
      rcases (show (q x : ℕ) = s ∨ (q x : ℕ) = s + 1 by omega) with e | e
      · have := q.injective ((Fin.ext e : q x = ⟨s, by omega⟩).trans h.symm)
        rw [this] at hx; exact lt_irrefl _ hx
      · have := q.injective ((Fin.ext e : q x = ⟨s + 1, by omega⟩).trans h'.symm)
        rw [this] at hx; simp at hx
    let p : Fin s → Fin s := fun x => ⟨q ⟨x, by omega⟩, stay _ x.isLt⟩
    have inj : Function.Injective p := fun x y e => by
      have := q.injective (Fin.ext (by simpa [p, Fin.ext_iff] using e) : q ⟨x, by omega⟩ = q ⟨y, by omega⟩)
      exact Fin.ext (by simpa [Fin.ext_iff] using this)
    refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj), Equiv.ext fun x => Fin.ext ?_⟩
    by_cases hx : (x : ℕ) < s
    · rw [hι.low _ hx]; rfl
    · rw [hι.high _ hx]
      have := x.isLt
      rcases (show (x : ℕ) = s ∨ (x : ℕ) = s + 1 by omega) with e | e
      · rw [show x = ⟨s, by omega⟩ from Fin.ext e, h]
      · rw [show x = ⟨s + 1, by omega⟩ from Fin.ext e, h']

lemma CardOk.near (h2 : 2 ≤ s) (hι : First ι) (ht : Exchanges t) {l : List ℕ} (h0 : 0 ∉ l) {c : ℕ} (ok : CardOk s K l c) :
    ∑ x : Fin (s + 2), ∑ z, (law ι t (dens s) l (Pi.single x 1) z - 1 / (s + 2 : ℕ)) ^ 2 ≤
      (((c / (s + 2) + (s + 2) ^ 2 * (l.sum : ℕ)) / 2 ^ K : ℚ) : ℝ) ^ 2 := by
  let G : Fin (s + 2) → ℕ := fun x => runBeats (cardStep s (base s K)) (2 ^ (s + K) * base s K ^ (x : ℕ)) (beats l)
  have good := fun x => (card_good h2 hι ht (base_gt (K := K)) h0 x).1
  have n0 : (0 : ℝ) < (s + 2 : ℕ) := by positivity
  have k0 : (0 : ℝ) < 2 ^ K := by positivity
  have := squares_near (Y := Fin (s + 2) × Fin (s + 2)) (a := fun z => law ι t (dens s) l (Pi.single z.1 1) z.2)
    (b := fun z => cardDigits s (base s K) (G z.1) z.2 / 2 ^ K) (g := fun _ => 1 / (s + 2 : ℕ)) (ε := (s + 2 : ℕ) * (l.sum * ((s + 2 : ℕ) / 2 ^ K)))
    (h := c / (s + 2 : ℕ) / 2 ^ K) (by positivity) (by
      rw [Fintype.sum_prod_type]
      refine (sum_le_sum fun x _ => good x).trans ?_
      simp) (by
      have ok' := (Int.cast_le (R := ℝ)).mpr ok
      push_cast at ok'
      rw [Fintype.sum_prod_type]
      simp only [← Fin.sum_univ_eq_sum_range] at ok'
      rw [div_div, div_pow, le_div_iff₀ (by positivity), sum_mul]
      refine le_trans (le_of_eq ?_) ok'
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_pow]
      congr 1
      simp only [cardDigits, G]; push_cast; field_simp)
  rw [Fintype.sum_prod_type] at this
  refine this.trans (le_of_eq ?_)
  generalize l.sum = m
  push_cast; congr 1; field_simp

lemma PairOk.near (h2 : 2 ≤ s) (hι : First ι) (ht : Exchanges t) {l : List ℕ} (h0 : 0 ∉ l) {α β : List ℤ} {c : ℕ} (ok : PairOk s K l α β c) :
    HeadOk ι t (dens s) ⟨s, by omega⟩ ⟨s + 1, by omega⟩ l (((c + (s + 2) ^ 2 * (l.sum : ℕ)) / 2 ^ K : ℚ) : ℝ) := by
  have good := (pair_good h2 hι ht (base_gt (K := K)) h0 ⟨s, by omega⟩ ⟨s + 1, by omega⟩).1
  have k0 : (0 : ℝ) < 2 ^ K := by positivity
  set G := runBeats (pairStep s (base s K)) (2 ^ (s + K) * base s K ^ (s + 1 + (s + 2) * s)) (beats l) with hG
  refine ⟨by positivity, fun x => α.getD x 0 / 2 ^ K, fun y => β.getD y 0 / 2 ^ K, ?_⟩
  have := squares_near (Y := Fin (s + 2) × Fin (s + 2))
    (a := fun z => if z.1 = z.2 then 0 else law ι t (dens s) l (Pi.single (⟨s, by omega⟩, ⟨s + 1, by omega⟩) 1) z)
    (b := fun z => if z.1 = z.2 then 0 else pairDigits s (base s K) G z / 2 ^ K)
    (g := fun z => if z.1 = z.2 then 0 else α.getD z.1 0 / 2 ^ K + β.getD z.2 0 / 2 ^ K) (h := c / 2 ^ K) (by positivity)
    ((sum_le_sum fun z _ => by split_ifs <;> simp).trans good) (by
      have ok' := (Int.cast_le (R := ℝ)).mpr ok
      push_cast at ok'
      rw [Fintype.sum_prod_type, div_pow, le_div_iff₀ (by positivity), sum_mul]
      refine le_trans (le_of_eq ?_) ok'
      rw [← Fin.sum_univ_eq_sum_range (fun x => ∑ y ∈ range (s + 2), (if x = y then (0 : ℝ) else
        (pairDigit s (base s K) G x y : ℝ) - ((α.getD x 0 : ℝ) + (β.getD y 0 : ℝ))) ^ 2)]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul, ← Fin.sum_univ_eq_sum_range (fun y => (if (x : ℕ) = y then (0 : ℝ) else
        (pairDigit s (base s K) G x y : ℝ) - ((α.getD x 0 : ℝ) + (β.getD y 0 : ℝ))) ^ 2)]
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_pow]
      congr 1
      simp only [Fin.ext_iff, pairDigits]
      split_ifs
      · simp
      · field_simp)
  refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) (this.trans (le_of_eq ?_))
  · dsimp only; split_ifs <;> ring
  · generalize l.sum = m
    push_cast; congr 1; field_simp

/-! ### The script -/

/-- Phases in the order they are played, as `runs`. -/
lemma plan_runs {A : ℕ → Perm (Fin (s + 2)) → Dist (Perm (Fin (s + 2)))} (hA : ∀ r σ G, ex (A r σ) G = reorder ι (dens s r) G σ)
    (h : Perm (Fin (s + 2)) → ℝ) (l : List ℕ) : plan (fun σ => σ * t) A h l = runs ι t (dens s) l.reverse h := by
  have snoc : ∀ (l : List ℕ) (r : ℕ) (f : Perm (Fin (s + 2)) → ℝ), runs ι t (dens s) (l ++ [r]) f =
      reorder ι (dens s r) fun σ => runs ι t (dens s) l f (σ * t) := fun l r => by
    induction l with
    | nil => intro f; rfl
    | cons r' l ih => intro f; rw [List.cons_append, runs, ih]; rfl
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.reverse_cons, snoc, plan, ← ih]
    exact funext fun σ => hA r σ _

/-- What has to hold for the lists of phases behind an ideal one: the ends of `l` but `l` itself. -/
def tails : List ℕ → List (List ℕ)
  | [] => []
  | _ :: l => l :: tails l

lemma mem_tails {l l' : List ℕ} (h : l' <:+ l) (ne : l' ≠ l) : l' ∈ tails l := by
  induction l with
  | nil => exact absurd (List.suffix_nil.mp h) ne
  | cons r l ih =>
    rcases List.suffix_cons_iff.mp h with e | h
    · exact absurd e ne
    · by_cases e : l' = l
      · subst e; exact .head _
      · exact .tail _ (ih h e)

/-- The certificate, all in numbers.  `l` has the last phase first. -/
structure ByDegree (s K : ℕ) (l : List ℕ) (C S δ : ℚ) (H : List ℕ → ℚ) (χ ν : ℕ → ℚ) (c : ℕ) : Prop where
  pos : 0 ∉ l ∧ l ≠ [] ∧ 0 ≤ C ∧ 0 ≤ δ ∧ (∀ r, 0 ≤ ν r) ∧ (s + 2) * (s + 1) ≤ C ^ 2
  card : CardOk s K l c
  one : (s + 1) * ((c / (s + 2) + (s + 2) ^ 2 * (l.sum : ℕ)) / 2 ^ K) ^ 2 ≤ S
  pair : ∀ l' ∈ tails l, l' ≠ [] → ∃ α β c', PairOk s K l' α β c' ∧ (c' + (s + 2) ^ 2 * (l'.sum : ℕ)) / 2 ^ K ≤ H l'
  chi : ∀ r ∈ l, 0 ≤ χ r ∧ 1 + meanSq s (2 ^ r) (allOrders s (2 ^ r)) ≤ χ r ^ 2
  norm : ∀ r ∈ l, ∀ f, ∑ σ, push (fun p => dens s r p - 1) f σ ^ 2 ≤ ((ν r : ℚ) : ℝ) ^ 2 * ∑ σ, f σ ^ 2
  small : S + flatBound C H χ ν l ^ 2 ≤ (2 * δ) ^ 2

lemma flatBound_cast (C : ℚ) (H : List ℕ → ℚ) (χ ν : ℕ → ℚ) : ∀ l : List ℕ,
    ((flatBound C H χ ν l : ℚ) : ℝ) = flatBound (C : ℝ) (fun l => (H l : ℝ)) (fun r => (χ r : ℝ)) (fun r => (ν r : ℝ)) l
  | [] => by simp [flatBound]
  | [r] => by simp [flatBound]
  | r :: r' :: l => by rw [flatBound, flatBound, ← flatBound_cast C H χ ν (r' :: l)]; push_cast; rfl

/-- **Any event of the plan is within `δ` of uniform.** -/
theorem ByDegree.near (h2 : 2 ≤ s) (hι : First ι) (ht : Exchanges t) {l : List ℕ} {C S δ : ℚ} {H : List ℕ → ℚ} {χ ν : ℕ → ℚ} {c : ℕ}
    (B : ByDegree s K l C S δ H χ ν c) {h : Perm (Fin (s + 2)) → ℝ} (h01 : ∀ σ, h σ = 0 ∨ h σ = 1) (σ : Perm (Fin (s + 2))) :
    |runs ι t (dens s) l h σ - avg h| ≤ δ := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := B.pos
  have hs : 0 < s := by omega
  let f : Perm (Fin (s + 2)) → ℝ := fun σ => h σ - avg h
  have f0 : avg f = 0 := by simp only [f]; rw [avg_sub, avg_same, sub_self]
  have const : ∀ (l : List ℕ) (c : ℝ), runs ι t (dens s) l (fun _ => c) = fun _ => c := fun l c => by
    induction l with
    | nil => rfl
    | cons r l ih =>
      have : reorder ι (dens s r) (fun _ : Perm (Fin (s + 2)) => c) = fun _ => c := by
        funext σ; simp only [reorder, mul_comm _ c, avg_mul, dens_one, mul_one]
      rw [runs, this, ih]
  have split : runs ι t (dens s) l h σ - avg h = runs ι t (dens s) l f σ := by
    have : h = fun σ => f σ + avg h := funext fun σ => by simp [f]
    conv_lhs => lhs; rw [this, runs_add, const]
    ring
  have half : size f ≤ 1 / 2 := by
    refine size_le (by norm_num) ?_
    have e : ∀ σ, f σ ^ 2 = (1 - 2 * avg h) * h σ + avg h ^ 2 := fun σ => by
      simp only [f]; rcases h01 σ with e | e <;> rw [e] <;> ring
    simp only [e, avg_add, avg_mul, avg_same]
    nlinarith [sq_nonneg (avg h - 1 / 2)]
  have near := runs_near (ι := ι) (t := t) (D := dens s) (C := C) (H := fun l => (H l : ℝ)) (χ := fun r => (χ r : ℝ)) (ν := fun r => (ν r : ℝ)) (S := S)
    hι.rests (by exact_mod_cast p2) (by have := (Rat.cast_le (K := ℝ)).mpr p5; push_cast at this ⊢; linarith) (fun r => by exact_mod_cast p4 r) p1
    (fun r hr => size_le (by exact_mod_cast (B.chi r hr).1) (by
      have e : ∀ q, dens s r q ^ 2 = (dens s r q - 1) ^ 2 + (2 * dens s r q + -1) := fun q => by ring
      simp only [e]
      rw [avg_add, dens_sq hs, avg_add, avg_mul, dens_one, avg_same]
      have := (Rat.cast_le (K := ℝ)).mpr (B.chi r hr).2
      push_cast at this ⊢; linarith)) B.norm
    (fun l' h1 ne e => by
      obtain ⟨α, β, c', ok, le⟩ := B.pair l' (mem_tails h1 ne) e
      obtain ⟨n0, a, b, sq⟩ := PairOk.near (ι := ι) (t := t) h2 hι ht (fun m => p0 (h1.subset m)) ok
      have le' := (Rat.cast_le (K := ℝ)).mpr le
      exact ⟨n0.trans le', a, b, sq.trans (pow_le_pow_left₀ n0 le' 2)⟩)
    (by
      have a := CardOk.near (ι := ι) (t := t) h2 hι ht p0 B.card
      have b := (Rat.cast_le (K := ℝ)).mpr B.one
      refine le_trans ?_ b
      have e : (((s + 2 : ℕ) : ℝ) - 1) = s + 1 := by push_cast; ring
      rw [e, Rat.cast_mul]
      refine le_trans (mul_le_mul_of_nonneg_left a (by positivity)) (le_of_eq ?_)
      rw [Rat.cast_pow]; push_cast; ring) f0 σ
  rw [split]
  refine near.trans ?_
  have root : √((S : ℝ) + flatBound (C : ℝ) (fun l => (H l : ℝ)) (fun r => (χ r : ℝ)) (fun r => (ν r : ℝ)) l ^ 2) ≤ 2 * δ := by
    rw [← flatBound_cast]
    exact Real.sqrt_le_iff.mpr ⟨by have : (0 : ℝ) ≤ δ := by exact_mod_cast p3
                                   linarith, by exact_mod_cast B.small⟩
  calc _ ≤ 2 * (δ : ℝ) * (1 / 2) := mul_le_mul root half (size_nonneg f) ((Real.sqrt_nonneg _).trans root)
    _ = δ := by ring

/-- The pile as the first `s` places. -/
noncomputable def pileHom (s : ℕ) : Perm (Fin s) →* Perm (Fin (s + 2)) where
  toFun := embedOneDeck (s + 2) 2 (caps (s + 2) s) (twoPilePartition_sum (s + 2) s (by omega)) 0
  map_one' := embedOneDeck_identity_one ..
  map_mul' a b := embedOneDeck_mul (s + 2) 2 (caps (s + 2) s) (twoPilePartition_sum (s + 2) s (by omega)) 0 a b

lemma pileHom_apply (q : Perm (Fin s)) :
    pileHom s q = embedOneDeck (s + 2) 2 (caps (s + 2) s) (twoPilePartition_sum (s + 2) s (by omega)) 0 q := rfl

lemma pileHom_first (s : ℕ) : First (pileHom s) := fun q x => by
  have hs := twoPilePartition_sum (s + 2) s (by omega)
  rw [pileHom_apply]
  split_ifs with h
  · exact congrArg Fin.val (embed_left hs q ⟨x, h⟩ (by omega))
  · have := x.isLt
    have hj : x = ⟨s + (⟨x - s, by omega⟩ : Fin (s + 2 - s)), by simp only; omega⟩ := Fin.ext (by simp only; omega)
    have := embed_left_right hs q ⟨x - s, by omega⟩ (by omega)
    rw [← hj] at this
    exact congrArg Fin.val this

/-- **The script `resting` is as good as its certificate.** -/
theorem resting_degree {cap r : ℕ} {rs : List ℕ} (h2 : 2 ≤ s) {C S δ : ℚ} {H : List ℕ → ℚ} {χ ν : ℕ → ℚ} {c : ℕ}
    (B : ByDegree s K (r :: rs).reverse C S δ H χ ν c) (h : (resting (s + 2) s r rs).Plays cap (s + 2) 0 0) :
    (resting (s + 2) s r rs).tv (s + 2) 0 0 ≤ δ := by
  refine h.tv_le fun E _ => ?_
  have hm : s ≤ s + 2 := by omega
  have hk : s + 2 - s ≤ s := by omega
  have hs := twoPilePartition_sum (s + 2) s hm
  have ht : Exchanges (twoPileSwap (s + 2) s (s + 2 - s) hm hk le_rfl) := fun x => by
    have inv : (twoPileSwap (s + 2) s (s + 2 - s) hm hk le_rfl)⁻¹ = twoPileSwap (s + 2) s (s + 2 - s) hm hk le_rfl :=
      inv_eq_of_mul_eq_one_left (swap_mul_self _ _ _)
    rw [inv, swap_val, trade]
    have := x.isLt
    split_ifs <;> omega
  have near := B.near (ι := pileHom s) h2 (pileHom_first s) ht
    (h := fun τ => if E (deck (fixedCutDeck hm hk le_rfl τ)) then (1 : ℝ) else 0) (fun σ => by split_ifs <;> simp) 1
  rw [← plan_runs (A := passes hs 0) fun r σ G => by rw [passes, ex_map, ex_dens]; rfl] at near
  rw [avg_cut hm hk le_rfl fun σ => if E (deck σ) then (1 : ℝ) else 0, avg_event] at near
  change _ ≤ Script.expect _ _ (doCut 0 2 s (newDeck (s + 2) 0))
  rw [do_split (by decide) hm, resting_eq hs hm hk r rs (by decide) (by decide) (by decide)]
  simp only [onePile_same]
  have low := (abs_le.mp near).1
  change -(δ : ℝ) ≤ plan (fixedCutDeck hm hk le_rfl) (passes hs 0) _ _ _ - _ at low
  linarith

end Shufflemath.HumanTime
