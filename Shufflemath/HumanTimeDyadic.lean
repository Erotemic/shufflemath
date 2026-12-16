module

public import Shufflemath.TotalVariation
public import Shufflemath.GSR
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace HumanTime

/-!
# Dyadic-granularity lower bound for total variation

This module formalizes `dyadic_granularity_lower_bound` from
`experiments/human_shuffle/bounds.py`: any law on `m` outcomes whose
masses are integer multiples of `1/D` is at total variation distance at
least `r(m-r)/(mD)` from uniform, where `r = D mod m`.

The statement is fully general in the outcome set: the deck size enters
only through `Fintype.card`, so the same theorem applies at every scale.
It is the mathematical core of the planner's dyadic exclusion rule: a
deterministic-handling ideal-model script consuming at most `B` fair
random bits produces a final law whose masses are multiples of `1/2^B`,
so `tv_ge_of_masses_dyadic` turns any bit budget into a time exclusion.

The proof of the simplex minimum follows the executable code: with
`q = D / m`, the positive-part sum `∑ᵢ max(0, kᵢ - D/m)` over the
integer simplex `{k : ∑ kᵢ = D}` is minimized by the balanced vector
(`r` entries `q+1`, `m-r` entries `q`), by a well-founded exchange
argument on `∑ kᵢ²`: any vector with two coordinates differing by at
least two can be swapped toward balance without increasing the sum
(convexity of the positive part), and any vector with all pairwise
differences at most one has the balanced value.

All arithmetic is over exact rationals; no floating point appears.
-/

open Shufflemath.Dist Shufflemath.GSR

variable {alpha : Type*} [Fintype alpha] [Nonempty alpha]

/-- Positive part `max 0 (x - c)`. -/
def posPart (c x : Rat) : Rat := max 0 (x - c)

lemma posPart_nonneg (c x : Rat) : 0 ≤ posPart c x := by
  show 0 ≤ max (0 : Rat) (x - c)
  exact le_max_left _ _

lemma posPart_eq_zero {c x : Rat} : posPart c x = 0 ↔ x ≤ c := by
  constructor
  · intro h
    rcases le_total x c with hx | hx
    · exact hx
    · have h1 : (0 : Rat) ≤ x - c := by linarith
      have h2 : max (0 : Rat) (x - c) = x - c := max_eq_right h1
      rw [posPart, h2] at h
      linarith
  · intro h
    rw [posPart, max_eq_left (by linarith)]

lemma posPart_mono (c : Rat) {x y : Rat} (h : x ≤ y) : posPart c x ≤ posPart c y :=
  max_le_max (le_refl (0 : Rat)) (by linarith)

/-- The increment `posPart c (t+1) - posPart c t` of the positive part is
at most 1: the positive part is a 1-Lipschitz staircase. -/
lemma increment_le_one (c t : Rat) : posPart c (t + 1) - posPart c t ≤ 1 := by
  rcases le_total c t with hc | hc
  · -- t ≥ c: both terms are on the linear piece, the increment is exactly 1.
    have h1 : posPart c (t + 1) = t + 1 - c := by
      rw [posPart, max_eq_right (by linarith)]
    have h2 : posPart c t = t - c := by
      rw [posPart, max_eq_right (by linarith)]
    rw [h1, h2]; linarith
  · -- t ≤ c: the lower term is 0 and the upper term is below 1.
    have h2 : posPart c t = 0 := by
      rw [posPart, max_eq_left (by linarith)]
    have h1 : posPart c (t + 1) ≤ 1 := by
      rw [posPart]
      exact max_le (by linarith) (by linarith)
    linarith

/-- **Exchange inequality.** Moving one unit from a coordinate `a` to a
coordinate `b` with `a ≥ b + 2` does not increase the sum of positive
parts (convexity of `x ↦ max 0 (x - c)`). -/
theorem posPart_exchange (c : Rat) (a b : Rat) (hab : b + 2 ≤ a) :
    posPart c a + posPart c b ≥ posPart c (a - 1) + posPart c (b + 1) := by
  by_cases hbc : b + 1 ≤ c
  · -- The increment at `b` vanishes; the increment at `a - 1` is nonneg.
    have hb1 : posPart c (b + 1) = 0 := by
      rw [posPart, max_eq_left (by linarith)]
    have hb0 : posPart c b = 0 := by
      rw [posPart, max_eq_left (by linarith)]
    have hai : posPart c (a - 1) ≤ posPart c a :=
      posPart_mono c (by linarith)
    linarith
  · rw [not_le] at hbc
    by_cases hac : c ≤ a - 1
    · -- The increment at `a - 1` is 1, dominating the increment at `b`.
      have hainc : posPart c a - posPart c (a - 1) = 1 := by
        have h1 : posPart c a = a - c := by
          rw [posPart, max_eq_right (by linarith)]
        have h2 : posPart c (a - 1) = a - 1 - c := by
          rw [posPart, max_eq_right (by linarith)]
        rw [h1, h2]; ring
      have hbinc := increment_le_one c b
      linarith
    · -- `a - 1 < c < b + 1 ≤ a - 1`: impossible.
      rw [not_le] at hac
      linarith

/-- Sums over `Fin m` differ only at two coordinates `i ≠ j` by the
corresponding coordinate differences. -/
private theorem erasure_swap_sums {m : ℕ} {beta : Type*} [AddCommGroup beta]
    (f g : Fin m → beta) (i j : Fin m) (hij : i ≠ j)
    (hfg : ∀ l, l ≠ i → l ≠ j → f l = g l) :
    ∑ l, f l = ∑ l, g l + (f i - g i) + (f j - g j) := by
  have hi : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ : Finset (Fin m)).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
  have e1 : ∑ l : Fin m, f l
      = (∑ l ∈ ((Finset.univ : Finset (Fin m)).erase i).erase j, f l)
        + f j + f i := by
    rw [(Finset.sum_erase_add _ _ hi).symm, (Finset.sum_erase_add _ _ hj).symm]
  have e2 : ∑ l : Fin m, g l
      = (∑ l ∈ ((Finset.univ : Finset (Fin m)).erase i).erase j, g l)
        + g j + g i := by
    rw [(Finset.sum_erase_add _ _ hi).symm, (Finset.sum_erase_add _ _ hj).symm]
  have e3 : (∑ l ∈ ((Finset.univ : Finset (Fin m)).erase i).erase j, f l)
      = ∑ l ∈ ((Finset.univ : Finset (Fin m)).erase i).erase j, g l := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_erase] at hl
    have hli : l ≠ i := (Finset.mem_erase.mp hl.2).1
    exact hfg l hli hl.1
  rw [e1, e2, ← e3]
  abel

/-- **Simplex minimum of the positive-part sum.** For `k` an integer
vector with `∑ kᵢ = D` over `m` coordinates, the positive-part sum about
`D/m` is at least `r(m-r)/m` where `r = D mod m`.  Well-founded induction
on `∑ kᵢ²`: an unbalanced vector exchanges toward balance without
increasing the sum and strictly decreases `∑ kᵢ²`; a balanced vector has
all coordinates in `{t, t+1}` and its sum is computed exactly. -/
theorem sum_posPart_ge (m D : ℕ) (hm : 0 < m) (_hD : 0 < D) :
    ∀ k : Fin m → ℕ, ∑ i, k i = D →
      ∑ i, posPart ((D : Rat) / m) (k i : Rat)
        ≥ (((D % m : ℕ) : Rat) * ((m : Rat) - ((D % m : ℕ) : Rat)))
          / (m : Rat) := by
  have aux : ∀ n : ℕ, ∀ k : Fin m → ℕ, ∑ i, k i = D →
      (∑ i, (k i) ^ 2) ≤ n →
      ∑ i, posPart ((D : Rat) / m) (k i : Rat)
        ≥ (((D % m : ℕ) : Rat) * ((m : Rat) - ((D % m : ℕ) : Rat)))
          / (m : Rat) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k hk hΦ
      by_cases hunbal : ∃ i j, k j + 2 ≤ k i
      · obtain ⟨i, j, hij⟩ := hunbal
        have hij' : i ≠ j := by intro h; rw [h] at hij; omega
        have hki : 1 ≤ k i := by omega
        set k' : Fin m → ℕ := fun l =>
          if l = i then k i - 1 else if l = j then k j + 1 else k l
        have hki' : k' i = k i - 1 := by simp [k']
        have hkj' : k' j = k j + 1 := by simp [k', Ne.symm hij']
        have hkl' : ∀ l, l ≠ i → l ≠ j → k' l = k l := by
          intro l hli hlj
          simp [k', hli, hlj]
        -- The exchange preserves the total.
        have hsum' : ∑ l, k' l = D := by
          have h1 :=
            erasure_swap_sums (fun l => (k' l : ℤ)) (fun l => (k l : ℤ))
              i j hij' (fun l hli hlj => by rw [hkl' l hli hlj])
          rw [hki', hkj'] at h1
          rw [Nat.cast_sub hki, Nat.cast_one, Nat.cast_add, Nat.cast_one] at h1
          have h2 : ∑ l, (k' l : ℤ) = ∑ l, (k l : ℤ) := by linarith
          have h3 : ∑ l, k' l = ∑ l, k l := by exact_mod_cast h2
          omega
        -- The exchange strictly decreases `∑ k²`.
        have hΦlt : (∑ l, (k' l) ^ 2 : ℤ) < (∑ l, (k l) ^ 2 : ℤ) := by
          have hswap :=
            erasure_swap_sums (fun l => (k' l : ℤ) ^ 2)
              (fun l => (k l : ℤ) ^ 2) i j hij'
            (fun l hli hlj => by rw [hkl' l hli hlj])
          rw [hki', hkj'] at hswap
          rw [Nat.cast_sub hki, Nat.cast_one, Nat.cast_add, Nat.cast_one] at hswap
          have hijz : (k j : ℤ) + 2 ≤ (k i : ℤ) := by exact_mod_cast hij
          ring_nf at hswap
          linarith
        have hlt : ∑ l, (k' l) ^ 2 < ∑ l, (k l) ^ 2 := by exact_mod_cast hΦlt
        -- The exchange does not increase the positive-part sum.
        have hfe : ∑ l, posPart ((D : Rat) / m) (k l : Rat)
            ≥ ∑ l, posPart ((D : Rat) / m) (k' l : Rat) := by
          have hswap :=
            erasure_swap_sums (fun l => posPart ((D : Rat) / m) (k' l : Rat))
              (fun l => posPart ((D : Rat) / m) (k l : Rat)) i j hij'
            (fun l hli hlj => by rw [hkl' l hli hlj])
          rw [hki', hkj'] at hswap
          rw [Nat.cast_sub hki, Nat.cast_one] at hswap
          have hex := posPart_exchange ((D : Rat) / m) ((k i : ℕ) : Rat)
            ((k j : ℕ) : Rat) (by exact_mod_cast hij)
          have hcj : ((k j + 1 : ℕ) : Rat) = ((k j : ℕ) : Rat) + 1 := by
            push_cast; ring
          rw [hcj] at hswap
          linarith
        exact (ih (∑ l, (k' l) ^ 2) (Nat.lt_of_lt_of_le hlt hΦ) k' hsum'
          (Nat.le_refl _)).trans hfe
      · -- Balanced: all pairwise differences are at most one.
        simp only [not_exists, not_le] at hunbal
        set_option linter.style.haveILetI false in
        haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        obtain ⟨i0, _, hmin⟩ :=
          Finset.exists_min_image (Finset.univ : Finset (Fin m)) k
            Finset.univ_nonempty
        set t := k i0 with ht
        have hwin : ∀ l, t ≤ k l ∧ k l ≤ t + 1 := fun l =>
          ⟨hmin l (Finset.mem_univ l), by have := hunbal l i0; omega⟩
        set s := (Finset.univ.filter (fun l => k l = t + 1)
          : Finset (Fin m)).card with hs
        have hle : s ≤ m :=
          calc s ≤ (Finset.univ : Finset (Fin m)).card :=
                  Finset.card_filter_le _ _
            _ = m := by rw [Finset.card_univ, Fintype.card_fin]
        -- `D = t * m + s` (the `s` high coordinates and `m - s` low ones).
        have hboole : (∑ l : Fin m,
            (if k l = t + 1 then (1 : ℕ) else 0)) = s := by
          have hmem : ∀ l ∈ (Finset.univ : Finset (Fin m)),
              (if k l = t + 1 then (1 : ℕ) else 0)
                = (if l ∈ Finset.univ.filter (fun l => k l = t + 1)
                    then (1 : ℕ) else 0) := by
            intro l _
            by_cases h : k l = t + 1 <;> simp [h, Finset.mem_filter]
          rw [Finset.sum_congr rfl hmem,
              ← Finset.card_eq_sum_ite (Finset.filter_subset _ _), hs]
        have hbooleR : (∑ l : Fin m,
            (if k l = t + 1 then (1 : Rat) else 0)) = (s : Rat) := by
          rw [Finset.sum_boole, ← hs]
        have hsum2 : t * m + s = D := by
          have hc : ∑ l, k l = t * m + s := by
            rw [Finset.sum_congr rfl (fun l _ =>
                show k l = t + (if k l = t + 1 then (1 : ℕ) else 0) from by
                  by_cases h : k l = t + 1
                  · simp [h]
                  · have := hwin l; simp [h]; omega),
              Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, hboole]
            simp [mul_comm]
          rw [← hc]
          exact hk
        by_cases hr0 : D % m = 0
        · -- `m ∣ D`: the bound is 0 and nonnegativity suffices.
          have hzero : (((D % m : ℕ) : Rat) * ((m : Rat) - ((D % m : ℕ) : Rat)))
              / (m : Rat) = 0 := by rw [hr0]; ring
          rw [hzero]
          exact Finset.sum_nonneg (fun l _ => posPart_nonneg _ _)
        · have hrpos : 0 < D % m := Nat.pos_of_ne_zero hr0
          -- The balanced window sits exactly at `q = D / m`: `t = q`, `s = r`.
          have htq : t = D / m := by
            have hdiv : m * (D / m) + D % m = D := Nat.div_add_mod D m
            have hd : (m : ℤ) * ((D / m : ℕ) : ℤ) + ((D % m : ℕ) : ℤ)
                = (D : ℤ) := by exact_mod_cast hdiv
            have hst : ((t : ℕ) : ℤ) * (m : ℤ) + (s : ℤ) = (D : ℤ) :=
              by exact_mod_cast hsum2
            have hrz : (0 : ℤ) ≤ ((D % m : ℕ) : ℤ) :=
              by exact_mod_cast Nat.zero_le _
            have hrn : ((D % m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hr0
            have hrw : ((D % m : ℕ) : ℤ) < (m : ℤ) :=
              by exact_mod_cast Nat.mod_lt _ hm
            have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
            have hs' : (s : ℤ) ≤ (m : ℤ) := by exact_mod_cast hle
            have hs0 : (0 : ℤ) ≤ (s : ℤ) := by exact_mod_cast Nat.zero_le _
            rcases le_total t (D / m) with h | h
            · -- `t ≤ D/m`: either equal, or `D/m ≥ t+1`, which is impossible.
              by_cases h2 : D / m ≤ t
              · omega
              · have hq' : ((D / m : ℕ) : ℤ) ≥ ((t : ℕ) : ℤ) + 1 :=
                  by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge h2)
                nlinarith
            · -- `D/m ≤ t`: either equal, or `t ≥ D/m+1`, which is impossible.
              by_cases h2 : t ≤ D / m
              · omega
              · have hq' : ((t : ℕ) : ℤ) ≥ ((D / m : ℕ) : ℤ) + 1 :=
                  by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge h2)
                nlinarith
          have hsr : s = D % m := by
            have h1 : t * m + s = m * (D / m) + D % m := by
              rw [hsum2, Nat.div_add_mod D m]
            rw [htq, Nat.mul_comm (D / m) m] at h1
            exact Nat.add_left_cancel h1
          -- Positive parts at the two window values.
          have hmR : (m : Rat) ≠ 0 := by exact_mod_cast hm.ne'
          have hDc : (D : Rat)
              = (m : Rat) * ((D / m : ℕ) : Rat) + ((D % m : ℕ) : Rat) := by
            exact_mod_cast (Nat.div_add_mod D m).symm
          have hsplit : (D : Rat) / m
              = ((D / m : ℕ) : Rat) + ((D % m : ℕ) : Rat) / (m : Rat) := by
            rw [hDc]; field_simp
          have hfq : posPart ((D : Rat) / m) ((D / m : ℕ) : Rat) = 0 := by
            have heq : ((D / m : ℕ) : Rat) - (D : Rat) / m
                = -(((D % m : ℕ) : Rat) / (m : Rat)) := by rw [hsplit]; ring
            have hnn : -(((D % m : ℕ) : Rat) / (m : Rat)) ≤ 0 := by
              have h1 : (0 : Rat)
                  ≤ ((D % m : ℕ) : Rat) / (m : Rat) := by positivity
              linarith
            rw [posPart, heq, max_eq_left hnn]
          have hfp1 : posPart ((D : Rat) / m) (((D / m + 1 : ℕ)) : Rat)
              = ((m : Rat) - ((D % m : ℕ) : Rat)) / (m : Rat) := by
            have heq : (((D / m + 1 : ℕ)) : Rat) - (D : Rat) / m
                = ((m : Rat) - ((D % m : ℕ) : Rat)) / (m : Rat) := by
              rw [hsplit]; push_cast; field_simp; ring
            have hnn : 0 ≤ (((D / m + 1 : ℕ)) : Rat) - (D : Rat) / m := by
              rw [heq]
              apply div_nonneg
              · have h1 : ((D % m : ℕ) : Rat) ≤ (m : Rat) := by
                  exact_mod_cast Nat.le_of_lt (Nat.mod_lt _ hm)
                linarith
              · exact_mod_cast hm.le
            rw [posPart, max_eq_right hnn, heq]
          have hfinal : ∑ l, posPart ((D : Rat) / m) (k l : Rat)
              = (((D % m : ℕ) : Rat) * ((m : Rat) - ((D % m : ℕ) : Rat)))
                / (m : Rat) :=
          calc ∑ l, posPart ((D : Rat) / m) (k l : Rat)
              = ∑ l, (if k l = t + 1
                  then posPart ((D : Rat) / m) (((D / m + 1 : ℕ)) : Rat)
                  else 0) := by
                apply Finset.sum_congr rfl
                intro l _
                by_cases h : k l = t + 1
                · simp [h, htq]
                · have hkl : k l = t := by have := hwin l; omega
                  simp [h]
                  rw [hkl, htq]
                  exact hfq
            _ = (∑ l, (if k l = t + 1 then (1 : Rat) else 0))
                  * posPart ((D : Rat) / m) (((D / m + 1 : ℕ)) : Rat) := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro l _
                by_cases h : k l = t + 1 <;> simp [h]
            _ = (s : Rat)
                  * posPart ((D : Rat) / m) (((D / m + 1 : ℕ)) : Rat) := by
                rw [hbooleR]
            _ = (((D % m : ℕ) : Rat)
                  * ((m : Rat) - ((D % m : ℕ) : Rat))) / (m : Rat) := by
                rw [hsr, hfp1]
                ring
          exact hfinal.ge
  intro k hk
  exact aux (∑ i, (k i) ^ 2) k hk (Nat.le_refl _)

omit [Nonempty alpha] in
/-- TV as a sum of positive parts: for two probability laws,
`TV(p, q) = ∑ₓ max(0, p(x) - q(x))`. -/
theorem tv_eq_sum_max (p q : Dist alpha)
    (hp : ∑ x, mass p x = 1) (hq : ∑ x, mass q x = 1) :
    tv p q = ∑ x, max (0 : Rat) (mass p x - mass q x) := by
  simp only [tv, vectorTV]
  have h0 : ∑ x, (mass p x - mass q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hq]
    ring
  have habs : ∀ y : Rat, |y| = 2 * max (0 : Rat) y - y := by
    intro y
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, max_eq_right hy]; ring
    · rw [abs_of_nonpos hy, max_eq_left (by linarith)]; ring
  have h1 : ∑ x, |mass p x - mass q x|
      = ∑ x, (2 * max (0 : Rat) (mass p x - mass q x)
          - (mass p x - mass q x)) :=
    Finset.sum_congr rfl (fun x _ => habs (mass p x - mass q x))
  rw [h1, Finset.sum_sub_distrib, h0, ← Finset.mul_sum]
  ring

/-- Rescaling a positive part by `1/D`: the pointwise identity behind
the dyadic bound. -/
lemma max_zero_div_sub_inv (k D m : ℕ) (hD : 0 < D) (hm : 0 < m) :
    max (0 : Rat) ((k : Rat) / D - (m : Rat)⁻¹)
      = (1 / (D : Rat)) * posPart ((D : Rat) / m) (k : Rat) := by
  have heq : (k : Rat) / D - (m : Rat)⁻¹
      = (1 / (D : Rat)) * ((k : Rat) - (D : Rat) / m) := by
    field_simp
  rw [heq, posPart]
  rcases le_total 0 ((k : Rat) - (D : Rat) / m) with hy | hy
  · rw [max_eq_right (mul_nonneg (by positivity) hy), max_eq_right hy]
  · have h1 : (1 / (D : Rat)) * ((k : Rat) - (D : Rat) / m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [max_eq_left h1, max_eq_left (by linarith), mul_zero]

/-- The number of `i : Fin m` below `r` is `r` (for `r < m`). -/
lemma card_fin_lt (m r : ℕ) (hr : r < m) :
    (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card = r := by
  have hIco : Finset.univ.filter (fun i : Fin m => (i:ℕ) < r)
      = Finset.Ico (⟨0, Nat.zero_lt_of_lt hr⟩ : Fin m) ⟨r, hr⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
      Fin.le_def, Fin.lt_def]
    show (i:ℕ) < r ↔ 0 ≤ (i:ℕ) ∧ (i:ℕ) < r
    omega
  rw [hIco, Fin.card_Ico]
  simp

/-- The balanced integer vector sums to `D`: `r` entries `D/m + 1` and
`m - r` entries `D/m`, with `r = D % m < m`. -/
lemma sum_balanced_eq (m D : ℕ) (hm : 0 < m) :
    ∑ i : Fin m, (if (i:ℕ) < D % m then D / m + 1 else D / m : ℕ) = D := by
  have hr : D % m < m := Nat.mod_lt _ hm
  have hpoint : ∀ i : Fin m,
      (if (i:ℕ) < D % m then D / m + 1 else D / m : ℕ)
        = D / m + (if (i:ℕ) < D % m then (1:ℕ) else 0) := by
    intro i
    by_cases h : (i:ℕ) < D % m <;> simp [h]
  have hboole : (∑ i : Fin m, (if (i:ℕ) < D % m then (1:ℕ) else 0)) = D % m := by
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        (if (i:ℕ) < D % m then (1:ℕ) else 0)
          = (if i ∈ Finset.univ.filter (fun i : Fin m => (i:ℕ) < D % m)
              then (1:ℕ) else 0) := by
      intro i _
      by_cases h : (i:ℕ) < D % m <;> simp [h]
    rw [Finset.sum_congr rfl hmem,
        ← Finset.card_eq_sum_ite (Finset.filter_subset _ _)]
    exact card_fin_lt m (D % m) hr
  have h1 : ∑ i : Fin m, (D / m + (if (i:ℕ) < D % m then (1:ℕ) else 0))
      = m * (D / m) + D % m := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, hboole]
    simp
  rw [Finset.sum_congr rfl (fun i _ => hpoint i), h1, Nat.div_add_mod D m]

/-- **The balanced vector attains the simplex minimum**: its positive-part
sum about `D/m` is exactly `r(m-r)/m`. -/
lemma sum_posPart_balanced (m D : ℕ) (hm : 0 < m) :
    ∑ i : Fin m, posPart ((D : Rat) / m)
      (((if (i:ℕ) < D % m then D / m + 1 else D / m : ℕ)) : Rat)
    = (((D % m : ℕ) : Rat) * ((m : Rat) - ((D % m : ℕ) : Rat))) / (m : Rat) := by
  have hr : D % m < m := Nat.mod_lt _ hm
  have hmR : (m : Rat) ≠ 0 := by exact_mod_cast hm.ne'
  have hDc : (D : Rat)
      = (m : Rat) * ((D / m : ℕ) : Rat) + ((D % m : ℕ) : Rat) := by
    exact_mod_cast (Nat.div_add_mod D m).symm
  have hsplit : (D : Rat) / m
      = ((D / m : ℕ) : Rat) + ((D % m : ℕ) : Rat) / (m : Rat) := by
    rw [hDc]; field_simp
  have hpw : ∀ i : Fin m,
      posPart ((D : Rat) / m)
        (((if (i:ℕ) < D % m then D / m + 1 else D / m : ℕ)) : Rat)
        = (if (i:ℕ) < D % m
            then ((m : Rat) - ((D % m : ℕ) : Rat)) / (m : Rat)
            else 0) := by
    intro i
    by_cases h : (i:ℕ) < D % m
    · -- Heavy coordinate: `posPart (D/m) (D/m + 1) = (m - r)/m`.
      have h1 : ((if (i:ℕ) < D % m then D / m + 1 else D / m : ℕ) : Rat)
          = (((D / m + 1 : ℕ)) : Rat) := by simp [h]
      rw [h1]
      have heq : (((D / m + 1 : ℕ)) : Rat) - (D : Rat) / m
          = ((m : Rat) - ((D % m : ℕ) : Rat)) / (m : Rat) := by
        rw [hsplit]; push_cast; field_simp; ring
      have hnn : 0 ≤ (((D / m + 1 : ℕ)) : Rat) - (D : Rat) / m := by
        rw [heq]
        apply div_nonneg
        · have h2 : ((D % m : ℕ) : Rat) ≤ (m : Rat) := by
            exact_mod_cast Nat.le_of_lt hr
          linarith
        · exact_mod_cast hm.le
      rw [posPart, max_eq_right hnn, heq]
      simp [h]
    · -- Light coordinate: `posPart (D/m) (D/m) = 0`.
      have h1 : ((if (i:ℕ) < D % m then D / m + 1 else D / m : ℕ) : Rat)
          = (((D / m : ℕ)) : Rat) := by simp [h]
      rw [h1]
      have heq : (((D / m : ℕ)) : Rat) - (D : Rat) / m
          = -(((D % m : ℕ) : Rat) / (m : Rat)) := by rw [hsplit]; ring
      have hnn : -(((D % m : ℕ) : Rat) / (m : Rat)) ≤ 0 := by
        have h2 : (0 : Rat)
            ≤ ((D % m : ℕ) : Rat) / (m : Rat) := by positivity
        linarith
      rw [posPart, heq, max_eq_left hnn]
      simp [h]
  have hboole : (∑ i : Fin m, (if (i:ℕ) < D % m then (1:ℕ) else 0)) = D % m := by
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        (if (i:ℕ) < D % m then (1:ℕ) else 0)
          = (if i ∈ Finset.univ.filter (fun i : Fin m => (i:ℕ) < D % m)
              then (1:ℕ) else 0) := by
      intro i _
      by_cases h : (i:ℕ) < D % m <;> simp [h]
    rw [Finset.sum_congr rfl hmem,
        ← Finset.card_eq_sum_ite (Finset.filter_subset _ _)]
    exact card_fin_lt m (D % m) hr
  have hbooleR : (∑ i : Fin m, (if (i:ℕ) < D % m then (1:Rat) else 0))
      = ((D % m : ℕ) : Rat) := by
    have hpoint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        (if (i:ℕ) < D % m then (1:Rat) else 0)
          = ((if (i:ℕ) < D % m then (1:ℕ) else (0:ℕ) : ℕ) : Rat) := by
      intro i _
      by_cases h : (i:ℕ) < D % m <;> simp [h]
    rw [Finset.sum_congr rfl hpoint, ← Nat.cast_sum, hboole]
  calc ∑ i : Fin m, posPart ((D : Rat) / m)
        (((if (i:ℕ) < D % m then D / m + 1 else D / m : ℕ)) : Rat)
      = ∑ i : Fin m, (if (i:ℕ) < D % m
          then ((m : Rat) - ((D % m : ℕ) : Rat)) / (m : Rat)
          else 0) := Finset.sum_congr rfl (fun i _ => hpw i)
    _ = (∑ i : Fin m, (if (i:ℕ) < D % m then (1:Rat) else 0))
          * (((m : Rat) - ((D % m : ℕ) : Rat)) / (m : Rat)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : (i:ℕ) < D % m <;> simp [h]
    _ = (((D % m : ℕ) : Rat) * ((m : Rat) - ((D % m : ℕ) : Rat))) / (m : Rat) := by
          rw [hbooleR]
          ring

/-- **Dyadic-granularity TV lower bound.** Any law on a space of `m`
points whose masses are integer multiples of `1/D` is at total variation
distance at least `r(m-r)/(mD)` from uniform, where `r = D mod m`.

This is the formal counterpart of `dyadic_granularity_lower_bound` in
`experiments/human_shuffle/bounds.py`; it applies at every deck size,
with `m = Fintype.card alpha` the number of outcomes. -/
theorem tv_ge_of_masses_dyadic (mu : Dist alpha) (D : ℕ) (hD : 0 < D)
    (hmul : ∀ x, ∃ k : ℕ, mass mu x = (k : Rat) / D) :
    tv mu (uniformDist alpha)
      ≥ (((D % Fintype.card alpha : ℕ) : Rat)
          * ((Fintype.card alpha : Rat) - ((D % Fintype.card alpha : ℕ) : Rat)))
        / ((Fintype.card alpha : Rat) * D) := by
  classical
  choose k hk using hmul
  have hm : 0 < Fintype.card alpha := Fintype.card_pos
  have hsumk : ∑ x, (k x : Rat) = D := by
    have h2 : ∑ x, mass mu x = 1 := sum_mass mu
    rw [Finset.sum_congr rfl (fun x _ => hk x)] at h2
    rw [← Finset.sum_div,
        div_eq_one_iff_eq (by exact_mod_cast hD.ne')] at h2
    exact h2
  have hsumN : ∑ x, k x = D := by exact_mod_cast hsumk
  have hkey : ∀ x, max (0 : Rat) (mass mu x - mass (uniformDist alpha) x)
      = (1 / (D : Rat))
        * max (0 : Rat) ((k x : Rat) - (D : Rat) / Fintype.card alpha) := by
    intro x
    rw [hk, mass_uniformDist,
        max_zero_div_sub_inv (k x) D (Fintype.card alpha) hD hm]
    rfl
  -- Transport the index set to `Fin (card alpha)` for the simplex bound.
  have htrans : ∑ x, max (0 : Rat)
        ((k x : Rat) - (D : Rat) / Fintype.card alpha)
      ≥ (((D % Fintype.card alpha : ℕ) : Rat)
          * ((Fintype.card alpha : Rat) - ((D % Fintype.card alpha : ℕ) : Rat)))
        / (Fintype.card alpha : Rat) := by
    obtain ⟨e⟩ : Nonempty (Fin (Fintype.card alpha) ≃ alpha) :=
      ⟨(Fintype.equivFin alpha).symm⟩
    set ke : Fin (Fintype.card alpha) → ℕ := fun i => k (e i) with hke
    have h1 : ∑ i, ke i = D := by
      have hre : ∑ i : Fin (Fintype.card alpha), ke i
          = ∑ i : Fin (Fintype.card alpha), k (e i) :=
        Finset.sum_congr rfl (fun i _ => rfl)
      rw [hre, Equiv.sum_comp]
      exact hsumN
    have h2 := sum_posPart_ge (Fintype.card alpha) D hm hD ke h1
    have h3 : ∑ i : Fin (Fintype.card alpha),
          posPart ((D : Rat) / Fintype.card alpha) ((ke i : ℕ) : Rat)
        = ∑ x, max (0 : Rat) ((k x : Rat) - (D : Rat) / Fintype.card alpha) := by
      have hpw : ∀ i ∈ (Finset.univ
          : Finset (Fin (Fintype.card alpha))),
          posPart ((D : Rat) / Fintype.card alpha) ((ke i : ℕ) : Rat)
            = max (0 : Rat) ((k (e i) : Rat)
              - (D : Rat) / Fintype.card alpha) := by
        intro i _
        show max (0 : Rat) (((ke i : ℕ) : Rat)
            - (D : Rat) / Fintype.card alpha)
          = max (0 : Rat) ((k (e i) : Rat)
            - (D : Rat) / Fintype.card alpha)
        rfl
      rw [Finset.sum_congr rfl hpw]
      exact Equiv.sum_comp e
        (fun x => max (0 : Rat) ((k x : Rat) - (D : Rat) / Fintype.card alpha))
    rw [← h3]
    exact h2
  calc tv mu (uniformDist alpha)
      = ∑ x, max (0 : Rat) (mass mu x - mass (uniformDist alpha) x) :=
          tv_eq_sum_max mu (uniformDist alpha) (sum_mass mu)
            (sum_mass (uniformDist alpha))
    _ = ∑ x, (1 / (D : Rat))
          * max (0 : Rat) ((k x : Rat) - (D : Rat) / Fintype.card alpha) :=
          Finset.sum_congr rfl (fun x _ => hkey x)
    _ = (1 / (D : Rat))
        * ∑ x, max (0 : Rat)
          ((k x : Rat) - (D : Rat) / Fintype.card alpha) := by
          rw [← Finset.mul_sum]
    _ ≥ (1 / (D : Rat))
        * ((((D % Fintype.card alpha : ℕ) : Rat)
            * ((Fintype.card alpha : Rat) - ((D % Fintype.card alpha : ℕ) : Rat)))
          / (Fintype.card alpha : Rat)) := by
          apply mul_le_mul_of_nonneg_left htrans (by positivity)
    _ = (((D % Fintype.card alpha : ℕ) : Rat)
          * ((Fintype.card alpha : Rat) - ((D % Fintype.card alpha : ℕ) : Rat)))
        / ((Fintype.card alpha : Rat) * D) := by
          field_simp

/-- **The dyadic bound is sharp.** For every nonzero outcome count `m`
and denominator `D` there is a law on `Fin m` whose masses are integer
multiples of `1/D` and whose total variation distance from uniform is
*exactly* `r(m-r)/(mD)`, `r = D % m`: the balanced mass vector with `r`
heavy coordinates `D/m + 1` and `m - r` light coordinates `D/m`.
Together with `tv_ge_of_masses_dyadic` this identifies the dyadic-
granularity TV distance to uniform as an equality. -/
theorem dyadic_bound_is_tight (m D : ℕ) [NeZero m] (hD : 0 < D) :
    ∃ mu : Dist (Fin m), (∀ x, ∃ k : ℕ, mass mu x = (k : Rat) / D)
      ∧ tv mu (uniformDist (Fin m))
        = (((D % m : ℕ) : Rat) * ((m : Rat) - ((D % m : ℕ) : Rat)))
          / ((m : Rat) * D) := by
  classical
  have hm : 0 < m := Nat.pos_of_neZero m
  set f : Fin m → Rat := fun i =>
    (((if (i:ℕ) < D % m then D / m + 1 else D / m : ℕ)) : Rat) / D
  have hnonneg : ∀ i : Fin m, 0 ≤ f i := by
    intro i
    show 0 ≤ (((if (i:ℕ) < D % m then D / m + 1 else D / m : ℕ)) : Rat) / D
    positivity
  have htotal : ∑ i, f i = 1 := by
    show ∑ i : Fin m,
        (((if (i:ℕ) < D % m then D / m + 1 else D / m : ℕ)) : Rat) / D = 1
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_balanced_eq m D hm]
    exact div_self (by exact_mod_cast hD.ne')
  set mu : Dist (Fin m) := Dist.ofFun f hnonneg htotal
  refine ⟨mu, ?_, ?_⟩
  · intro x
    exact ⟨if (x:ℕ) < D % m then D / m + 1 else D / m,
      Dist.mass_ofFun f hnonneg htotal x⟩
  · have hpw : ∀ x : Fin m,
        max (0 : Rat) (mass mu x - mass (uniformDist (Fin m)) x)
          = (1 / (D : Rat))
            * posPart ((D : Rat) / m)
              (((if (x:ℕ) < D % m then D / m + 1 else D / m : ℕ)) : Rat) := by
      intro x
      rw [mass_uniformDist, Fintype.card_fin]
      show max (0 : Rat)
          ((((if (x:ℕ) < D % m then D / m + 1 else D / m : ℕ)) : Rat) / D
            - (m : Rat)⁻¹)
        = (1 / (D : Rat))
          * posPart ((D : Rat) / m)
            (((if (x:ℕ) < D % m then D / m + 1 else D / m : ℕ)) : Rat)
      exact max_zero_div_sub_inv
        (if (x:ℕ) < D % m then D / m + 1 else D / m) D m hD hm
    rw [tv_eq_sum_max mu (uniformDist (Fin m)) (sum_mass mu)
        (sum_mass (uniformDist (Fin m))),
        Finset.sum_congr rfl (fun x _ => hpw x), ← Finset.mul_sum,
        sum_posPart_balanced m D hm]
    ring

end HumanTime
end Shufflemath