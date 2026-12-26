module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace HumanTime

/-!
# Cut-tree lemma: the forced cuts to make every card riffle-able — arithmetic core

The candidate joint bound `T >= 246 s` at (N = 500, eps = 1/1000, reference
profile, cap 50) is `228 s` of riffles (certified) plus `18 s` of forced cuts
(9 cuts at the reference cut cost 2 s). The `18 s` term is the **cut-tree
lemma**: starting from a single pile of `N`, every card must pass through a
pile of size `<= cap` at some point (a never-riffled card fixes its position,
forcing `TV >= 1 - 1/N > eps`), and only `cut` splits a pile above cap (a route
requires all input piles `<= cap`; a stack only merges). Let `g(m)` be the
minimum number of cuts so that every card of an `m`-pile has been in a pile of
size `<= cap`. Then

```
g(m) = 0                for m <= cap,
g(m) = 1 + min_{1<=k<m} (g(k) + g(m-k))    for m > cap,
```

(the first cut splits the pile; the two parts then evolve independently), and
the cut-tree lemma says `g(m) = ceil(m/cap) - 1`.

The grammar-level reduction ("the true schedule's cuts form a splitting tree,
so its cut count is at least the DP minimum"; stacks never help) is the paper
argument of `docs/planning/2026-12-17-joint-resource-bound-probe.md`, verified
by relaxed BFS for every `n <= 12, cap <= 5` with and without zero-cost stacks
(34/34 match). This module certifies the **arithmetic core**: with
`chunkCount cap m = ceil(m/cap) = (m + cap - 1)/cap`:

* `chunkCount` is superadditive (Theorem `chunkCount_add_le`), the ceiling
  inequality `ceil((a+b)/cap) <= ceil(a/cap) + ceil(b/cap)`;
* the split minimum `min_{1<=k<m} ((chunk k - 1) + (chunk (m-k) - 1))` equals
  `chunkCount cap m - 2`, attained at `k = cap` (Theorem
  `split_min_sub_eq`);
* the closed form `g := chunkCount cap · - 1` solves the DP recursion
  (`cover_dp_solves`) and is its unique solution (`cover_dp_unique`, by strong
  induction);
* the 9-cut term: `chunkCount 50 500 - 1 = 9` (`forced_cuts_500_cap_50`).

All arithmetic is over exact naturals; no floating point.
-/

/-- **Chunk count.** `chunkCount cap m = ceil(m/cap) = (m + cap - 1)/cap`: the
number of piles of size at most `cap` needed to cover `m` cards. The forced
cut count for an `m`-pile is `chunkCount cap m - 1`. -/
def chunkCount (cap m : ℕ) : ℕ := (m + cap - 1) / cap

lemma chunkCount_zero (cap : ℕ) : chunkCount cap 0 = 0 := by
  cases cap with
  | zero => simp [chunkCount]
  | succ cap =>
    simp only [chunkCount]
    exact Nat.div_eq_of_lt (by omega)

/-- **Ceiling property.** `m <= chunkCount cap m * cap` for `cap >= 1`: the
chunk count really covers the pile. -/
lemma chunkCount_mul_ge (cap m : ℕ) (hcap : 1 ≤ cap) :
    m ≤ chunkCount cap m * cap := by
  have hcap0 : 0 < cap := by omega
  have hmod : (m + cap - 1) % cap < cap := Nat.mod_lt _ hcap0
  have hdecomp : (m + cap - 1) % cap + cap * ((m + cap - 1) / cap) = m + cap - 1 :=
    Nat.mod_add_div _ _
  have hcomm : cap * ((m + cap - 1) / cap) = chunkCount cap m * cap := by
    simp only [chunkCount, Nat.mul_comm]
  rw [hcomm] at hdecomp
  -- make the remainder an opaque atom: omega drops `%` hypotheses with
  -- non-constant modulus, and sees the product only as one monomial atom
  set r := (m + cap - 1) % cap with hr
  have hle : r ≤ cap - 1 := by omega
  suffices hgen : ∀ X : ℕ, r + X = m + cap - 1 → m ≤ X from hgen _ hdecomp
  intro X hX
  omega

lemma chunkCount_pos (cap m : ℕ) (hcap : 1 ≤ cap) (hm : 1 ≤ m) :
    1 ≤ chunkCount cap m := by
  have h : cap / cap ≤ (m + cap - 1) / cap :=
    Nat.div_le_div_right (by omega : cap ≤ m + cap - 1)
  rw [Nat.div_self (by omega : 0 < cap)] at h
  exact h

lemma chunkCount_le_cap (cap m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ cap) :
    chunkCount cap m = 1 := by
  have hdecomp : m + cap - 1 = cap + (m - 1) := by omega
  simp only [chunkCount]
  rw [hdecomp, Nat.add_div_of_dvd_right (Nat.dvd_refl cap),
    Nat.div_self (by omega : 0 < cap), Nat.div_eq_of_lt (by omega : m - 1 < cap)]

/-- **Superadditivity (the ceiling inequality).**
`chunkCount cap (a+b) <= chunkCount cap a + chunkCount cap b`. -/
lemma chunkCount_add_le (cap a b : ℕ) (hcap : 1 ≤ cap) :
    chunkCount cap (a + b) ≤ chunkCount cap a + chunkCount cap b := by
  have h1 : a + b + cap - 1
      ≤ (chunkCount cap a + chunkCount cap b) * cap + (cap - 1) := by
    have hab : a + b ≤ chunkCount cap a * cap + chunkCount cap b * cap :=
      Nat.add_le_add (chunkCount_mul_ge cap a hcap) (chunkCount_mul_ge cap b hcap)
    have habY : a + b ≤ (chunkCount cap a + chunkCount cap b) * cap := by
      rw [Nat.add_mul]
      exact hab
    have hred : a + b + cap - 1 = a + b + (cap - 1) := by omega
    rw [hred]
    exact Nat.add_le_add_right habY (cap - 1)
  calc chunkCount cap (a + b)
      = (a + b + cap - 1) / cap := by simp only [chunkCount]
    _ ≤ ((chunkCount cap a + chunkCount cap b) * cap + (cap - 1)) / cap :=
        Nat.div_le_div_right h1
    _ = chunkCount cap a + chunkCount cap b := by
        rw [Nat.add_div_of_dvd_right (Nat.dvd_mul_left cap _),
          Nat.mul_comm (chunkCount cap a + chunkCount cap b) cap,
          Nat.mul_div_cancel_left _ (by omega : 0 < cap),
          Nat.div_eq_of_lt (by omega : cap - 1 < cap)]
        omega

/-- **Chunk-step identity.** For `m > cap`: `chunkCount cap m =
chunkCount cap (m - cap) + 1` (cutting off a full chunk). -/
lemma chunkCount_sub (cap m : ℕ) (hcap : 1 ≤ cap) (hm : cap < m) :
    chunkCount cap m = chunkCount cap (m - cap) + 1 := by
  have h1 : m + cap - 1 = (m - 1) + cap := by omega
  have h2 : m - cap + cap - 1 = m - 1 := by omega
  simp only [chunkCount] at *
  rw [h1, h2, Nat.add_comm (m - 1) cap,
    Nat.add_div_of_dvd_right (Nat.dvd_refl cap),
    Nat.div_self (by omega : 0 < cap)]
  omega

/-- **Split minimum.** For `cap < m`, the minimum over proper splits
`1 <= k < m` of `(chunkCount cap k - 1) + (chunkCount cap (m-k) - 1)` is
`chunkCount cap m - 2`: superadditivity bounds every split from below, and
`k = cap` attains the bound (a full chunk plus the remainder). -/
lemma split_min_sub_eq (cap m : ℕ) (hcap : 1 ≤ cap) (hm : cap < m) :
    ((Finset.Ico 1 m).image
      (fun k => (chunkCount cap k - 1) + (chunkCount cap (m - k) - 1))).min'
      (Finset.image_nonempty.mpr (Finset.nonempty_Ico.mpr (by omega)))
    = chunkCount cap m - 2 := by
  apply le_antisymm
  · apply Finset.min'_le
    refine Finset.mem_image.mpr ⟨cap, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    show (chunkCount cap cap - 1) + (chunkCount cap (m - cap) - 1)
        = chunkCount cap m - 2
    have hc1 : chunkCount cap cap = 1 := chunkCount_le_cap cap cap (by omega) (by omega)
    have hsub := chunkCount_sub cap m hcap hm
    have hpos := chunkCount_pos cap (m - cap) hcap (by omega)
    omega
  · apply Finset.le_min'
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨k, hk, rfl⟩
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkm : k < m := (Finset.mem_Ico.mp hk).2
    have hsup : chunkCount cap (k + (m - k))
        ≤ chunkCount cap k + chunkCount cap (m - k) :=
      chunkCount_add_le cap k (m - k) hcap
    have hsum : k + (m - k) = m := by omega
    rw [hsum] at hsup
    have hp1 := chunkCount_pos cap k hcap hk1
    have hp2 := chunkCount_pos cap (m - k) hcap (by omega)
    omega

/-- **The closed form solves the cut DP.** `g := chunkCount cap · - 1`
satisfies the base equation `g m = 0` for `m <= cap` and the recursion
`g m = 1 + min_{1<=k<m} (g k + g (m-k))` for `m > cap`. -/
theorem cover_dp_solves (cap : ℕ) (hcap : 1 ≤ cap) :
    (∀ m, m ≤ cap → chunkCount cap m - 1 = 0) ∧
    (∀ m (h : cap < m),
      chunkCount cap m - 1
        = 1 + ((Finset.Ico 1 m).image
          (fun k => (chunkCount cap k - 1) + (chunkCount cap (m - k) - 1))).min'
          (Finset.image_nonempty.mpr (Finset.nonempty_Ico.mpr (by omega)))) := by
  constructor
  · intro m hm
    cases m with
    | zero => rw [chunkCount_zero]
    | succ m => rw [chunkCount_le_cap cap (m + 1) (by omega) hm]
  · intro m h
    rw [split_min_sub_eq cap m hcap h]
    have hsub := chunkCount_sub cap m hcap h
    have hpos := chunkCount_pos cap (m - cap) hcap (by omega)
    omega

/-- **The cut-tree lemma (uniqueness).** Any `g : ℕ → ℕ` satisfying the cut DP
equations — `g m = 0` for `m <= cap` and
`g m = 1 + min_{1<=k<m} (g k + g (m-k))` for `m > cap` — equals
`chunkCount cap m - 1 = ceil(m/cap) - 1`. Strong induction: below cap the
base equation pins `g`; above cap the recursion's split minimum is pinned by
superadditivity from below and attained at `k = cap`. -/
theorem cover_dp_unique (cap : ℕ) (hcap : 1 ≤ cap) (g : ℕ → ℕ)
    (hbase : ∀ m, m ≤ cap → g m = 0)
    (hrec : ∀ m (h : cap < m),
      g m = 1 + ((Finset.Ico 1 m).image (fun k => g k + g (m - k))).min'
        (Finset.image_nonempty.mpr (Finset.nonempty_Ico.mpr (by omega)))) :
    ∀ m, g m = chunkCount cap m - 1 := by
  intro m
  refine Nat.strong_induction_on m fun k ih => ?_
  by_cases hk : k ≤ cap
  · rw [hbase k hk]
    cases k with
    | zero => rw [chunkCount_zero]
    | succ k => rw [chunkCount_le_cap cap (k + 1) (by omega) hk]
  · replace hk : cap < k := by omega
    rw [hrec k hk]
    have hmin : ((Finset.Ico 1 k).image (fun j => g j + g (k - j))).min'
        (Finset.image_nonempty.mpr (Finset.nonempty_Ico.mpr (by omega)))
      = chunkCount cap k - 2 := by
      apply le_antisymm
      · apply Finset.min'_le
        refine Finset.mem_image.mpr ⟨cap, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        show g cap + g (k - cap) = chunkCount cap k - 2
        have hgcap : g cap = chunkCount cap cap - 1 := ih cap (by omega)
        have hgmc : g (k - cap) = chunkCount cap (k - cap) - 1 :=
          ih (k - cap) (by omega)
        rw [hgcap, hgmc, chunkCount_le_cap cap cap (by omega) (by omega)]
        have hsub := chunkCount_sub cap k hcap hk
        have hpos := chunkCount_pos cap (k - cap) hcap (by omega)
        omega
      · apply Finset.le_min'
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjm : j < k := (Finset.mem_Ico.mp hj).2
        have hgj : g j = chunkCount cap j - 1 := ih j (by omega)
        have hgmk : g (k - j) = chunkCount cap (k - j) - 1 :=
          ih (k - j) (by omega)
        rw [hgj, hgmk]
        have hsup : chunkCount cap (j + (k - j))
            ≤ chunkCount cap j + chunkCount cap (k - j) :=
          chunkCount_add_le cap j (k - j) hcap
        have hsum : j + (k - j) = k := by omega
        rw [hsum] at hsup
        have hp1 := chunkCount_pos cap j hcap hj1
        have hp2 := chunkCount_pos cap (k - j) hcap (by omega)
        omega
    rw [hmin]
    have hsub := chunkCount_sub cap k hcap hk
    have hpos := chunkCount_pos cap (k - cap) hcap (by omega)
    omega

/-- **The 9-cut term.** At (N = 500, cap = 50), covering the single pile forces
`chunkCount 50 500 - 1 = 9` cuts — 18 s at the reference cut cost 2 s, the
handling term of the candidate joint bound `T >= 246 s`. -/
theorem forced_cuts_500_cap_50 : chunkCount 50 500 - 1 = 9 := by
  norm_num [chunkCount]

end HumanTime
end Shufflemath