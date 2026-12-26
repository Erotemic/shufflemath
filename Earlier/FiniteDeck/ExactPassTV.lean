module

public import Mathlib.Tactic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Kernel-checked exact-TV identities for the forward word-model pass law

This module kernel-verifies (`decide`, not `native_decide`) exact
integer-deviation identities for the *production forward-GSR word model*:
the law of `σ_{w₁} ∘ ⋯ ∘ σ_{w_t}`, the composition of `t` independently
uniform cut/mash words `w ∈ {0,1}^s`, where each word acts as the
destination permutation `wordDestFn s w` (L-symbols keep relative order
from `0`; R-symbols from the cut point).

**What is proved.**  For the four-card deck (`s = 4`, `24` permutations,
`16` words) after `t = 11` whole-deck passes, the integer deviation

`dev = ∑_p |M·k_p − D|`,  with `D = 2^(s·t) = 2^44` and `M = s! = 24`
(summed over all `s!` deck permutations; a zero-mass permutation
contributes `D`, which is the missing-mass term, so none is added
separately),

of the pass law equals `481036271616`, by kernel `decide`.  Via the standard
identity `TV = dev / (2·D·M)` (masses `k_p/D` against uniform masses `1/M`,
with `|k_p/D − 1/M| = |M·k_p − D|/(D·M)` and `TV` half the `L1` distance),
this is exact total-variation distance
`2446677 / 2^32` from the uniform law — the value recorded in
`docs/planning/human-time-planner-ledger.md` (H4) and independently computed
by the planner's Python oracle.

**Why a flat mass vector.**  The functional convolution
`law_{t+1} = law_t ∗ noise` re-evaluates the whole law table at every pass
(`24^11 ≈ 2.8·10^15` terms for these parameters), which no kernel can
reduce.  The module instead carries the law as a flat `List Nat` of integer
masses over a fixed enumeration of the `s!` permutations and applies one
pass in gather form,

`newmass[j] = ∑_{i,w} [enum[i] ∘ σ_w = enum[j]] · mass[i]`,

which costs `O(s!² · 2^s)` per pass, needs no table and no permutation
inverses.  Scatter-over-`(deck, word)` pairs grouped by deck is exactly the
gather form, so the two compute the same law.

**Kernel ceiling (honest scope).**  The same construction at `s = 6`
(`720` permutations, `64` words, `t = 8`, target deviation
`3153283586887680`, i.e. TV `17107658349 / 2^41`) is *not*
kernel-`decide`able with this representation: the gather pass costs
`≈ 720² · 64 ≈ 3·10^7` permutation comparisons per pass — roughly `10^3`
times the `s = 4` budget — and `O(s!)` list indexing multiplies that by a
further factor.  The `s = 6` identity therefore remains verified by the
independent Python oracle (see the ledger), not by this module.  Scaling the
Lean verification to `s ≥ 6` needs an `O(1)`-indexing representation (arrays
or a precomputed transition table) and/or `native_decide`; both are future
work and neither is claimed here.

No `sorry`, no custom axioms, no `native_decide`: the headline identity is
checked by the Lean kernel itself.  The deviation-to-TV conversion is
scalar arithmetic (`norm_num`) given the standard identity above; bridging
to the library-level `Dist.tv` of the corresponding finite distribution is
future work.
-/

namespace Shufflemath.FiniteDeck

open Equiv

/-! ### The word-destination permutation -/

/-- For a cut/mash word `w : Fin s → Bool` (`w j = true` marks position `j`
as belonging to the right pile), `wordDestFn s w` is the destination
permutation of the one-pass shuffle: L-symbols (`¬ w j`) receive
destinations `0, 1, 2, …` in source order, and R-symbols (`w j`) receive
destinations `cut, cut+1, …`, where `cut` is the number of L-symbols.
The `Fin s` bound is proved by counting: the same-pile symbols strictly
before `i`, together with `i` itself, form a subset of `i`'s pile. -/
def wordDestFn (s : Nat) : (Fin s → Bool) → Fin s → Fin s :=
  fun w i =>
    let isR : Fin s → Prop := fun j => w j = true
    let cut := (Finset.univ.filter (fun a : Fin s => ¬ isR a)).card
    let cardR := (Finset.univ.filter isR).card
    let rBefore := (Finset.univ.filter (fun j : Fin s => isR j ∧ (j : Nat) < (i : Nat))).card
    let lBefore := (Finset.univ.filter (fun j : Fin s => ¬ isR j ∧ (j : Nat) < (i : Nat))).card
    if h : w i = true then
      ⟨cut + rBefore, by
        have hpart : cardR + cut = s := by
          have hp := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin s))) isR
          rw [Finset.card_univ, Fintype.card_fin] at hp
          exact hp
        have hrB : rBefore + 1 ≤ cardR := by
          have hsub : (Finset.univ.filter (fun j : Fin s => isR j ∧ (j:ℕ) < (i:ℕ))) ∪
              ({i} : Finset (Fin s)) ⊆ Finset.univ.filter isR := by
            intro j hj
            rw [Finset.mem_union, Finset.mem_singleton] at hj
            rcases hj with (hj | hi)
            · have hj' := Finset.mem_filter.mp hj
              exact Finset.mem_filter.mpr ⟨hj'.1, hj'.2.1⟩
            · rw [hi]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          have hdisj : Disjoint
              (Finset.univ.filter (fun j : Fin s => isR j ∧ (j:ℕ) < (i:ℕ)))
              ({i} : Finset (Fin s)) := by
            rw [Finset.disjoint_left]
            intro j hj hj'
            rw [Finset.mem_singleton] at hj'
            subst hj'
            rw [Finset.mem_filter] at hj
            exact Nat.lt_irrefl _ hj.2.2
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton] at hle
          exact hle
        omega⟩
    else
      ⟨lBefore, by
        have hlB : lBefore + 1 ≤ cut := by
          have hsub : (Finset.univ.filter (fun j : Fin s => ¬ isR j ∧ (j:ℕ) < (i:ℕ))) ∪
              ({i} : Finset (Fin s)) ⊆ Finset.univ.filter (fun a : Fin s => ¬ isR a) := by
            intro j hj
            rw [Finset.mem_union, Finset.mem_singleton] at hj
            rcases hj with (hj | hi)
            · have hj' := Finset.mem_filter.mp hj
              exact Finset.mem_filter.mpr ⟨hj'.1, hj'.2.1⟩
            · rw [hi]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          have hdisj : Disjoint
              (Finset.univ.filter (fun j : Fin s => ¬ isR j ∧ (j:ℕ) < (i:ℕ)))
              ({i} : Finset (Fin s)) := by
            rw [Finset.disjoint_left]
            intro j hj hj'
            rw [Finset.mem_singleton] at hj'
            subst hj'
            rw [Finset.mem_filter] at hj
            exact Nat.lt_irrefl _ hj.2.2
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton] at hle
          exact hle
        have hcut : cut ≤ s := by
          have hc := Finset.card_filter_le (Finset.univ : Finset (Fin s)) (fun a => ¬ isR a)
          rw [Finset.card_univ, Fintype.card_fin] at hc
          exact hc
        omega⟩

/-! ### The four-card pipeline -/

/-- The `16` cut/mash words for `s = 4`, enumerated by bit-pattern. -/
def words4 : List (Fin 4 → Bool) :=
  (List.range 16).map (fun n => fun i => n.testBit (i : Nat))

/-- The `16` word-destination permutations for `s = 4`. -/
def sigmas4 : List (Fin 4 → Fin 4) := words4.map (wordDestFn 4)

/-- A fixed enumeration of the `24` permutations of `Fin 4`, as bare
functions (via the computable `permsOfList`; Mathlib's `Fintype (Perm α)`
instance routes through `Classical.choice` and does not reduce). -/
def enum4 : List (Fin 4 → Fin 4) :=
  (permsOfList (List.finRange 4) : List (Perm (Fin 4))).map (fun p => (p : Fin 4 → Fin 4))

/-- Pointwise equality of two `Fin 4 → Fin 4` functions, as a `Bool`. -/
def feq4 (f g : Fin 4 → Fin 4) : Bool :=
  (List.finRange 4).all fun i => f i == g i

/-- Sum of `f` over `List.range n` (a fold; `List.sum` takes no function). -/
def sumN (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun acc x => acc + f x) 0

/-- One whole-deck pass in gather form: `newmass[j]` is the total mass of
the `(deck, word)` pairs whose composition lands on `enum4[j]`. -/
def pass4 (mass : List Nat) : List Nat :=
  (List.range 24).map fun j =>
    sumN 24 (fun i =>
      sumN 16 (fun w =>
        if feq4 (enum4[i]! ∘ sigmas4[w]!) (enum4[j]!) then mass[i]! else 0))

/-- The initial law: unit mass on the identity permutation. -/
def mass0 : List Nat :=
  (List.range 24).map fun i => if feq4 (enum4[i]!) id then 1 else 0

/-- The law of the `11`-pass forward word model, as integer masses over
denominator `D = 2^44`. -/
def law11 : List Nat :=
  (List.range 11).foldl (fun m _ => pass4 m) mass0

/-- The integer deviation `∑_p |M·k_p − D|` of a mass vector, for `s = 4`,
`t = 11` (`D = 2^44`, `M = 24`).  The sum runs over *all* `s!` deck
permutations; a zero-mass permutation contributes `|0 − D| = D`, which is
exactly the missing-mass term `(M − |supp|)·D`, so no separate support
term is needed (and adding one would double-count).  This equals
`2·D·M·TV` for every mass vector, at every support size. -/
def dev4 (mass : List Nat) : Nat :=
  let D := 2^44
  sumN 24 (fun i =>
    let x := 24 * mass[i]!
    if D ≤ x then x - D else D - x)

/-! ### The kernel-checked identities -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **Kernel-checked exact deviation.**  The `11`-pass forward word model on
a four-card deck has integer deviation `481036271616`, proved by kernel
`decide +kernel` (no `native_decide`, no `sorry`; 2026-12-23 speedup, guide 3
§1.1: file build 38-41 s -> 17 s). -/
theorem dev4_law11 : dev4 law11 = 481036271616 := by decide +kernel

/-- The exact total-variation distance from the uniform law implied by
`dev4_law11` via `TV = dev / (2·D·M)`: `2446677 / 2^32`. -/
theorem tv4_law11 :
    (dev4 law11 : ℚ) / (2 * (2^44 : ℚ) * 24) = 2446677 / 2^32 := by
  norm_num [dev4_law11]

end Shufflemath.FiniteDeck