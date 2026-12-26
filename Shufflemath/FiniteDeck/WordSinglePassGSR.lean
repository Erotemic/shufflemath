module

public import Shufflemath.FiniteDeck.WordDestEquiv
public import Shufflemath.GSRF42

@[expose] public section

/-!
# One physical cut/mash pass is exactly a GSR(2) rank shuffle

The production one-pass map `wordDestFn s w` (from `ExactPassTV`) sends the
`k`-th L-symbol to destination `k` and the `k`-th R-symbol to destination
`cut + k`.  The GSR machinery (from `GSRF42`) sorts positions by the flattened
key `keyNat n a ℓ i = (ℓ i).val * n + i.val` and sends position `i` to its
rank `rankVal n a ℓ i`, packaged as `rankEquiv n a hn ℓ`.

This module proves the pointwise identification at **every** deck size
`0 < s`: labeling each position `1` on R-symbols and `0` on L-symbols
(`wordLabel s w : Fin s → Fin 2`),

`wordDestEquiv s w = rankEquiv s 2 hn (wordLabel s w)`.

The proof is a key-set identity per label case: for an R-symbol `i`,
`keyBelow` is the disjoint union of all L-positions and the R-positions
before `i`, whose cardinalities are `cutOf` and `rCount`; for an L-symbol,
`keyBelow` is exactly the set of L-positions before `i`, whose cardinality is
`lCount`.  These are precisely the two branches of `wordDestFn_val`.

This is the `t = 1` base case of the scalable Eulerian program: the
`t`-pass word law has descent-constant mass `C(2^t + s − 1 − d, s)/2^(ts)`
(verified numerically, see the planner ledger), i.e. the `GSR(2^t)`
label law — but the pointwise correspondence for `t ≥ 2` remains open;
the naive accumulated-label packings are numerically falsified.  No
`sorry`, no `native_decide`, no new axioms.
-/

namespace Shufflemath.FiniteDeck

open Finset

variable (s : Nat)

/-- Bit label of a cut/mash word: position `i` gets label `1` on R-symbols,
`0` on L-symbols. -/
def wordLabel (w : Fin s → Bool) : Fin s → Fin 2 :=
  fun i => if w i = true then ⟨1, by decide⟩ else ⟨0, by decide⟩

@[simp] lemma wordLabel_val (w : Fin s → Bool) (i : Fin s) :
    (wordLabel s w i).val = if w i = true then 1 else 0 := by
  by_cases hw : w i = true
  · simp [wordLabel, hw]
  · simp [wordLabel, hw]

/-- Value bridge: the GSR rank of the bit labels of a word is the
`keyBelow` cardinality. -/
lemma rankEquiv_wordLabel_val (hn : 0 < s) (w : Fin s → Bool) (i : Fin s) :
    (rankEquiv s 2 hn (wordLabel s w) i).val = (keyBelow s 2 (wordLabel s w) i).card := by
  simp (config := { zeta := true }) only [rankEquiv, Equiv.coe_ofBijective, rankVal]

/-- **One physical cut/mash pass is exactly the GSR(2) rank shuffle** of the
word's bit labels, for every deck size `0 < s` and every word. -/
theorem word_single_pass_eq_rankEquiv (hn : 0 < s) (w : Fin s → Bool) :
    wordDestEquiv s w = rankEquiv s 2 hn (wordLabel s w) := by
  refine Equiv.ext (fun i => Fin.ext ?_)
  rw [wordDestEquiv_coe, wordDestFn_val, rankEquiv_wordLabel_val s hn w]
  by_cases hw : w i = true
  · -- R-symbol: destination = cut + (# R before i) = (# L) + (# R before i)
    rw [ite_eq_left hw]
    have hset : keyBelow s 2 (wordLabel s w) i
        = (univ.filter (fun k : Fin s => ¬ w k = true))
            ∪ (univ.filter (fun k : Fin s => w k = true ∧ (k : Nat) < (i : Nat))) := by
      ext k
      simp only [keyBelow, mem_filter, mem_union, mem_univ, true_and, keyNat, wordLabel_val]
      by_cases hwk : w k = true
      · rw [ite_eq_left hwk, ite_eq_left hw]
        constructor
        · intro hk
          exact Or.inr ⟨hwk, by omega⟩
        · intro hk
          rcases hk with hnk | ⟨hwk', hki⟩
          · exact absurd hwk hnk
          · omega
      · rw [ite_eq_right hwk, ite_eq_left hw]
        have hkl : (k : Nat) < s := k.isLt
        constructor
        · intro _
          exact Or.inl hwk
        · intro hk
          rcases hk with hnk | ⟨hwk', hki⟩
          · omega
          · exact absurd hwk' hwk
    have hdisj : Disjoint (univ.filter (fun k : Fin s => ¬ w k = true))
        (univ.filter (fun k : Fin s => w k = true ∧ (k : Nat) < (i : Nat))) := by
      rw [disjoint_left]
      intro k hk hk'
      simp only [mem_filter, mem_univ, true_and] at hk hk'
      exact hk hk'.1
    rw [hset, card_union_of_disjoint hdisj]
    rfl
  · -- L-symbol: destination = (# L before i)
    rw [ite_eq_right hw]
    have hset : keyBelow s 2 (wordLabel s w) i
        = univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat)) := by
      ext k
      simp only [keyBelow, mem_filter, mem_univ, true_and, keyNat, wordLabel_val]
      by_cases hwk : w k = true
      · rw [ite_eq_left hwk, ite_eq_right hw]
        have hil : (i : Nat) < s := i.isLt
        constructor
        · intro hk
          exfalso
          omega
        · intro hk
          exact absurd hwk hk.1
      · rw [ite_eq_right hwk, ite_eq_right hw]
        constructor
        · intro hk
          exact ⟨hwk, by omega⟩
        · rintro ⟨_, hki⟩
          omega
    rw [hset]
    rfl

end Shufflemath.FiniteDeck
