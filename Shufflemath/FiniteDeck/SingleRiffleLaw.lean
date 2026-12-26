module

public import Shufflemath.FiniteDeck.WordSinglePassGSR
public import Shufflemath.FiniteDeck.EulerianBridge

-- Only what the results use; the full file is `Earlier/FiniteDeck/SingleRiffleLaw.lean`.

@[expose] public section

/-!
# The single-riffle law is the GSR(2) permutation law, with exact TV

`WordSinglePassGSR` identifies each word's one-pass destination map with the
GSR(2) rank shuffle of the word's bit labels, pointwise in the word.  This
module pushes that identification through to the *laws*:

`singleRiffleLaw s` — the single-riffle pushforward of the uniform word law
on `Fin s → Bool` — equals `PermutationLaw.gsrPermutationLaw s 2`, because
`wordLabel` is the bijection `Bool ≃ Fin 2` applied pointwise (`piCongrRight`),
which preserves the uniform label law, and then the two maps agree pointwise.

Combined with `tv_gsrPermutationLaw_uniform` (the exact semantic TV of the
GSR rank law) and `localTV_eq_tv_pullLaw`, this gives the exact TV of the
single-riffle law against uniform, in both semantic and executable-scalar
form:

`Dist.tv (singleRiffleLaw s) uniform = (localTVNum s 2 : Rat) / localTVDen s 2`.

At `s = 4` this evaluates to `1/2`, matching the hand-computed fiber masses
(`104 + 88 + 176 + 16 = 384` over `768`) for the 4-card deck.
-/

namespace Shufflemath.FiniteDeck

variable (s : Nat)

/-- `Bool ≃ Fin 2`: `true ↦ 1`, `false ↦ 0`. -/
def boolFin2 : Bool ≃ Fin 2 where
  toFun b := if b = true then ⟨1, by decide⟩ else ⟨0, by decide⟩
  invFun f := if (f : Nat) = 1 then true else false
  left_inv := by
    intro b
    cases b <;> rfl
  right_inv := by
    intro f
    have hv : (f : Nat) = 0 ∨ (f : Nat) = 1 := by have := f.isLt; omega
    rcases hv with h | h
    · have hf : f = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hf
      rfl
    · have hf : f = ⟨1, by decide⟩ := Fin.ext (by omega)
      subst hf
      rfl

lemma wordLabel_eq_piCongrRight (w : Fin s → Bool) :
    wordLabel s w = (Equiv.piCongrRight (fun _ : Fin s => boolFin2) w : Fin s → Fin 2) := by
  rfl

/-- The `t = 1` word law: the single-riffle pushforward of the uniform word law. -/
noncomputable def singleRiffleLaw : Dist (Equiv.Perm (Fin s)) :=
  (GSR.uniformDist (Fin s → Bool)).map (fun w => (wordDestEquiv s w : Equiv.Perm (Fin s)))

/-- **Law-level correspondence at `t = 1`:** the single-riffle word law is the
GSR(2) permutation law, as distributions on `Equiv.Perm (Fin s)`. -/
theorem singleRiffleLaw_eq_gsrPermutationLaw (hn : 0 < s) :
    singleRiffleLaw s = PermutationLaw.gsrPermutationLaw s 2 (by decide) hn := by
  have hlab : (GSR.uniformDist (Fin s → Bool)).map (wordLabel s)
      = GSR.uniformDist (Fin s → Fin 2) := by
    have h : wordLabel s
        = ⇑(Equiv.piCongrRight (fun _ : Fin s => boolFin2) : (Fin s → Bool) ≃ (Fin s → Fin 2)) :=
      funext (fun w => wordLabel_eq_piCongrRight s w)
    rw [h]
    exact GSR.map_bijective_uniformDist (Equiv.piCongrRight (fun _ : Fin s => boolFin2))
  symm
  calc PermutationLaw.gsrPermutationLaw s 2 (by decide) hn
      = (GSR.uniformDist (Fin s → Fin 2)).map (fun ℓ : Fin s → Fin 2 => (rankEquiv s 2 hn ℓ : Equiv.Perm (Fin s))) := by
        simp only [PermutationLaw.gsrPermutationLaw, GSR.uniformLabels]
    _ = ((GSR.uniformDist (Fin s → Bool)).map (wordLabel s)).map (fun ℓ : Fin s → Fin 2 => (rankEquiv s 2 hn ℓ : Equiv.Perm (Fin s))) := by
        rw [hlab]
    _ = (GSR.uniformDist (Fin s → Bool)).map (fun w => (wordDestEquiv s w : Equiv.Perm (Fin s))) := by
        rw [Convexity.StdSimplex.map_map]
        congr 1
        funext w
        rw [word_single_pass_eq_rankEquiv s hn w]
    _ = singleRiffleLaw s := rfl

end Shufflemath.FiniteDeck
