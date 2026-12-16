module

public import Shufflemath.FiniteDeck.WordSinglePassGSR
public import Shufflemath.GSRPermutationLaw
public import Shufflemath.FiniteDeck.EulerianBridge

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

/-! ### Exact TV of the single-riffle law -/

/-- Exact semantic TV of the single-riffle law against uniform. -/
theorem tv_singleRiffleLaw_uniform (hn : 0 < s) :
    Dist.tv (singleRiffleLaw s) (GSR.uniformDist (Equiv.Perm (Fin s))) =
      (∑ j : Fin s, (semanticDescentCount s j.val : Rat) *
        |(s.factorial : Rat) * (Nat.choose (2 + s - 1 - j.val) s : Rat) - (2 ^ s : Rat)|) /
        (2 * (s.factorial : Rat) * (2 ^ s : Rat)) := by
  rw [singleRiffleLaw_eq_gsrPermutationLaw s hn]
  exact tv_gsrPermutationLaw_uniform s 2 (by decide) hn

/-- The single-riffle TV equals the executable scalar bridge, in `localTVNum`
form: `Dist.tv = localTVNum s 2 / localTVDen s 2`. -/
theorem tv_singleRiffleLaw_eq_localTV (hn : 0 < s) :
    Dist.tv (singleRiffleLaw s) (GSR.uniformDist (Equiv.Perm (Fin s)))
      = (localTVNum s 2 : Rat) / localTVDen s 2 := by
  rw [tv_singleRiffleLaw_uniform s hn, localTV_eq_tv_pullLaw s 2 (by decide) hn,
    tv_pullLaw_uniform s 2 (by decide) hn]
  norm_cast

theorem localTVNum_4_two : localTVNum 4 2 = 384 := by decide

theorem localTVDen_4_two : localTVDen 4 2 = 768 := by decide

/-- Numeric instance: the exact TV of one riffle on a 4-card deck against
uniform is `1/2`. -/
theorem tv_singleRiffleLaw_four :
    Dist.tv (singleRiffleLaw 4) (GSR.uniformDist (Equiv.Perm (Fin 4))) = 1 / 2 := by
  rw [tv_singleRiffleLaw_eq_localTV 4 (by norm_num), localTVNum_4_two, localTVDen_4_two]
  norm_num

end Shufflemath.FiniteDeck