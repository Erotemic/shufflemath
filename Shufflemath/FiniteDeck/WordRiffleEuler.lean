module

public import Shufflemath.FiniteDeck.SingleRiffleLaw
public import Shufflemath.FiniteDeck.BinaryStableSort

@[expose] public section

/-!
# The t-fold riffle word law is the GSR(2^t) permutation law, with exact TV

`SingleRiffleLaw` identifies the one-pass word law with `gsrPermutationLaw s 2`.
This module iterates that identification to **every pass count**: the `t`-fold
convolution power of the single-riffle law is the GSR(`2^t`) rank permutation
law, for every deck size and every `t`.

The composition step is the law-level GSR convolution

`conv (gsrPermutationLaw s b) (gsrPermutationLaw s a) = gsrPermutationLaw s (a * b)`,

derived from `BinaryStableSort.conv_pullLaw` by transporting through the
`symm` anti-homomorphism (`perm_symm_mul`, `conv_map_symm`) and using
injectivity of the `symm` pushforward (`map_symm_injective`).  The induction
step then closes by `gsr_congr` (parameter congruence by proof irrelevance)
with `2 * 2^t = 2^(t+1)`.

Composed with `tv_gsrPermutationLaw_uniform` (the Eulerian semantic sum) and
`localTV_eq_tv_pullLaw`, every pass count gets an exact TV against uniform in
both semantic and executable-scalar form:

`Dist.tv (powConv (singleRiffleLaw s) t) uniform = localTVNum s (2^t) / localTVDen s (2^t)`.

At `s = 4`, `t = 11` this pins the exact value `2446677 / 2^32`, tying the
convolution law to the kernel-checked `dev4_law11 = 481036271616` deviation of
`ExactPassTV`.
-/

namespace Shufflemath.FiniteDeck

variable (s : Nat)

/-- `symm` is an **anti-homomorphism** for `*` on permutations:
`(a * b).symm = b.symm * a.symm`.  (`*` applies its right factor first, so the
inverse of a product reverses the factors.) -/
lemma perm_symm_mul (a b : Equiv.Perm (Fin s)) : (a * b).symm = b.symm * a.symm := by
  rw [perm_mul_eq_trans_flip, Equiv.symm_trans, ← perm_mul_eq_trans_flip]

/-- The mass of a `symm`-pushforward at `p` is the mass at `p.symm`. -/
lemma mass_map_symm (σ : Dist (Equiv.Perm (Fin s))) (p : Equiv.Perm (Fin s)) :
    Dist.mass (σ.map (fun q => q.symm)) p = Dist.mass σ p.symm := by
  classical
  rw [Dist.map_mass_eq_univ_fiber]
  show (∑ q : Equiv.Perm (Fin s), if q.symm = p then σ.mass q else 0) = σ.mass p.symm
  have key : ∀ q : Equiv.Perm (Fin s),
      (if q.symm = p then σ.mass q else 0) = (if q = p.symm then σ.mass p.symm else 0) := by
    intro q
    by_cases h : q.symm = p
    · have hq : q = p.symm := by rw [← Equiv.symm_symm q, h]
      rw [hq]
      simp [Equiv.symm_symm]
    · have hq : ¬(q = p.symm) := by
        intro hq'
        exact h (by rw [hq', Equiv.symm_symm])
      simp [h, hq]
  rw [Finset.sum_congr rfl (fun q _ => key q), Finset.sum_ite_eq']
  simp

/-- Pushforward by `symm` is injective on distributions (`symm ∘ symm = id`). -/
lemma map_symm_injective (S T : Dist (Equiv.Perm (Fin s)))
    (h : S.map (fun p => p.symm) = T.map (fun p => p.symm)) : S = T := by
  have h2 := congrArg (fun U => U.map (fun p => p.symm)) h
  rw [Convexity.StdSimplex.map_map, Convexity.StdSimplex.map_map] at h2
  have hid : (fun x : Equiv.Perm (Fin s) => (fun p => p.symm) ((fun p => p.symm) x)) = id := by
    funext x
    exact Equiv.symm_symm x
  rw [hid, Convexity.StdSimplex.map_id, Convexity.StdSimplex.map_id] at h2
  exact h2

/-- **Flip-inversion identity for product laws**: pushing `distProductFinsupp μ ν`
through `(x, y) ↦ (y.symm, x.symm)` is the product law of the `symm`-pushforwards
in swapped order. -/
lemma distProductFinsupp_map_symm_prod (μ ν : Dist (Equiv.Perm (Fin s))) :
    (distProductFinsupp μ ν).map (fun z : Equiv.Perm (Fin s) × Equiv.Perm (Fin s) => (z.2.symm, z.1.symm))
      = distProductFinsupp (ν.map (fun p => p.symm)) (μ.map (fun p => p.symm)) := by
  classical
  have hmass : ∀ (p q : Dist (Equiv.Perm (Fin s))) (a b : Equiv.Perm (Fin s)),
      Dist.mass (distProductFinsupp p q) (a, b) = Dist.mass p a * Dist.mass q b := by
    intro p q a b
    exact distProductFinsupp_mass p q a b
  have hflip : ∀ z : Equiv.Perm (Fin s) × Equiv.Perm (Fin s),
      Dist.mass ((distProductFinsupp μ ν).map (fun w => (w.2.symm, w.1.symm))) z
      = Dist.mass μ z.2.symm * Dist.mass ν z.1.symm := by
    intro z
    rw [Dist.map_mass_eq_univ_fiber]
    show (∑ w : Equiv.Perm (Fin s) × Equiv.Perm (Fin s),
        if (w.2.symm, w.1.symm) = z then Dist.mass (distProductFinsupp μ ν) w else 0)
        = Dist.mass μ z.2.symm * Dist.mass ν z.1.symm
    have key : ∀ w : Equiv.Perm (Fin s) × Equiv.Perm (Fin s),
        (if (w.2.symm, w.1.symm) = z then Dist.mass (distProductFinsupp μ ν) w else 0)
        = (if w = (z.2.symm, z.1.symm)
          then Dist.mass (distProductFinsupp μ ν) (z.2.symm, z.1.symm) else 0) := by
      intro w
      by_cases hc : (w.2.symm, w.1.symm) = z
      · have h1 : w.2.symm = z.1 := congrArg Prod.fst hc
        have h2 : w.1.symm = z.2 := congrArg Prod.snd hc
        have e1 : w.2 = z.1.symm := by rw [← Equiv.symm_symm w.2, h1]
        have e2 : w.1 = z.2.symm := by rw [← Equiv.symm_symm w.1, h2]
        have hw : w = (z.2.symm, z.1.symm) := Prod.ext e2 e1
        rw [hw]
        simp
      · have hneg : ¬(w = (z.2.symm, z.1.symm)) := by
          intro hw'
          exact hc (by rw [hw']; simp)
        simp [hc, hneg]
    rw [Finset.sum_congr rfl (fun w _ => key w), Finset.sum_ite_eq']
    simp
    exact distProductFinsupp_mass μ ν z.2.symm z.1.symm
  ext z
  change Dist.mass ((distProductFinsupp μ ν).map (fun w => (w.2.symm, w.1.symm))) z
      = Dist.mass (distProductFinsupp (ν.map (fun p => p.symm)) (μ.map (fun p => p.symm))) z
  cases z with
  | mk x y =>
    rw [hflip]
    show Dist.mass μ y.symm * Dist.mass ν x.symm
        = Dist.mass (distProductFinsupp (ν.map (fun p => p.symm)) (μ.map (fun p => p.symm))) (x, y)
    rw [hmass, mass_map_symm s ν x, mass_map_symm s μ y]
    ring

/-- **The `symm` anti-homomorphism for convolution**: pushing a convolution
through `symm` reverses the two factors. -/
lemma conv_map_symm (μ ν : Dist (Equiv.Perm (Fin s))) :
    (conv μ ν).map (fun p => p.symm)
      = conv (ν.map (fun p => p.symm)) (μ.map (fun p => p.symm)) := by
  have e1 : (conv μ ν).map (fun p => p.symm)
      = (distProductFinsupp μ ν).map (fun z => (z.1 * z.2).symm) := by
    show ((distProductFinsupp μ ν).map (fun z => z.1 * z.2)).map (fun p => p.symm)
        = (distProductFinsupp μ ν).map (fun z => (z.1 * z.2).symm)
    rw [Convexity.StdSimplex.map_map]
  have e2 : (distProductFinsupp μ ν).map (fun z => (z.1 * z.2).symm)
      = (distProductFinsupp μ ν).map (fun z => z.2.symm * z.1.symm) := by
    rw [show (fun z : Equiv.Perm (Fin s) × Equiv.Perm (Fin s) => (z.1 * z.2).symm)
        = (fun z => z.2.symm * z.1.symm) from funext (fun z => perm_symm_mul s z.1 z.2)]
  have e3 : (distProductFinsupp μ ν).map (fun z => z.2.symm * z.1.symm)
      = ((distProductFinsupp μ ν).map (fun z => (z.2.symm, z.1.symm))).map (fun w => w.1 * w.2) := by
    rw [Convexity.StdSimplex.map_map]
  rw [e1, e2, e3, distProductFinsupp_map_symm_prod s μ ν]
  rfl

/-- **GSR law composition**: convolving two GSR rank laws (first factor `b`,
second factor `a`, matching `conv_pullLaw`'s parameter order) is the GSR law of
the product parameter. -/
theorem gsr_conv (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hn : 0 < s) :
    conv (PermutationLaw.gsrPermutationLaw s b hb hn)
        (PermutationLaw.gsrPermutationLaw s a ha hn)
      = PermutationLaw.gsrPermutationLaw s (a * b) (mul_pos ha hb) hn := by
  apply map_symm_injective s
  rw [conv_map_symm s]
  have hp1 : (PermutationLaw.gsrPermutationLaw s a ha hn).map (fun p => p.symm)
      = BinaryStableSort.pullLaw s a ha hn := rfl
  have hp2 : (PermutationLaw.gsrPermutationLaw s b hb hn).map (fun p => p.symm)
      = BinaryStableSort.pullLaw s b hb hn := rfl
  rw [hp1, hp2, BinaryStableSort.conv_pullLaw s a b ha hb hn]
  rfl

/-- GSR-law parameter congruence: equal parameters give equal laws, whatever
the positivity proofs are (proof irrelevance after `subst`). -/
lemma gsr_congr (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hn : 0 < s) (h : a = b) :
    PermutationLaw.gsrPermutationLaw s a ha hn = PermutationLaw.gsrPermutationLaw s b hb hn := by
  subst h
  rfl

/-- The recursor step of `powConv`, stated so the induction can `rw` it. -/
lemma powConv_succ' (W : Dist (Equiv.Perm (Fin s))) (t : Nat) :
    powConv W (t + 1) = conv (powConv W t) W := rfl

/-- **The general t-pass correspondence**: the `t`-fold convolution power of the
single-riffle word law is the GSR(`2^t`) rank permutation law, for every deck
size `s` and every pass count `t`. -/
theorem powConv_singleRiffleLaw_eq_gsrPermutationLaw (hn : 0 < s) (t : Nat) :
    powConv (singleRiffleLaw s) t =
      PermutationLaw.gsrPermutationLaw s (2 ^ t) (by positivity) hn := by
  induction t with
  | zero =>
    show Dist.pointMass (Equiv.refl (Fin s)) =
      PermutationLaw.gsrPermutationLaw s 1 (by positivity) hn
    rw [← BinaryStableSort.gsrPermutationLaw_a1 s hn]
  | succ t ih =>
    rw [powConv_succ', ih, singleRiffleLaw_eq_gsrPermutationLaw s hn,
      gsr_conv s 2 (2 ^ t) _ _ hn]
    exact gsr_congr s (2 * 2 ^ t) (2 ^ (t + 1)) (by positivity) (by positivity) hn
      (by rw [pow_succ'])

/-! ### Exact-TV corollaries at arbitrary pass count -/

/-- Exact semantic TV of the `t`-pass riffle law against uniform: the Eulerian
descent sum at parameter `2^t`, polynomial in the input data. -/
theorem tv_powConv_singleRiffleLaw_uniform (hn : 0 < s) (t : Nat) :
    Dist.tv (powConv (singleRiffleLaw s) t) (GSR.uniformDist (Equiv.Perm (Fin s))) =
      (∑ j : Fin s, (semanticDescentCount s j.val : Rat) *
        |(s.factorial : Rat) * (Nat.choose (2 ^ t + s - 1 - j.val) s : Rat) - ((2 ^ t) ^ s : Rat)|) /
        (2 * (s.factorial : Rat) * ((2 ^ t) ^ s : Rat)) := by
  rw [powConv_singleRiffleLaw_eq_gsrPermutationLaw s hn t,
    tv_gsrPermutationLaw_uniform s (2 ^ t) (by positivity) hn]
  norm_cast

/-- The `t`-pass riffle TV equals the executable scalar bridge at `2^t`:
`Dist.tv = localTVNum s (2^t) / localTVDen s (2^t)`. -/
theorem tv_powConv_singleRiffleLaw_eq_localTV (hn : 0 < s) (t : Nat) :
    Dist.tv (powConv (singleRiffleLaw s) t) (GSR.uniformDist (Equiv.Perm (Fin s)))
      = (localTVNum s (2 ^ t) : Rat) / localTVDen s (2 ^ t) := by
  rw [tv_powConv_singleRiffleLaw_uniform s hn t,
    localTV_eq_tv_pullLaw s (2 ^ t) (by positivity) hn,
    tv_pullLaw_uniform s (2 ^ t) (by positivity) hn]
  norm_cast

/-- **Numeric pin at the production scale**: eleven riffles on the 4-card deck
have exact TV `2446677 / 2^32` against uniform — matching the kernel-checked
`dev4_law11 = 481036271616` deviation of `ExactPassTV` (`localTVNum 4 2048`),
now at the level of the convolution law itself. -/
theorem tv_powConv_singleRiffleLaw_four_eleven :
    Dist.tv (powConv (singleRiffleLaw 4) 11) (GSR.uniformDist (Equiv.Perm (Fin 4)))
      = 2446677 / 2 ^ 32 := by
  have h2048 : (2 : ℕ) ^ 11 = 2048 := by norm_num
  rw [tv_powConv_singleRiffleLaw_eq_localTV 4 (by norm_num) 11, h2048, localTVNum_4_2048]
  norm_num [localTVDen]

end Shufflemath.FiniteDeck