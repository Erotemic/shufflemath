module

public import Shufflemath.FiniteDeck.WordRiffleEuler
public import Shufflemath.FiniteDeck.ExactTV
public import Shufflemath.Gate6Crux
public import Shufflemath.GSR
public import Shufflemath.TotalVariation

@[expose] public section

/-!
# Kernel-verified pass-count optimality for the single-pile riffle

`WordRiffleEuler` identifies the `t`-pass riffle law with the GSR(`2^t`) rank
permutation law and pins its exact TV as the executable scalar
`localTVNum s (2^t) / localTVDen s (2^t)`.  This module turns that scalar into
**minimality statements about pass counts**, with two structural ingredients and
three headline instances.

The structural ingredients are deck-size-free and noise-law-free:

1. **Haar stationarity** (`conv_uniformDist_right`): the uniform law is a fixed
   point of right convolution, `conv U W = U`, for *any* law `W`.  (Left
   translation by a fixed permutation moves the uniform fiber onto itself, so
   the convolution mass redistributes to uniform again.)
2. **Contraction at the uniform target** (`tv_conv_right_uniform_le`): one more
   riffle cannot increase the TV distance to uniform, `tv (conv P W) U ≤ tv P U`,
   for any preceding law `P` and any noise `W`.  Proof: rewrite the target as
   `conv U W` (stationarity), express both sides as `FiniteKernel.apply` of the
   permutation-action kernel (`convAsApply`), and apply the unconditional
   kernel contraction `Dist.kernel_contraction`.

Inducting on the pass count gives **antitonicity**
(`tv_powConv_singleRiffleLaw_antitone_of_le`): more riffles never hurt.  Then
the minimality predicate `riffleMinPasses s t eps` ("`t` passes achieve TV
`≤ eps` and no smaller count does") needs only the two boundary scalars:
`riffleMinPasses_of_boundary` propagates the failure at `t - 1` to every
smaller pass count by antitonicity.

The three instances are fully kernel-verified — the reach side uses the pins of
`ExactTV` (`localTVNum_6_256`, `localTVNum_6_2048`, `localTVNum_4_2048`) and
the boundary side the new `a = 128` / `a = 1024` pins:

- 6 cards, `eps = 1/100`: **8 passes minimal** (TV(8) = 0.00778, TV(7) = 0.01556);
- 6 cards, `eps = 1/1000`: **11 passes minimal** (TV(11) = 0.000972, TV(10) = 0.001945);
- 4 cards, `eps = 1/1000`: **11 passes minimal** (TV(11) = 0.00057, TV(10) = 0.00114).

These match the oracle-verified pass counts of the planner ledger, now as
Lean theorems about the convolution law rather than Python computations.
-/

namespace Shufflemath.FiniteDeck

variable (s : Nat)

/-! ### Stationarity: the uniform law is a right-convolution fixed point -/

/-- Left-multiplication fiber: the mass of `σ.map (x * ·)` at `z` is the mass of
`σ` at `x⁻¹ * z` (the fiber `{p : x * p = z}` is the singleton `{x⁻¹ * z}`). -/
lemma mass_map_mulLeft (σ : Dist (Equiv.Perm (Fin s))) (x z : Equiv.Perm (Fin s)) :
    Dist.mass (σ.map (fun p => x * p)) z = Dist.mass σ (x⁻¹ * z) := by
  classical
  rw [Dist.map_mass_eq_univ_fiber]
  show (∑ p : Equiv.Perm (Fin s), if x * p = z then σ.mass p else 0) = σ.mass (x⁻¹ * z)
  have key : ∀ p : Equiv.Perm (Fin s),
      (if x * p = z then σ.mass p else 0) = (if p = x⁻¹ * z then σ.mass (x⁻¹ * z) else 0) := by
    intro p
    by_cases h : x * p = z
    · have hp : p = x⁻¹ * z := by
        calc p = 1 * p := (one_mul p).symm
          _ = (x⁻¹ * x) * p := by rw [inv_mul_cancel]
          _ = x⁻¹ * (x * p) := mul_assoc _ _ _
          _ = x⁻¹ * z := by rw [h]
      rw [hp]
      simp
    · have hneg : ¬(p = x⁻¹ * z) := by
        intro h'
        exact h (by rw [h']; exact mul_inv_cancel_left x z)
      simp [h, hneg]
  rw [Finset.sum_congr rfl (fun p _ => key p), Finset.sum_ite_eq']
  simp

/-- Row mass of the permutation-action kernel at `z`: `mass (K W j) z = mass W (j⁻¹ * z)`. -/
lemma mass_permutationActionKernel (W : Dist (Equiv.Perm (Fin s)))
    (j z : Equiv.Perm (Fin s)) :
    Dist.mass (permutationActionKernel W j) z = Dist.mass W (j⁻¹ * z) := by
  have hf : (fun p : Equiv.Perm (Fin s) => p.trans j) = (fun p => j * p) := by
    funext p
    exact (perm_mul_eq_trans_flip j p).symm
  show Dist.mass (W.map (fun p => p.trans j)) z = Dist.mass W (j⁻¹ * z)
  rw [hf]
  exact mass_map_mulLeft s W j z

/-- **Haar stationarity for right convolution**: convolving the uniform law with
any law on the right gives back the uniform law. -/
theorem conv_uniformDist_right (W : Dist (Equiv.Perm (Fin s))) :
    conv (GSR.uniformDist (Equiv.Perm (Fin s))) W = GSR.uniformDist (Equiv.Perm (Fin s)) := by
  rw [Gate6Crux.convAsApply]
  ext z
  show Dist.mass (FiniteKernel.apply (GSR.uniformDist (Equiv.Perm (Fin s)))
      (permutationActionKernel W)) z
      = Dist.mass (GSR.uniformDist (Equiv.Perm (Fin s))) z
  rw [FiniteKernel.apply_mass_dom]
  have h1 : (∑ j : Equiv.Perm (Fin s),
      Dist.mass (GSR.uniformDist (Equiv.Perm (Fin s))) j
        * Dist.mass (permutationActionKernel W j) z)
      = ∑ j : Equiv.Perm (Fin s),
        (Fintype.card (Equiv.Perm (Fin s)) : Rat)⁻¹ * Dist.mass W (j⁻¹ * z) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [GSR.mass_uniformDist, mass_permutationActionKernel s W j z]
  rw [h1, ← Finset.mul_sum]
  have hbij : (∑ j : Equiv.Perm (Fin s), Dist.mass W (j⁻¹ * z))
      = ∑ y : Equiv.Perm (Fin s), Dist.mass W y := by
    apply Finset.sum_bij (i := fun (j : Equiv.Perm (Fin s)) _ => j⁻¹ * z)
    · intro j _
      exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h
      exact inv_inj.mp (mul_right_cancel h)
    · intro b _
      refine ⟨z * b⁻¹, Finset.mem_univ _, ?_⟩
      show (z * b⁻¹)⁻¹ * z = b
      calc (z * b⁻¹)⁻¹ * z = (b * z⁻¹) * z := by rw [mul_inv_rev, inv_inv]
        _ = b * (z⁻¹ * z) := by rw [mul_assoc]
        _ = b * 1 := by rw [inv_mul_cancel]
        _ = b := mul_one b
    · intro j _
      rfl
  rw [hbij, Dist.sum_mass W, GSR.mass_uniformDist, mul_one]

/-! ### Contraction and antitonicity in the pass count -/

/-- **Right-convolution contraction at the uniform target**: one more riffle
cannot increase the TV distance to uniform, for any preceding law. -/
theorem tv_conv_right_uniform_le (W P : Dist (Equiv.Perm (Fin s))) :
    Dist.tv (conv P W) (GSR.uniformDist (Equiv.Perm (Fin s)))
      ≤ Dist.tv P (GSR.uniformDist (Equiv.Perm (Fin s))) := by
  calc Dist.tv (conv P W) (GSR.uniformDist (Equiv.Perm (Fin s)))
      = Dist.tv (conv P W) (conv (GSR.uniformDist (Equiv.Perm (Fin s))) W) := by
        rw [conv_uniformDist_right s W]
    _ ≤ Dist.tv P (GSR.uniformDist (Equiv.Perm (Fin s))) := by
        have e1 : conv P W
            = FiniteKernel.apply P (permutationActionKernel W) :=
          Gate6Crux.convAsApply P W
        have e2 : conv (GSR.uniformDist (Equiv.Perm (Fin s))) W
            = FiniteKernel.apply (GSR.uniformDist (Equiv.Perm (Fin s)))
              (permutationActionKernel W) :=
          Gate6Crux.convAsApply (GSR.uniformDist (Equiv.Perm (Fin s))) W
        rw [e1, e2]
        exact Dist.kernel_contraction (permutationActionKernel W) P
          (GSR.uniformDist (Equiv.Perm (Fin s)))

/-- **Antitonicity in the pass count**: adding `k` more riffles never increases
the TV distance to uniform. -/
theorem tv_powConv_singleRiffleLaw_antitone_add (t k : Nat) :
    Dist.tv (powConv (singleRiffleLaw s) (t + k)) (GSR.uniformDist (Equiv.Perm (Fin s)))
      ≤ Dist.tv (powConv (singleRiffleLaw s) t) (GSR.uniformDist (Equiv.Perm (Fin s))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show t + (k + 1) = (t + k) + 1 from by omega, powConv_succ']
    exact le_trans
      (tv_conv_right_uniform_le s (singleRiffleLaw s) (powConv (singleRiffleLaw s) (t + k))) ih

/-- **Antitonicity in the pass count**: more riffles never increase the TV
distance to uniform. -/
theorem tv_powConv_singleRiffleLaw_antitone_of_le {u t : Nat} (h : u ≤ t) :
    Dist.tv (powConv (singleRiffleLaw s) t) (GSR.uniformDist (Equiv.Perm (Fin s)))
      ≤ Dist.tv (powConv (singleRiffleLaw s) u) (GSR.uniformDist (Equiv.Perm (Fin s))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact tv_powConv_singleRiffleLaw_antitone_add s u k

/-! ### The executable pass-count TV and minimality -/

/-- The exact TV of the `t`-pass riffle law as an executable rational scalar:
`localTVNum s (2^t) / localTVDen s (2^t)`. -/
def rifflePassTV (s t : Nat) : Rat := (localTVNum s (2 ^ t) : Rat) / localTVDen s (2 ^ t)

theorem rifflePassTV_eq_tv (hn : 0 < s) (t : Nat) :
    rifflePassTV s t =
      Dist.tv (powConv (singleRiffleLaw s) t) (GSR.uniformDist (Equiv.Perm (Fin s))) :=
  (tv_powConv_singleRiffleLaw_eq_localTV s hn t).symm

/-- **Minimality predicate**: `t` passes achieve TV `≤ eps`, and no smaller
pass count does. -/
def riffleMinPasses (s t : Nat) (eps : Rat) : Prop :=
  rifflePassTV s t ≤ eps ∧ ∀ u < t, rifflePassTV s u > eps

/-- The scalar TV is antitone in the pass count. -/
theorem rifflePassTV_antitone (hn : 0 < s) {u t : Nat} (h : u ≤ t) :
    rifflePassTV s t ≤ rifflePassTV s u := by
  rw [rifflePassTV_eq_tv s hn t, rifflePassTV_eq_tv s hn u]
  exact tv_powConv_singleRiffleLaw_antitone_of_le s h

/-- **Boundary minimality**: if `t` passes achieve `eps` and `t - 1` passes do
not, then `t` is minimal — antitonicity propagates the boundary failure to
every smaller pass count. -/
theorem riffleMinPasses_of_boundary (hn : 0 < s) (t : Nat) (ht : 1 ≤ t) (eps : Rat)
    (hreach : rifflePassTV s t ≤ eps) (hfail : rifflePassTV s (t - 1) > eps) :
    riffleMinPasses s t eps := by
  refine ⟨hreach, fun u hu => ?_⟩
  have h2 : u ≤ t - 1 := by omega
  have hanti : Dist.tv (powConv (singleRiffleLaw s) (t - 1))
        (GSR.uniformDist (Equiv.Perm (Fin s)))
      ≤ Dist.tv (powConv (singleRiffleLaw s) u) (GSR.uniformDist (Equiv.Perm (Fin s))) :=
    tv_powConv_singleRiffleLaw_antitone_of_le s h2
  have hlt : eps < Dist.tv (powConv (singleRiffleLaw s) (t - 1))
        (GSR.uniformDist (Equiv.Perm (Fin s))) := by
    rw [← rifflePassTV_eq_tv s hn (t - 1)]
    exact hfail
  have hgoal : eps < Dist.tv (powConv (singleRiffleLaw s) u)
        (GSR.uniformDist (Equiv.Perm (Fin s))) :=
    lt_of_lt_of_le hlt hanti
  rw [rifflePassTV_eq_tv s hn u]
  exact hgoal

/-! ### The three headline instances -/

/-- **6 cards, eps = 1/100: eight passes are minimal.**  TV(8) ≤ 1/100 via the
`localTVNum 6 256` pin; TV(7) > 1/100 via the `localTVNum 6 128` pin. -/
theorem riffleMinPasses_six_eps100 : riffleMinPasses 6 8 (1 / 100) := by
  refine riffleMinPasses_of_boundary 6 (by norm_num) 8 (by norm_num) (1 / 100) ?_ ?_
  · show (localTVNum 6 (2 ^ 8) : Rat) / localTVDen 6 (2 ^ 8) ≤ 1 / 100
    have h256 : (2 : ℕ) ^ 8 = 256 := by norm_num
    rw [h256, localTVNum_6_256]
    norm_num [localTVDen]
  · show (localTVNum 6 (2 ^ 7) : Rat) / localTVDen 6 (2 ^ 7) > 1 / 100
    have h128 : (2 : ℕ) ^ 7 = 128 := by norm_num
    rw [h128, localTVNum_6_128]
    norm_num [localTVDen]

/-- **6 cards, eps = 1/1000: eleven passes are minimal.**  TV(11) ≤ 1/1000 via
the `localTVNum 6 2048` pin; TV(10) > 1/1000 via the `localTVNum 6 1024` pin. -/
theorem riffleMinPasses_six_eps1000 : riffleMinPasses 6 11 (1 / 1000) := by
  refine riffleMinPasses_of_boundary 6 (by norm_num) 11 (by norm_num) (1 / 1000) ?_ ?_
  · show (localTVNum 6 (2 ^ 11) : Rat) / localTVDen 6 (2 ^ 11) ≤ 1 / 1000
    have h2048 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    rw [h2048, localTVNum_6_2048]
    norm_num [localTVDen]
  · show (localTVNum 6 (2 ^ 10) : Rat) / localTVDen 6 (2 ^ 10) > 1 / 1000
    have h1024 : (2 : ℕ) ^ 10 = 1024 := by norm_num
    rw [h1024, localTVNum_6_1024]
    norm_num [localTVDen]

/-- **4 cards, eps = 1/1000: eleven passes are minimal.**  TV(11) ≤ 1/1000 via
the `localTVNum 4 2048` pin; TV(10) > 1/1000 via the `localTVNum 4 1024` pin. -/
theorem riffleMinPasses_four_eps1000 : riffleMinPasses 4 11 (1 / 1000) := by
  refine riffleMinPasses_of_boundary 4 (by norm_num) 11 (by norm_num) (1 / 1000) ?_ ?_
  · show (localTVNum 4 (2 ^ 11) : Rat) / localTVDen 4 (2 ^ 11) ≤ 1 / 1000
    have h2048 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    rw [h2048, localTVNum_4_2048]
    norm_num [localTVDen]
  · show (localTVNum 4 (2 ^ 10) : Rat) / localTVDen 4 (2 ^ 10) > 1 / 1000
    have h1024 : (2 : ℕ) ^ 10 = 1024 := by norm_num
    rw [h1024, localTVNum_4_1024]
    norm_num [localTVDen]

end Shufflemath.FiniteDeck