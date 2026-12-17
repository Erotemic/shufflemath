module

public import Mathlib.Tactic

public import Shufflemath.FiniteDeck.BinaryStableSort

public import Shufflemath.FiniteDeck.PositionAction

public import Shufflemath.FiniteDeck.MixingBound

public import Shufflemath.FiniteDeck.EulerianBridge

public import Shufflemath.GSR

public import Shufflemath.FiniteDeck.PositiveMinorization

/-!
# Uniform-component decomposition of the fair a-shuffle (§D2, Route 2)

The pair-coupling certificate of `docs/planning/proof-strategies/
2026-12-15-human-time-planner.md` §D2 needs a state-independent lower bound
on every row of the fair full-deck a-shuffle that is stronger than the
`1/a^N` atom bound of `PositiveMinorization`: the coupling's `q` constant is
built from the **uniform component** of the a-shuffle law,

`Q = alpha * H + (1 - alpha) * R,   alpha = (a)_N / a^N = N! * C(a, N) / a^N,`

where `H` is the uniform-law permutation action and `R` is the normalized
residual.  This module establishes exactly that decomposition for
`aShuffleKernel`:

* `pullLaw_atom_bound_choose` — the strengthened atom bound: every atom of
  the pullback stable-sort law is at least `C(a, n)/a^n` (the Eulerian
  multiplicity `C(a + n - 1 - descents, n)` is weakest at `n - 1` descents);
* `uniformComponentAlpha` — the coupling weight `alpha = N! * C(a, N)/a^N`,
  with `uniformComponentAlpha_eq_descFactorial` (`alpha = (a)_N/a^N`) and
  `uniformComponentAlpha_lt_one` for `2 <= N <= a`;
* `residualComponent_row_mass` — every row of `residualComponent` has
  constant mass `1/N!`;
* `uniformComponentAlpha_smul_residualComponent_row` —
  `alpha * mass(H x) sigma = C(a, N)/a^N`, the strengthened atom;
* `aShuffleKernel_atom_uniform` / `aShuffleKernel_ge_uniformComponent` —
  the row bound `mass(Q x) sigma >= C(a, N)/a^N`;
* `aShuffleResidualKernel` — the normalized residual `R = (Q - alpha*H)/
  (1 - alpha)` as an honest `Dist.ofFun` kernel, with
  `aShuffleUniform_decomposition` recovering `Q = alpha*H + (1-alpha)*R`;
* `aShuffleResidualBase` / `aShuffleResidualKernel_row_eq_map` — `R` is a
  translation of a single state-independent law: `R x` is `R(refl)` mapped by
  `p |-> p.trans x`;
* `aShuffleKernel_preserves_uniform`, `residualComponent_preserves_uniform`,
  `aShuffleResidualKernel_preserves_uniform` — the uniform law is stationary
  for all three kernels.

This is the first bounded step of the D2 coupling-certificate track: the
`q` expression of §D2 Route 2 multiplies exactly these per-block uniform
components.  No `sorry`, no new axioms.
-/

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

/-- **Strengthened pullback atom bound (§D2).**  Every atom of the pullback
binary-stable-sort law is at least `choose a n / a^n`: the Eulerian
multiplicity `choose (a + n - 1 - descents) n` is weakest at the maximum
descent count `n - 1`, where it equals `choose a n`.  (Compare
`pullLaw_atom_bound`, which keeps only `choose n n = 1` of this.) -/
theorem pullLaw_atom_bound_choose (n a : Nat) (ha : 0 < a) (hn : 0 < n)
    (p : Equiv.Perm (Fin n)) :
    (Nat.choose a n : Rat) / (a ^ n : Rat) ≤
      Dist.mass (BinaryStableSort.pullLaw n a ha hn) p := by
  rw [pullLaw_mass n a ha hn p]
  have hnum : Nat.choose a n ≤ Nat.choose (a + n - 1 - descentCount n p) n :=
    Nat.choose_le_choose n (by
      have hle' := descentCount_le n p
      omega)
  have hpos : (0 : Rat) < (a ^ n : Rat) := by positivity
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) (by positivity)

/-- **The coupling weight (§D2, Route 2).**  `alpha = N! * C(a, N) / a^N`,
the weight of the uniform component in the decomposition of the fair
a-shuffle law below. -/
def uniformComponentAlpha (n a : Nat) : Rat :=
  ((n.factorial * Nat.choose a n : Nat) : Rat) / (a ^ n : Rat)

theorem uniformComponentAlpha_eq_descFactorial (n a : Nat) :
    uniformComponentAlpha n a = (Nat.descFactorial a n : Rat) / (a ^ n : Rat) := by
  simp only [uniformComponentAlpha]
  rw [Nat.descFactorial_eq_factorial_mul_choose]

theorem descFactorial_lt_pow {a : Nat} (ha : 2 ≤ a) :
    ∀ N, 2 ≤ N → Nat.descFactorial a N < a ^ N := by
  have key : ∀ k : Nat, Nat.descFactorial a (k + 2) < a ^ (k + 2) := by
    intro k
    induction k with
    | zero =>
      have hb : Nat.descFactorial a 2 = (a - 1) * a := by
        rw [show (2 : Nat) = 1 + 1 from rfl, Nat.descFactorial_succ,
          Nat.descFactorial_one]
      rw [hb, show a ^ 2 = a * a from by ring]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by omega) (by omega)) (by omega)
    | succ k ih =>
      have hdecomp : Nat.descFactorial a (k + 3)
          = (a - (k + 2)) * Nat.descFactorial a (k + 2) := by
        have : k + 3 = (k + 2) + 1 := by omega
        rw [this, Nat.descFactorial_succ]
      rw [hdecomp]
      calc (a - (k + 2)) * Nat.descFactorial a (k + 2)
          ≤ a * Nat.descFactorial a (k + 2) :=
            Nat.mul_le_mul_right (Nat.descFactorial a (k + 2))
              (Nat.sub_le a (k + 2))
        _ < a * a ^ (k + 2) := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ = a ^ (k + 3) := (pow_succ' a (k + 2)).symm
  intro N hN
  have h := key (N - 2)
  rwa [show N - 2 + 2 = N from by omega] at h

/-- **`alpha < 1` for `2 <= N <= a`** — needed to normalize the residual
component.  (`N = 1` is the degenerate single-card case, where `alpha = 1`
and the residual vanishes.) -/
theorem uniformComponentAlpha_lt_one {N a : Nat} (hn2 : 2 ≤ N) (ha : N ≤ a) :
    uniformComponentAlpha N a < 1 := by
  have ha0 : 0 < a := by omega
  have hapos : (0 : Rat) < (a ^ N : Rat) := by positivity
  rw [uniformComponentAlpha, div_lt_one hapos]
  have h1 : N.factorial * Nat.choose a N = Nat.descFactorial a N :=
    (Nat.descFactorial_eq_factorial_mul_choose a N).symm
  rw [h1]
  exact_mod_cast descFactorial_lt_pow (a := a) (by omega) N hn2

/-- **Every residual row has constant mass `1/N!`.**  The residual component
is the uniform-law permutation action, and post-composition by `x` is a
bijection of decks. -/
theorem residualComponent_row_mass {N : Nat} (x σ : Deck N) :
    Dist.mass (residualComponent N x) σ = (Nat.factorial N : Rat)⁻¹ := by
  show Dist.mass ((GSR.uniformDist (Deck N)).map (fun p => Equiv.trans p x)) σ =
    (Nat.factorial N : Rat)⁻¹
  rw [mass_map_trans_single_gen]
  show Dist.mass (GSR.uniformDist (Deck N)) (σ.trans x.symm) =
    (Nat.factorial N : Rat)⁻¹
  rw [GSR.mass_uniformDist]
  have hcard : Fintype.card (Deck N) = Nat.factorial N := by
    show Fintype.card (Equiv.Perm (Fin N)) = Nat.factorial N
    simp [Fintype.card_perm]
  rw [hcard]

/-- **The uniform component carries the strengthened atom.**  `alpha * mass(H
x) sigma = C(a, N)/a^N`: the weight `alpha = N!/a^N * C(a,N)` times the
uniform mass `1/N!`. -/
theorem uniformComponentAlpha_smul_residualComponent_row {N a : Nat}
    (x σ : Deck N) :
    uniformComponentAlpha N a * Dist.mass (residualComponent N x) σ =
      (Nat.choose a N : Rat) / (a ^ N : Rat) := by
  have hfact : (0 : Rat) < (Nat.factorial N : Rat) := by
    exact_mod_cast Nat.factorial_pos N
  have h1 : uniformComponentAlpha N a * (Nat.factorial N : Rat)⁻¹ =
      (Nat.choose a N : Rat) / (a ^ N : Rat) := by
    rw [uniformComponentAlpha, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul]
    calc ((Nat.factorial N : Rat) * (Nat.choose a N : Rat)) * (a ^ N : Rat)⁻¹
          * (Nat.factorial N : Rat)⁻¹
        = ((Nat.factorial N : Rat) * (Nat.factorial N : Rat)⁻¹)
          * (Nat.choose a N : Rat) * (a ^ N : Rat)⁻¹ := by ring
      _ = 1 * (Nat.choose a N : Rat) * (a ^ N : Rat)⁻¹ := by
          rw [mul_inv_cancel₀ hfact.ne']
      _ = (Nat.choose a N : Rat) * (a ^ N : Rat)⁻¹ := by ring
      _ = (Nat.choose a N : Rat) / (a ^ N : Rat) := by rw [div_eq_mul_inv]
  rw [residualComponent_row_mass, h1]

/-- **The strengthened atom bound for the a-shuffle.**  Every row of
`aShuffleKernel` has mass at least `C(a, N)/a^N` everywhere — the §D2
uniform-component atom, one `choose`-monotonicity step beyond
`aShuffleKernel_atom`'s `1/a^N`. -/
theorem aShuffleKernel_atom_uniform {N a : Nat} {hn : 0 < N} {ha : N ≤ a}
    {x σ : Deck N} :
    (Nat.choose a N : Rat) / (a ^ N : Rat) ≤
      Dist.mass (aShuffleKernel N a hn ha x) σ := by
  have h0 : 0 < a := by omega
  show (Nat.choose a N : Rat) / (a ^ N : Rat) ≤
    Dist.mass ((BinaryStableSort.pullLaw N a h0 hn).map (fun p => Equiv.trans p x)) σ
  rw [mass_map_trans_single_gen]
  exact pullLaw_atom_bound_choose N a h0 hn (σ.trans x.symm)

/-- **Row minorization by the uniform component (§D2 core).**  Every row of
the fair a-shuffle dominates the uniform component's atom:
`mass(Q x) sigma >= alpha * mass(H x) sigma = C(a, N)/a^N`. -/
theorem aShuffleKernel_ge_uniformComponent {N a : Nat} {hn : 0 < N}
    {ha : N ≤ a} {x σ : Deck N} :
    uniformComponentAlpha N a * Dist.mass (residualComponent N x) σ ≤
      Dist.mass (aShuffleKernel N a hn ha x) σ := by
  rw [uniformComponentAlpha_smul_residualComponent_row]
  exact aShuffleKernel_atom_uniform

/-- **The a-shuffle row as pullback weights.**  `mass(Q x) sigma` equals the
pullback law's weight at `sigma.trans x.symm`. -/
theorem mass_aShuffleKernel_eq_pullLaw_weights {N a : Nat} {hn : 0 < N}
    {ha : N ≤ a} {x σ : Deck N} :
    Dist.mass (aShuffleKernel N a hn ha x) σ =
      (BinaryStableSort.pullLaw N a (by omega) hn).weights (σ.trans x.symm) := by
  have h0 : 0 < a := by omega
  show Dist.mass ((BinaryStableSort.pullLaw N a h0 hn).map (fun p => Equiv.trans p x)) σ =
    (BinaryStableSort.pullLaw N a h0 hn).weights (σ.trans x.symm)
  rw [mass_map_trans_single_gen]

/-- **The normalized residual kernel (§D2, Route 2).**  `R = (Q - alpha*H)/
(1 - alpha)`, an honest `Dist.ofFun` kernel: nonnegative by the row
minorization above, and summing to one because `Q` and `H` rows each sum to
one and `alpha < 1`. -/
noncomputable def aShuffleResidualKernel (N a : Nat) (hn2 : 2 ≤ N) (ha : N ≤ a) :
    FiniteKernel (Deck N) (Deck N) :=
  fun x => Dist.ofFun
    (fun σ => (Dist.mass (aShuffleKernel N a (by omega) ha x) σ
        - uniformComponentAlpha N a * Dist.mass (residualComponent N x) σ)
      / (1 - uniformComponentAlpha N a))
    (fun σ => div_nonneg
      (sub_nonneg.mpr (aShuffleKernel_ge_uniformComponent (hn := by omega) (ha := ha)))
      (sub_nonneg.mpr (le_of_lt (uniformComponentAlpha_lt_one hn2 ha))))
    (by
      have hne : (1 : Rat) - uniformComponentAlpha N a ≠ 0 :=
        sub_ne_zero.mpr (uniformComponentAlpha_lt_one hn2 ha).ne'
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Dist.sum_mass, Dist.sum_mass, mul_one]
      exact div_self hne)

/-- **The uniform-component decomposition (§D2, Route 2).**  Every row of the
fair a-shuffle splits as `Q = alpha*H + (1 - alpha)*R` with `alpha =
(a)_N/a^N` — the exact form the coupling's `q` constant multiplies. -/
theorem aShuffleUniform_decomposition {N a : Nat} (hn2 : 2 ≤ N) (ha : N ≤ a)
    (x σ : Deck N) :
    Dist.mass (aShuffleKernel N a (by omega) ha x) σ =
      uniformComponentAlpha N a * Dist.mass (residualComponent N x) σ
        + (1 - uniformComponentAlpha N a)
          * Dist.mass (aShuffleResidualKernel N a hn2 ha x) σ := by
  have hne : (1 : Rat) - uniformComponentAlpha N a ≠ 0 :=
    sub_ne_zero.mpr (uniformComponentAlpha_lt_one hn2 ha).ne'
  simp only [aShuffleResidualKernel, Dist.mass_ofFun]
  field_simp
  ring

/-- **The residual's state-independent base law.**  `R x` is the translation
`p |-> p.trans x` of this single law — the scaffold's "state-independent
residual permutation noise law". -/
noncomputable def aShuffleResidualBase (N a : Nat) (hn2 : 2 ≤ N) (ha : N ≤ a) :
    Dist (Deck N) := aShuffleResidualKernel N a hn2 ha (Equiv.refl (Fin N))

theorem aShuffleResidualBase_weights {N a : Nat} {hn2 : 2 ≤ N} {ha : N ≤ a}
    {τ : Deck N} :
    (aShuffleResidualBase N a hn2 ha).weights τ =
      ((BinaryStableSort.pullLaw N a (by omega) (by omega)).weights τ
        - uniformComponentAlpha N a * (Nat.factorial N : Rat)⁻¹)
      / (1 - uniformComponentAlpha N a) := by
  show Dist.mass (aShuffleResidualBase N a hn2 ha) τ = _
  simp only [aShuffleResidualBase, aShuffleResidualKernel, Dist.mass_ofFun]
  have hQr : Dist.mass
      (aShuffleKernel N a (by omega) ha (Equiv.refl (Fin N))) τ =
      (BinaryStableSort.pullLaw N a (by omega) (by omega)).weights τ := by
    have h0 : 0 < a := by omega
    show Dist.mass ((BinaryStableSort.pullLaw N a h0 (by omega)).map
        (fun p => Equiv.trans p (Equiv.refl (Fin N)))) τ =
      (BinaryStableSort.pullLaw N a h0 (by omega)).weights τ
    rw [mass_map_trans_single_gen]
    simp only [Equiv.refl_symm, Equiv.trans_refl]
  have hHr : Dist.mass (residualComponent N (Equiv.refl (Fin N))) τ =
      (Nat.factorial N : Rat)⁻¹ := residualComponent_row_mass _ _
  rw [hQr, hHr]

/-- **The residual rows are translations of the base law.**  `R x = R(refl)`
mapped by `p |-> p.trans x`: state-independence, the property the cross-block
coupling of §D2 uses to draw the same residual permutation on both decks. -/
theorem aShuffleResidualKernel_row_eq_map {N a : Nat} {hn2 : 2 ≤ N}
    {ha : N ≤ a} (x : Deck N) :
    aShuffleResidualKernel N a hn2 ha x =
      (aShuffleResidualBase N a hn2 ha).map (fun p => Equiv.trans p x) := by
  ext σ
  show Dist.mass (aShuffleResidualKernel N a hn2 ha x) σ =
    Dist.mass ((aShuffleResidualBase N a hn2 ha).map (fun p => Equiv.trans p x)) σ
  have hL : Dist.mass (aShuffleResidualKernel N a hn2 ha x) σ =
      (Dist.mass (aShuffleKernel N a (by omega) ha x) σ
        - uniformComponentAlpha N a * Dist.mass (residualComponent N x) σ)
      / (1 - uniformComponentAlpha N a) := by
    simp only [aShuffleResidualKernel, Dist.mass_ofFun]
  rw [hL, mass_aShuffleKernel_eq_pullLaw_weights, residualComponent_row_mass,
    mass_map_trans_single_gen, aShuffleResidualBase_weights]

/-- **Stationarity of the a-shuffle** (a direct corollary of
`stationary_permutationActionKernel`). -/
theorem aShuffleKernel_preserves_uniform {N a : Nat} {hn : 0 < N}
    {ha : N ≤ a} :
    FiniteKernel.apply (GSR.uniformDist (Deck N)) (aShuffleKernel N a hn ha) =
      GSR.uniformDist (Deck N) :=
  stationary_permutationActionKernel (BinaryStableSort.pullLaw N a (by omega) hn)

/-- **Stationarity of the residual component.** -/
theorem residualComponent_preserves_uniform {N : Nat} :
    FiniteKernel.apply (GSR.uniformDist (Deck N)) (residualComponent N) =
      GSR.uniformDist (Deck N) :=
  stationary_permutationActionKernel (GSR.uniformDist (Deck N))

/-- **Stationarity of the normalized residual kernel.**  The uniform law is
fixed by `R` as well: `Q` and `H` both fix it, and `R` is their affine
combination with `alpha < 1`. -/
theorem aShuffleResidualKernel_preserves_uniform {N a : Nat} {hn2 : 2 ≤ N}
    {ha : N ≤ a} :
    FiniteKernel.apply (GSR.uniformDist (Deck N)) (aShuffleResidualKernel N a hn2 ha) =
      GSR.uniformDist (Deck N) := by
  have hne : (1 : Rat) - uniformComponentAlpha N a ≠ 0 :=
    sub_ne_zero.mpr (uniformComponentAlpha_lt_one hn2 ha).ne'
  ext σ
  change Dist.mass (FiniteKernel.apply (GSR.uniformDist (Deck N))
      (aShuffleResidualKernel N a hn2 ha)) σ
    = Dist.mass (GSR.uniformDist (Deck N)) σ
  rw [FiniteKernel.apply_mass]
  have hxy : ∀ x : Deck N,
      Dist.mass (GSR.uniformDist (Deck N)) x
          * Dist.mass (aShuffleResidualKernel N a hn2 ha x) σ
      = (Dist.mass (GSR.uniformDist (Deck N)) x
            * Dist.mass (aShuffleKernel N a (by omega) ha x) σ
          - uniformComponentAlpha N a * (Dist.mass (GSR.uniformDist (Deck N)) x
            * Dist.mass (residualComponent N x) σ))
        * (1 - uniformComponentAlpha N a)⁻¹ := by
    intro x
    simp only [aShuffleResidualKernel, Dist.mass_ofFun, div_eq_mul_inv]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hxy x)]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← FiniteKernel.apply_mass, ← FiniteKernel.apply_mass]
  simp only [aShuffleKernel, residualComponent]
  rw [stationary_permutationActionKernel, stationary_permutationActionKernel]
  field_simp

end FiniteDeck
end Shufflemath