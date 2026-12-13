module

public import Mathlib.Tactic

public import Shufflemath.FiniteDeck.BinaryStableSort

public import Shufflemath.FiniteDeck.PositionAction

public import Shufflemath.FiniteDeck.MixingBound

public import Shufflemath.FiniteDeck.EulerianBridge

public import Shufflemath.GSR

public import Shufflemath.TotalVariation

/-!
# State-independent positive minorization (obligation O3)

Operator review 2026-12-11 §3 (`docs/planning/reviews/2026-12-11-operator-frame-review-b0f1807.md`):
the repaired feasibility predicate must carry a genuine minorization — the
mixture kernel contains a fair full-deck a-shuffle with weight `eta`, every
row of that shuffle has an atom of mass at least `1/a^N` (the pullback of the
all-distinct label word through the binary stable sort), and the residual is
the uniform permutation action, which is stationary.

Contents:

* `aShuffleKernel` — the fair full-deck a-shuffle (`a >= N`) as a
  permutation-action kernel; `aShuffleKernel_atom` — every row has mass at
  least `1/a^N` everywhere (via `pullLaw_atom_bound` and
  `mass_map_trans_single_gen`);
* `residualComponent` — the uniform-law permutation action (stationary by
  `MixingBound.stationary_permutationActionKernel`);
* `minorizationMixture` — the `eta`-weighted mixture, an honest `Dist.ofFun`
  kernel (row masses nonnegative and summing to one by construction);
* `minorizationAlpha` — the minorization constant `eta * N! / a^N`;
  `minorizationAlpha_le_one` — `alpha <= 1` automatically, since
  `N! <= N^N <= a^N`;
* `mixture_stationary` — the uniform law is stationary for the mixture;
* `minorization_kernel_ge` — every one-step row dominates `alpha * U`;
* `tv_run_le_of_row_minorization` — the general TV contraction: row
  minorization + stationarity + `alpha <= 1` give
  `tv(run K t mu, U) <= (1 - alpha)^t * tv(mu, U)` (one-step factor
  `(1 - alpha)` from the difference identity, then induction);
* `minorization_contraction` — the contraction for the mixture;
* `minorization_instance_alpha` / `minorization_instance_one_step` — the
  concrete finite model `N = 3, a = 3, eta = 1/2`: `alpha = 1/9` and the
  one-step bound `(8/9) * (5/6) = 20/27`.

This is a state-independent permutation-action mixture; it is NOT a claim
that every correlated physical model minorizes.
-/

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

/-- **O3 — the fair full-deck a-shuffle as a permutation-action kernel.**
The a-shuffle draws a uniform `a`-multiset label word, sorts it by binary
stable sort, and pulls the resulting rank permutation back; acting on decks
by post-composition.  Every row has an atom of mass at least `1/a^N`
(`aShuffleKernel_atom`), the minorization engine. -/
noncomputable def aShuffleKernel (N a : Nat) (hn : 0 < N) (ha : N ≤ a) :
    FiniteKernel (Deck N) (Deck N) :=
  permutationActionKernel (BinaryStableSort.pullLaw N a (by omega) hn)

/-- **O3 — the residual component.**  The uniform-law permutation action:
stationary (`MixingBound.stationary_permutationActionKernel`) and full
support, so the mixture is stationary and the residual never vanishes. -/
noncomputable def residualComponent (N : Nat) : FiniteKernel (Deck N) (Deck N) :=
  permutationActionKernel (GSR.uniformDist (Deck N))

/-- **O3 — the minorization mixture.**  With weight `eta` the fair a-shuffle,
with weight `1 - eta` the uniform residual action.  An honest `Dist.ofFun`
kernel: row masses are nonnegative and sum to one by construction. -/
noncomputable def minorizationMixture (N a : Nat) (eta : Rat) (hn : 0 < N) (ha : N ≤ a)
    (heta : 0 < eta ∧ eta ≤ 1) : FiniteKernel (Deck N) (Deck N) :=
  fun x => Dist.ofFun
    (fun σ => eta * Dist.mass (aShuffleKernel N a hn ha x) σ
      + (1 - eta) * Dist.mass (residualComponent N x) σ)
    (fun σ => add_nonneg (mul_nonneg heta.1.le (Dist.mass_nonneg _ _))
      (mul_nonneg (sub_nonneg.mpr heta.2) (Dist.mass_nonneg _ _)))
    (by
      have hA : ∑ σ : Deck N, Dist.mass (aShuffleKernel N a hn ha x) σ = 1 :=
        Dist.sum_mass _
      have hB : ∑ σ : Deck N, Dist.mass (residualComponent N x) σ = 1 :=
        Dist.sum_mass _
      calc ∑ σ : Deck N, (eta * Dist.mass (aShuffleKernel N a hn ha x) σ
            + (1 - eta) * Dist.mass (residualComponent N x) σ)
          = eta * ∑ σ : Deck N, Dist.mass (aShuffleKernel N a hn ha x) σ
            + (1 - eta) * ∑ σ : Deck N, Dist.mass (residualComponent N x) σ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = eta * 1 + (1 - eta) * 1 := by rw [hA, hB]
        _ = 1 := by ring)

/-- **O3 — the minorization constant.**  The mixture contains the fair
a-shuffle with weight `eta`; that shuffle's rows have atoms `>= 1/a^N`, and
the uniform law has mass `1/N!`, so every row of the mixture dominates
`alpha * U` with `alpha = eta * N! / a^N`. -/
def minorizationAlpha (N a : Nat) (eta : Rat) : Rat :=
  eta * (N.factorial : Rat) / (a ^ N : Rat)

theorem minorizationAlpha_def {N a : Nat} {eta : Rat} :
    minorizationAlpha N a eta = eta * (N.factorial : Rat) / (a ^ N : Rat) := rfl

/-- `alpha <= 1` automatically: `eta <= 1` and `N! <= N^N <= a^N`.  (When
`alpha = eta` the residual carries no minorization burden; when
`alpha < 1` the residual is normalized — both regimes are covered by this
single bound.) -/
theorem minorizationAlpha_le_one {N a : Nat} (hn : 0 < N) (ha : N ≤ a) {eta : Rat}
    (heta : 0 < eta ∧ eta ≤ 1) : minorizationAlpha N a eta ≤ 1 := by
  have hapos : 0 < a := by omega
  have h1 : (N.factorial : Rat) ≤ (a ^ N : Rat) := by
    have h2 : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
    have h3 : N ^ N ≤ a ^ N := Nat.pow_le_pow_left ha N
    exact_mod_cast Nat.le_trans h2 h3
  have h4 : (0 : Rat) < (a ^ N : Rat) := by positivity
  rw [minorizationAlpha_def, div_le_one h4]
  calc eta * (N.factorial : Rat)
      ≤ eta * (a ^ N : Rat) := mul_le_mul_of_nonneg_left h1 heta.1.le
    _ ≤ 1 * (a ^ N : Rat) := mul_le_mul_of_nonneg_right heta.2 h4.le
    _ = (a ^ N : Rat) := one_mul _

/-- Every row of the pullback stable-sort law has an atom of mass at least
`1/a^n` when `n <= a`: the all-distinct label multiset has `n!` label words,
each of probability `1/a^n`, and at least one of them sorts to `p` (the
binomial `choose (a+n-1-descentCount) n >= choose n n = 1`). -/
theorem pullLaw_atom_bound (n a : Nat) (ha : 0 < a) (hn : 0 < n) (hle : n ≤ a)
    (p : Equiv.Perm (Fin n)) :
    (1 : Rat) / (a ^ n : Rat) ≤
      Dist.mass (BinaryStableSort.pullLaw n a ha hn) p := by
  rw [pullLaw_mass n a ha hn p]
  have hnum : (1 : Nat) ≤ Nat.choose (a + n - 1 - descentCount n p) n := by
    have h2 : n ≤ a + n - 1 - descentCount n p := by
      have hle' := descentCount_le n p
      omega
    have h3 : Nat.choose n n ≤ Nat.choose (a + n - 1 - descentCount n p) n :=
      Nat.choose_le_choose n h2
    rwa [Nat.choose_self n] at h3
  have hpos : (0 : Rat) < (a ^ n : Rat) := by positivity
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) (by positivity)

/-- **O3 — the atom bound for the a-shuffle.**  Every row of
`aShuffleKernel` has mass at least `1/a^N` everywhere: the pullback law's
atom survives the deck action, because post-composition is a bijection of
decks (the fiber of `p ↦ p.trans x` through `y` is the singleton
`{y.trans x⁻¹}`). -/
theorem aShuffleKernel_atom {N a : Nat} {hn : 0 < N} {ha : N ≤ a} {x σ : Deck N} :
    (1 : Rat) / (a ^ N : Rat) ≤
      Dist.mass (FiniteKernel.apply (Dist.pointMass x) (aShuffleKernel N a hn ha)) σ := by
  have h0 : 0 < a := by omega
  rw [FiniteKernel.apply_pointMass]
  show (1 : Rat) / (a ^ N : Rat) ≤
    Dist.mass ((BinaryStableSort.pullLaw N a h0 hn).map (fun p => Equiv.trans p x)) σ
  rw [mass_map_trans_single_gen]
  show (1 : Rat) / (a ^ N : Rat) ≤
    Dist.mass (BinaryStableSort.pullLaw N a h0 hn) (σ.trans x.symm)
  exact pullLaw_atom_bound N a h0 hn ha (σ.trans x.symm)

/-- **O3 — the mixture is stationary.**  Both components are permutation
actions of stationary laws, and the uniform law is fixed by every
permutation-action kernel. -/
theorem mixture_stationary {N a : Nat} {hn : 0 < N} {ha : N ≤ a} {eta : Rat}
    {heta : 0 < eta ∧ eta ≤ 1} :
    FiniteKernel.apply (GSR.uniformDist (Deck N))
        (minorizationMixture N a eta hn ha heta) = GSR.uniformDist (Deck N) := by
  have hrow : ∀ x σ : Deck N,
      Dist.mass (minorizationMixture N a eta hn ha heta x) σ =
        eta * Dist.mass (aShuffleKernel N a hn ha x) σ
          + (1 - eta) * Dist.mass (residualComponent N x) σ := by
    intro x σ
    simp only [minorizationMixture, Dist.mass_ofFun]
  ext σ
  change Dist.mass (FiniteKernel.apply (GSR.uniformDist (Deck N))
      (minorizationMixture N a eta hn ha heta)) σ
      = Dist.mass (GSR.uniformDist (Deck N)) σ
  rw [FiniteKernel.apply_mass]
  have hxy : ∀ x : Deck N,
      Dist.mass (GSR.uniformDist (Deck N)) x
          * Dist.mass (minorizationMixture N a eta hn ha heta x) σ
      = eta * (Dist.mass (GSR.uniformDist (Deck N)) x
          * Dist.mass (aShuffleKernel N a hn ha x) σ)
        + (1 - eta) * (Dist.mass (GSR.uniformDist (Deck N)) x
          * Dist.mass (residualComponent N x) σ) := by
    intro x
    rw [hrow x σ]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hxy x)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [← FiniteKernel.apply_mass, ← FiniteKernel.apply_mass]
  simp only [aShuffleKernel, residualComponent]
  rw [stationary_permutationActionKernel, stationary_permutationActionKernel]
  ring

/-- **O3 — one-step row minorization.**  Every row of the mixture dominates
`alpha * U`: the a-shuffle row contributes at least `eta/a^N` (its atom
bound), the residual row contributes a nonnegative mass, and
`alpha * U(σ) = eta * N!/a^N * 1/N! = eta/a^N`. -/
theorem minorization_kernel_ge {N a : Nat} {hn : 0 < N} {ha : N ≤ a} {eta : Rat}
    {heta : 0 < eta ∧ eta ≤ 1} {x σ : Deck N} :
    minorizationAlpha N a eta * Dist.mass (GSR.uniformDist (Deck N)) σ ≤
      Dist.mass (FiniteKernel.apply (Dist.pointMass x)
        (minorizationMixture N a eta hn ha heta)) σ := by
  have hatom : (1 : Rat) / (a ^ N : Rat) ≤
      Dist.mass (FiniteKernel.apply (Dist.pointMass x) (aShuffleKernel N a hn ha)) σ :=
    aShuffleKernel_atom
  rw [FiniteKernel.apply_pointMass] at hatom
  have hrow : Dist.mass (FiniteKernel.apply (Dist.pointMass x)
        (minorizationMixture N a eta hn ha heta)) σ
      = eta * Dist.mass (aShuffleKernel N a hn ha x) σ
        + (1 - eta) * Dist.mass (residualComponent N x) σ := by
    rw [FiniteKernel.apply_pointMass]
    simp only [minorizationMixture, Dist.mass_ofFun]
  rw [hrow]
  have hU : Dist.mass (GSR.uniformDist (Deck N)) σ = (Nat.factorial N : Rat)⁻¹ := by
    rw [GSR.mass_uniformDist]
    have hcard : Fintype.card (Deck N) = Nat.factorial N := by
      show Fintype.card (Equiv.Perm (Fin N)) = Nat.factorial N
      simp [Fintype.card_perm]
    rw [hcard]
  rw [hU, minorizationAlpha_def]
  have hBnn : 0 ≤ Dist.mass (residualComponent N x) σ := Dist.mass_nonneg _ _
  have hfact : (0 : Rat) < (Nat.factorial N : Rat) := by
    exact_mod_cast Nat.factorial_pos N
  have h1 : eta * (Nat.factorial N : Rat) / (a ^ N : Rat) * (Nat.factorial N : Rat)⁻¹
      = eta * ((1 : Rat) / (a ^ N : Rat)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
    calc eta * (Nat.factorial N : Rat) * (a ^ N : Rat)⁻¹ * (Nat.factorial N : Rat)⁻¹
        = eta * ((Nat.factorial N : Rat) * (Nat.factorial N : Rat)⁻¹)
          * (a ^ N : Rat)⁻¹ := by ring
      _ = eta * 1 * (a ^ N : Rat)⁻¹ := by
          rw [mul_inv_cancel₀ hfact.ne']
      _ = eta * (a ^ N : Rat)⁻¹ := by ring
  rw [h1]
  have hY : 0 ≤ (1 - eta) * Dist.mass (residualComponent N x) σ :=
    mul_nonneg (sub_nonneg.mpr heta.2) hBnn
  calc eta * ((1 : Rat) / (a ^ N : Rat))
      ≤ eta * Dist.mass (aShuffleKernel N a hn ha x) σ :=
        mul_le_mul_of_nonneg_left hatom heta.1.le
    _ ≤ eta * Dist.mass (aShuffleKernel N a hn ha x) σ
        + (1 - eta) * Dist.mass (residualComponent N x) σ := by linarith

variable {N : Nat}

/-- **One-step contraction under row minorization.**  If every row of `K`
dominates `alpha * U` pointwise and `U` is stationary for `K`, then one step
contracts the TV distance to `U` by the factor `(1 - alpha)`: the mass
difference factors through the residual `mass ν - mass U`, the `alpha`-term
cancels against total mass, and each residual direction `D(x,σ) =
mass (K x) σ - alpha * mass U σ` sums to `1 - alpha` over `σ`. -/
theorem one_step_contraction (K : FiniteKernel (Deck N) (Deck N)) (alpha : Rat)
    (hmin : ∀ x σ : Deck N,
      alpha * Dist.mass (GSR.uniformDist (Deck N)) σ ≤ Dist.mass (K x) σ)
    (hstat : FiniteKernel.apply (GSR.uniformDist (Deck N)) K = GSR.uniformDist (Deck N))
    (ν : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply ν K) (GSR.uniformDist (Deck N)) ≤
      (1 - alpha) * Dist.tv ν (GSR.uniformDist (Deck N)) := by
  -- the mass difference factors through the residual `mass ν - mass U`
  have h3 : ∀ σ : Deck N,
      Dist.mass (FiniteKernel.apply ν K) σ - Dist.mass (GSR.uniformDist (Deck N)) σ =
        ∑ x : Deck N, (Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x)
          * (Dist.mass (K x) σ - alpha * Dist.mass (GSR.uniformDist (Deck N)) σ) := by
    intro σ
    have hK : Dist.mass (FiniteKernel.apply ν K) σ
        = ∑ x : Deck N, Dist.mass ν x * Dist.mass (K x) σ :=
      FiniteKernel.apply_mass ν K σ
    have hU : Dist.mass (GSR.uniformDist (Deck N)) σ
        = ∑ x : Deck N, Dist.mass (GSR.uniformDist (Deck N)) x * Dist.mass (K x) σ := by
      have hU' : Dist.mass (GSR.uniformDist (Deck N)) σ
          = Dist.mass (FiniteKernel.apply (GSR.uniformDist (Deck N)) K) σ := by
        rw [hstat]
      rw [hU', FiniteKernel.apply_mass]
    have e1 : Dist.mass (FiniteKernel.apply ν K) σ - Dist.mass (GSR.uniformDist (Deck N)) σ
        = ∑ x : Deck N, (Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x)
            * Dist.mass (K x) σ := by
      rw [hK, hU, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    have h0 : ∑ x : Deck N,
        (Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x)
          * (alpha * Dist.mass (GSR.uniformDist (Deck N)) σ) = 0 := by
      have hsum0 : ∑ x : Deck N,
          (Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x) = 0 := by
        rw [Finset.sum_sub_distrib, Dist.sum_mass, Dist.sum_mass]
        simp
      rw [← Finset.sum_mul, hsum0]
      simp
    have key : ∑ x : Deck N, (Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x)
          * (Dist.mass (K x) σ - alpha * Dist.mass (GSR.uniformDist (Deck N)) σ)
        = ∑ x : Deck N, (Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x)
            * Dist.mass (K x) σ := by
      calc ∑ x : Deck N, (Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x)
            * (Dist.mass (K x) σ - alpha * Dist.mass (GSR.uniformDist (Deck N)) σ)
          = ∑ x : Deck N, (Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x)
              * Dist.mass (K x) σ
            - ∑ x : Deck N, (Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x)
              * (alpha * Dist.mass (GSR.uniformDist (Deck N)) σ) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
        _ = ∑ x : Deck N, (Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x)
            * Dist.mass (K x) σ := by rw [h0, sub_zero]
    rw [e1]
    exact key.symm
  calc Dist.tv (FiniteKernel.apply ν K) (GSR.uniformDist (Deck N))
      = (1 / 2 : Rat) * ∑ σ : Deck N,
          |Dist.mass (FiniteKernel.apply ν K) σ
            - Dist.mass (GSR.uniformDist (Deck N)) σ| := by
        rw [Dist.tv, vectorTV]
    _ ≤ (1 / 2 : Rat) * ∑ σ : Deck N, ∑ x : Deck N,
          |Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x|
            * (Dist.mass (K x) σ - alpha * Dist.mass (GSR.uniformDist (Deck N)) σ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [h3 σ]
        calc |∑ x : Deck N, (Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x)
              * (Dist.mass (K x) σ - alpha * Dist.mass (GSR.uniformDist (Deck N)) σ)|
            ≤ ∑ x : Deck N,
                |(Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x)
                  * (Dist.mass (K x) σ - alpha * Dist.mass (GSR.uniformDist (Deck N)) σ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x : Deck N,
              |Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x|
                * (Dist.mass (K x) σ - alpha * Dist.mass (GSR.uniformDist (Deck N)) σ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [abs_mul, abs_of_nonneg
              (show 0 ≤ Dist.mass (K x) σ
                  - alpha * Dist.mass (GSR.uniformDist (Deck N)) σ from by
                  linarith [hmin x σ])]
    _ = (1 / 2 : Rat) * ∑ x : Deck N,
          |Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x|
            * ∑ σ : Deck N, (Dist.mass (K x) σ
              - alpha * Dist.mass (GSR.uniformDist (Deck N)) σ) := by
        rw [Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
        rw [← Finset.mul_sum]
    _ = (1 / 2 : Rat) * ∑ x : Deck N,
          |Dist.mass ν x - Dist.mass (GSR.uniformDist (Deck N)) x| * (1 - alpha) := by
        refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
        congr 1
        calc ∑ σ : Deck N, (Dist.mass (K x) σ
              - alpha * Dist.mass (GSR.uniformDist (Deck N)) σ)
            = ∑ σ : Deck N, Dist.mass (K x) σ
              - alpha * ∑ σ : Deck N, Dist.mass (GSR.uniformDist (Deck N)) σ := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = 1 - alpha * 1 := by
              rw [Dist.sum_mass (K x), Dist.sum_mass (GSR.uniformDist (Deck N))]
          _ = 1 - alpha := by ring
    _ = (1 - alpha) * Dist.tv ν (GSR.uniformDist (Deck N)) := by
        rw [← Finset.sum_mul, Dist.tv, vectorTV]
        ring

/-- **General TV contraction under row minorization.**  Row minorization +
stationarity + `alpha <= 1` give `tv(run K t mu, U) <= (1 - alpha)^t *
tv(mu, U)`: one step contracts by `(1 - alpha)` (`one_step_contraction`),
and the factor compounds by induction. -/
theorem tv_run_le_of_row_minorization (K : FiniteKernel (Deck N) (Deck N)) (alpha : Rat)
    (hmin : ∀ x σ : Deck N,
      alpha * Dist.mass (GSR.uniformDist (Deck N)) σ ≤
        Dist.mass (FiniteKernel.apply (Dist.pointMass x) K) σ)
    (hstat : FiniteKernel.apply (GSR.uniformDist (Deck N)) K = GSR.uniformDist (Deck N))
    (halpha : alpha ≤ 1) (t : Nat) (mu : Dist (Deck N)) :
    Dist.tv (Dist.run K t mu) (GSR.uniformDist (Deck N)) ≤
      (1 - alpha) ^ t * Dist.tv mu (GSR.uniformDist (Deck N)) := by
  have hminK : ∀ x σ : Deck N,
      alpha * Dist.mass (GSR.uniformDist (Deck N)) σ ≤ Dist.mass (K x) σ := by
    intro x σ
    have h := hmin x σ
    rwa [FiniteKernel.apply_pointMass] at h
  induction t with
  | zero =>
      show Dist.tv mu (GSR.uniformDist (Deck N)) ≤
        (1 - alpha) ^ 0 * Dist.tv mu (GSR.uniformDist (Deck N))
      simp
  | succ t ih =>
      have hrw : Dist.run K (Nat.succ t) mu
          = FiniteKernel.apply (FiniteKernel.run K t mu) K := by
        show FiniteKernel.run K (Nat.succ t) mu
            = FiniteKernel.apply (FiniteKernel.run K t mu) K
        exact FiniteKernel.run_succ t K mu
      rw [hrw]
      calc Dist.tv (FiniteKernel.apply (FiniteKernel.run K t mu) K)
              (GSR.uniformDist (Deck N))
          ≤ (1 - alpha) * Dist.tv (FiniteKernel.run K t mu)
              (GSR.uniformDist (Deck N)) :=
            one_step_contraction K alpha hminK hstat _
        _ ≤ (1 - alpha) * ((1 - alpha) ^ t * Dist.tv mu (GSR.uniformDist (Deck N))) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr halpha)
        _ = (1 - alpha) ^ (Nat.succ t) * Dist.tv mu (GSR.uniformDist (Deck N)) := by
          rw [← mul_assoc, ← pow_succ', Nat.succ_eq_add_one]

/-- **O3 — TV contraction for the minorization mixture.**  From every start
distribution, `t` blocks contract the TV distance to the uniform law at rate
`(1 - alpha)^t` with `alpha = eta * N!/a^N`. -/
theorem minorization_contraction {N a : Nat} {hn : 0 < N} {ha : N ≤ a} {eta : Rat}
    {heta : 0 < eta ∧ eta ≤ 1} {t : Nat} {mu : Dist (Deck N)} :
    Dist.tv (Dist.run (minorizationMixture N a eta hn ha heta) t mu)
        (GSR.uniformDist (Deck N))
      ≤ (1 - minorizationAlpha N a eta) ^ t * Dist.tv mu (GSR.uniformDist (Deck N)) :=
  tv_run_le_of_row_minorization (minorizationMixture N a eta hn ha heta)
    (minorizationAlpha N a eta) (fun _ _ => minorization_kernel_ge) mixture_stationary
    (minorizationAlpha_le_one hn ha heta) t mu

/-- The concrete minorization constant: `N = 3, a = 3, eta = 1/2` gives
`alpha = (1/2) * 6 / 27 = 1/9`. -/
theorem minorization_instance_alpha : minorizationAlpha 3 3 (1 / 2 : Rat) = 1 / 9 := by
  rw [minorizationAlpha_def]
  norm_num

/-- The uniform mass on three cards is `1/6`. -/
theorem three_uniform_mass (σ : Deck 3) :
    Dist.mass (GSR.uniformDist (Deck 3)) σ = 1 / 6 := by
  rw [GSR.mass_uniformDist]
  have hcard : Fintype.card (Deck 3) = 6 := by native_decide
  rw [hcard]
  norm_num

/-- **O3 — the concrete one-step bound.**  From a point mass on three cards,
one mixture block lands within `(1 - 1/9) * (5/6) = 20/27` of the uniform
law. -/
theorem minorization_instance_one_step {x : Deck 3} :
    Dist.tv (Dist.run (minorizationMixture 3 3 (1 / 2 : Rat) (by decide) (by decide)
        ⟨by norm_num, by norm_num⟩) 1 (Dist.pointMass x))
        (GSR.uniformDist (Deck 3)) ≤ 20 / 27 := by
  have h := tv_run_le_of_row_minorization
    (minorizationMixture 3 3 (1 / 2 : Rat) (by decide) (by decide)
      ⟨by norm_num, by norm_num⟩)
    (minorizationAlpha 3 3 (1 / 2 : Rat))
    (fun y τ => minorization_kernel_ge)
    mixture_stationary
    (by rw [minorization_instance_alpha]; norm_num)
    1 (Dist.pointMass x)
  have htv : Dist.tv (Dist.pointMass x) (GSR.uniformDist (Deck 3)) = 5 / 6 := by
    rw [Dist.tv_pointMass, three_uniform_mass]
    norm_num
  rw [minorization_instance_alpha] at h
  rw [htv] at h
  have h2 : (1 - (1 / 9 : Rat)) ^ 1 * (5 / 6 : Rat) = 20 / 27 := by norm_num
  rw [h2] at h
  exact h

end FiniteDeck
end Shufflemath