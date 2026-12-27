module

public import Mathlib

@[expose] public section

/-!
# Finite laws, and laws on decks

`Dist α` is a law with rational chances, `FiniteKernel α β` a random step, `Dist.tv` the total variation distance.  Then the uniform law, the law of one shuffle after another (`conv`) and of the same shuffle again and again (`powConv`).
-/

namespace Shufflemath

noncomputable section

/-- An exact finite probability distribution with rational weights.

`Convexity.StdSimplex` carries nonnegativity and total mass one in the type, so
there is no separate probability-validity predicate to keep synchronized. -/
abbrev Dist (alpha : Type*) := Convexity.StdSimplex Rat alpha

namespace Dist

variable {alpha beta : Type*}

/-- The rational mass assigned to a point. -/
def mass (mu : Dist alpha) (x : alpha) : Rat :=
  mu.weights x

@[simp]
theorem mass_nonneg (mu : Dist alpha) (x : alpha) : 0 <= mass mu x := by
  exact mu.weights_nonneg x

@[simp]
theorem sum_mass [Fintype alpha] (mu : Dist alpha) :
    Finset.sum Finset.univ (fun x => mass mu x) = 1 := by
  simp [mass]

/-- Construct an exact finite distribution from a normalized rational function.

This is the boundary used to turn a computational vector or stochastic-matrix row
into the semantic `Dist` representation. -/
noncomputable def ofFun [Fintype alpha]
    (f : alpha -> Rat)
    (hnonneg : forall x, 0 <= f x)
    (htotal : Finset.sum Finset.univ f = 1) : Dist alpha where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg x := by
    simpa using hnonneg x
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using htotal

@[simp]
theorem mass_ofFun [Fintype alpha]
    (f : alpha -> Rat)
    (hnonneg : forall x, 0 <= f x)
    (htotal : Finset.sum Finset.univ f = 1)
    (x : alpha) :
    mass (ofFun f hnonneg htotal) x = f x := by
  rfl

/-- Point mass at `x`. -/
def pointMass (x : alpha) : Dist alpha :=
  Convexity.StdSimplex.single x

@[simp]
theorem mass_pointMass [DecidableEq alpha] (x y : alpha) :
    mass (pointMass x) y = if y = x then 1 else 0 := by
  simp [mass, pointMass, Finsupp.single_apply, eq_comm]

/-- The mass of a pushforward at `y` is the fiber sum of the source masses:
    the `StdSimplex` pushforward is the `Finsupp.mapDomain` pushforward, so the
    mass at `y` collects exactly the masses `μ x` with `f x = y`. -/
theorem map_mass_eq_univ_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : Dist α) (f : α → β) (y : β) :
    mass (μ.map f) y =
      (Finset.univ : Finset α).sum (fun x => (if f x = y then mass μ x else 0)) := by
  simp only [mass, Convexity.StdSimplex.map]
  have hL : (Finsupp.mapDomain f μ.weights) y =
      (Finset.univ : Finset α).sum (fun x => (if f x = y then μ.weights x else 0)) := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    simp [Finsupp.single_apply, Finsupp.sum_fintype, eq_comm (a := y)]
  exact hL
@[simp]
theorem join_sConvexComb {X : Type*} (f : Dist (Dist X)) : f.join = f.sConvexComb := by
  ext
  simp only [Convexity.StdSimplex.join, Convexity.StdSimplex.weights_sConvexComb]

end Dist

/-- A finite exact Markov kernel. Each row is a probability distribution by
construction. -/
abbrev FiniteKernel (alpha beta : Type*) := alpha -> Dist beta

namespace FiniteKernel

variable {alpha beta gamma delta : Type*}

/-- Kernel induced by a deterministic state transformation. -/
def deterministic (f : alpha -> beta) : FiniteKernel alpha beta :=
  fun x => Dist.pointMass (f x)

/-- Identity kernel. -/
def identity : FiniteKernel alpha alpha :=
  deterministic id

/-- Apply a finite kernel to an input distribution. -/
def apply (mu : Dist alpha) (K : FiniteKernel alpha beta) : Dist beta :=
  (mu.map K).join

/-- Compose kernels in execution order: first `K`, then `L`. -/
def comp (K : FiniteKernel alpha beta) (L : FiniteKernel beta gamma) :
    FiniteKernel alpha gamma :=
  fun x => ((K x).map L).join

/-- Pushing a distribution through a kernel and then reading a mass is the
`μ`-weighted sum of the corresponding kernel-row masses: the mass of the
kernel pushforward (the `μ`-weighted mixture of rows) at `x` is
`∑_j μ(j) K(j, x)`. -/
theorem apply_mass [Fintype alpha] [Fintype beta] [DecidableEq alpha] [DecidableEq beta]
    (mu : Dist alpha) (K : FiniteKernel alpha beta) (x : beta) :
    Dist.mass (apply mu K) x = Finset.sum Finset.univ (fun j => Dist.mass mu j * Dist.mass (K j) x) := by
  unfold apply
  unfold Dist.mass
  simp only [Convexity.StdSimplex.weights_join, Convexity.StdSimplex.weights_map]
  rw [Finsupp.sum_apply]
  simp [Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.smul_apply]
  have h1 : ((Finset.sum Finset.univ fun i => Finsupp.single (K i) (mu.weights i)).sum
      (fun a₁ b => b * a₁.weights x)) =
      Finset.sum Finset.univ fun i => (Finsupp.single (K i) (mu.weights i)).sum
        (fun a₁ b => b * a₁.weights x) := by
    rw [Finsupp.sum_finsetSum]
    · intro a
      ring
    · intro a m₁ m₂
      ring
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finsupp.sum_single_index (h_zero := by ring)

/-- `comp K identity = K`: the identity kernel is a right unit for composition. -/
@[simp]
theorem comp_id_right (K : FiniteKernel alpha beta) : comp K identity = K := by
  funext x
  simp only [comp, identity, Dist.join_sConvexComb]
  exact Convexity.StdSimplex.iConvexComb_single (K x)

end FiniteKernel

end

/-- Two independent choices. -/
noncomputable def distProductFinsupp {α β : Type*} (p : Dist α) (q : Dist β) : Dist (α × β) := (p.map fun a => q.map fun b => (a, b)).join

@[simp] theorem distProductFinsupp_mass {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (p : Dist α) (q : Dist β) (a : α) (b : β) :
    (distProductFinsupp p q).weights (a, b) = p.weights a * q.weights b := by
  have := FiniteKernel.apply_mass p (fun a => q.map fun b => (a, b)) (a, b)
  simp only [FiniteKernel.apply, Dist.mass] at this
  rw [distProductFinsupp, this, Finset.sum_eq_single a]
  · congr 1
    have := Dist.map_mass_eq_univ_fiber q (fun b => (a, b)) (a, b)
    simpa [Dist.mass] using this
  · intro x _ h
    have := Dist.map_mass_eq_univ_fiber q (fun b => (x, b)) (a, b)
    simp only [Dist.mass] at this
    rw [this]; simp [h]
  · simp

/-- Total variation distance: half the sum of the differences. -/
def Dist.tv {α : Type*} [Fintype α] (p q : Dist α) : ℚ := (1 / 2 : ℚ) * ∑ x, |Dist.mass p x - Dist.mass q x|

theorem Dist.tv_nonneg {α : Type*} [Fintype α] (p q : Dist α) : 0 ≤ Dist.tv p q := by unfold Dist.tv; positivity

namespace GSR

/-- All elements equally likely. -/
noncomputable def uniformDist (β : Type*) [Fintype β] [Nonempty β] : Dist β :=
  Dist.ofFun (fun _ => (Fintype.card β : Rat)⁻¹) (fun _ => by positivity) (by
    have hcard : (Fintype.card β : Rat) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card β ≠ 0)
    simp [nsmul_eq_mul, hcard])

@[simp] theorem mass_uniformDist {β : Type*} [Fintype β] [Nonempty β] (b : β) : Dist.mass (uniformDist β) b = (Fintype.card β : Rat)⁻¹ := by
  simp only [Dist.mass, uniformDist, Dist.ofFun, Finsupp.coe_equivFunOnFinite_symm]

end GSR

namespace FiniteDeck

/-- The orders of `N` cards; `σ k` is the card at position `k`. -/
abbrev Deck (N : ℕ) := Equiv.Perm (Fin N)

noncomputable instance (N : ℕ) : Nonempty (Equiv.Perm (Fin N)) := ⟨1⟩

variable {N : ℕ}

/-- The law of `x * y`: first `x` by the law `μ`, then `y` by `ν`. -/
noncomputable def conv (μ ν : Dist (Deck N)) : Dist (Deck N) := (distProductFinsupp μ ν).map fun z => z.1 * z.2

/-- The same shuffle `t` times. -/
noncomputable def powConv (W : Dist (Deck N)) (t : ℕ) : Dist (Deck N) := Nat.rec (Dist.pointMass (Equiv.refl (Fin N))) (fun _ ih => conv ih W) t

lemma powConv_succ' (W : Dist (Deck N)) (t : ℕ) : powConv W (t + 1) = conv (powConv W t) W := rfl

lemma dist_ext {X : Type*} {p q : Dist X} (h : ∀ x, Dist.mass p x = Dist.mass q x) : p = q := Convexity.StdSimplex.ext (Finsupp.ext h)

theorem uniform_map {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y] (f : X → Y) (y : Y) :
    Dist.mass ((GSR.uniformDist X).map f) y = (Finset.univ.filter fun x => f x = y).card / (Fintype.card X : ℚ) := by
  rw [Dist.map_mass_eq_univ_fiber]
  simp only [GSR.mass_uniformDist]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end FiniteDeck

end Shufflemath
