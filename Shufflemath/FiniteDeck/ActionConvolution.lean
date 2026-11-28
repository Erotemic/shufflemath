/-
Copyright (c) 2026 Jon Crall.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Shufflemath.Finite
public import Shufflemath.FiniteDeck.TwoPile
public import Shufflemath.FiniteDeck.PositionAction
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
## The action–convolution compatibility lemma (2026‑11‑23 strategy doc §A, §C)

The strategy doc says: *"Check `*` vs `trans` first … Prove *one* general
associativity/compatibility lemma, **before induction**: `act(q, act(p, d)) =
act(q.trans p, d)`."*  This module is that lemma, settled at the `*` group level,
plus the group-level convolution the induction will be written against.  Nothing
here instantiates `N = 99`, so it compiles wall-free at any size.

### The `*`-vs-`trans` orientation (settled, §A)

Three facts fix the orientation:

1. `Equiv.trans e₁ e₂` has `toFun = e₂ ∘ e₁` (`Logic/Equiv/Defs.lean:163`), so
   **`(e₁.trans e₂) x = e₂ (e₁ x)`**: the *left* argument `e₁` is applied first.
2. The `Mul` instance on `Equiv.Perm` is `f * g = g.trans f`
   (`perm_mul_eq_trans_flip`, `PositionAction.lean:161`), so as a function
   **`f * g = f ∘ g`**: the *right* factor `g` is applied first.
3. The action `act(p, d) = p.trans d = d ∘ p` **pre-composes** `p`, i.e. the card
   at position `i` of the result is the current deck's card at position `p i`
   (`PositionAction.lean`).

Because the action pre-composes, the *position-map* order of a composition is the
**reverse** of the *physical* shuffle order.  The clean consequence, stated and
proved below: **`a * b` represents "do `a` first, then do `b`"** (physical order,
first-done on the left).  This is exactly the review's §A equation
`act(h, act(s, d)) = (h.trans s).trans d` — the combined permutation of "swap `s`
then local `h`" is `h.trans s = s * h`.

Everything is generic in `N`; no `Equiv.Perm (Fin 99)` term is forced.
-/

variable {N : Nat}

/-- The **action** of a position permutation `p` on a deck `d`:  `p.trans d`,
    whose value at position `i` is the current deck's card at position `p i`
    (`(p.trans d) i = d (p i)`).  This is the review's `act(p, d)`. -/
noncomputable def act (p d : Deck N) : Deck N := p.trans d

/-- The **group-level convolution** of two position-permutation laws, at the `*`
    level.  `conv μ ν` is the law on `Deck N` of the product `x * y` where
    `x ∼ μ` and `y ∼ ν` are independent;  because `*` is physical order (first
    `μ`, then `ν`), this is the law of "do a `μ`-sample, then do a `ν`-sample".
    Written with the `*` group operation (not `trans`), per §A.  Its mass at a
    deck permutation `z` is the tensor-fiber sum `Σ_{x * y = z} μ x · ν y` (see
    `convMass`, proved over the finite supports, never the `N!` deck space). -/
noncomputable def conv (μ ν : Dist (Deck N)) : Dist (Deck N) :=
  (distProductFinsupp μ ν).map (fun (z : Deck N × Deck N) => z.1 * z.2)

/-- The **group-level convolution** of two laws on an arbitrary group `G`, at
    the `*` level — the law on `G` of the product `z.1 * z.2` where `z` is drawn
    from the independent product law `distProductFinsupp μ ν`.  This is the
    law of "draw `x ∼ μ`, draw `y ∼ ν` (independent), return `x * y`".  Same
    `map`/`join` shape as the deck-level `conv`, but generic over the group —
    no `Deck N`, no `Fintype`.  `Fintype`-free, defined directly from the
    `StdSimplex` machinery. -/
noncomputable def convOf {G : Type*} [Mul G] (μ ν : Dist G) : Dist G :=
  (distProductFinsupp μ ν).map (fun z => z.1 * z.2)

/-- **Generic convolution power** (the deck-free analog of the deck-level
    `powConv`):  `convOfPow W 0` is the point mass at the group identity, and
    `convOfPow W (t+1) = convOf (convOfPow W t) W` — a left fold of the new
    noise `W` on the right, matching the physical order of `t` successive
    applications.  Generic over the group; no Fintype. -/
noncomputable def convOfPow {G : Type*} [Mul G] [One G] (W : Dist G) (t : Nat) : Dist G :=
  Nat.rec (Dist.pointMass (1 : G)) (fun _ ih => convOf ih W) t

/-- **Convolution power**:  `powConv W 0` is the point mass at the identity
    permutation, and `powConv W (t + 1) = conv (powConv W t) W` —  a left fold of
    the new noise `W` on the right, matching the physical order of `t` successive
    applications.  (The bridge `powConvRunEq`, proved in a follow-up, states that
    this equals the law of `t` successive runs of the action kernel.) -/
noncomputable def powConv (W : Dist (Deck N)) (t : Nat) : Dist (Deck N) :=
  Nat.rec (Dist.pointMass (Equiv.refl (Fin N))) (fun _ ih => conv ih W) t

/-! ### The composition law (the one lemma §C requires before induction) -/

/-- **The action–convolution compatibility lemma.**  The single action of the
    product `a * b` on the deck `d` equals "act with `a`, then act with `b`":

    `act (a * b) d = act b (act a d)`.

    Since `a * b = b.trans a` (`perm_mul_eq_trans_flip`) and `Equiv.trans` is
    associative (`Equiv.trans_assoc`, `Logic/Equiv/Defs.lean:319`), the left side
    is `(b.trans a).trans d = b.trans (a.trans d)`, which is exactly the right
    side unfolded.  This is the review's §A equation `act(h, act(s, d)) =
    (h.trans s).trans d` written at the `*` level (with `a = s`, `b = h`). -/
theorem act_composition (a b d : Deck N) :
    act (a * b) d = act b (act a d) := by
  simp only [act]
  -- Goal:  (a * b).trans d = b.trans (a.trans d).
  rw [perm_mul_eq_trans_flip]
  -- Now  (a * b) = b.trans a,  so  LHS = (b.trans a).trans d.
  exact Equiv.trans_assoc b a d

/-- **Pointwise form** of `act_composition`:  the card at position `i` after the
    combined action `a * b` on `d` is `d (a (b i))` —  the position `i` is first
    mapped by `b`, then by `a`, then the deck is read.  (This is the reverse of
    the *physical* order "do `a` then do `b`", which is exactly the pre-
    composition phenomenon noted in the header.)  One `Equiv.trans_apply` chain
    plus the `*`-flip;  no `Fintype`, no `99!`. -/
theorem act_composition_apply (a b d : Deck N) (i : Fin N) :
    (act (a * b) d) i = d (a (b i)) := by
  have hmul : a * b = b.trans a := perm_mul_eq_trans_flip a b
  rw [act, hmul]
  simp only [Equiv.trans_apply]

-- ---------------------------------------------------------------------------
-- The action-convolution bridge:  joining the pushed kernel equals pushing
-- the convolution.
-- ---------------------------------------------------------------------------

/-- **Join–map commutation** at the Finsupp level:  pushing a distribution of
    distributions through `g` and then joining equals joining and then
    pushing.  This is the `E[ f(X) ]`-level form of the fact that the push-
    forward of a barycentric integral is the barycentric integral of the
    pushforward.  Proved at the `Finsupp` level (no `Fintype`):  both sides
    carry the weight `∑_{s ∋ x} f s * s x` at `g x`,  unfolded through
    `mapDomain`/`sum_sum_index`/`sum_smul_index`/`smul_sum`. -/
theorem joinMapComm {X Y : Type*} (f : Convexity.StdSimplex Rat (Convexity.StdSimplex Rat X))
    (g : X → Y) :
    (f.map (fun (h : Convexity.StdSimplex Rat X) => h.map g)).join = f.join.map g := by
  ext1
  simp [Finsupp.mapDomain, Finsupp.sum_sum_index, Finsupp.sum_smul_index, Finsupp.smul_sum, add_smul]

/-- Pushing a point mass through a map gives the point mass at the image. -/
theorem pointMassMap {X Y : Type*} (x : X) (f : X → Y) :
    (Dist.pointMass x).map f = Dist.pointMass (f x) := by
  ext1
  simp [Dist.pointMass]

/-- **Point-mass convolution law** (the Fubini special case):  convolving a
    point mass at `x` with any law `ν` on the group `G` gives the translate-by-`x`
    of `ν` — the law `ν.map (fun y => x * y)`.  This is the `x`-point-mass case of
    the general *product-convolution identity*
    `convOf (distProductFinsupp μ₁ μ₂) (distProductFinsupp ν₁ ν₂) =
       distProductFinsupp (convOf μ₁ ν₁) (convOf μ₂ ν₂)` (the Fubini/product law,
    landed as `convOf_prod` below — this `x`-point-mass special case is its
    degenerate `μ₁ = pointMass x` instance, proved here by the same Fintype-free
    chain the deck-level `convMapEqApplyMap` uses:  `joinMapComm`, then `map_map`
    (fusing the outer maps), then `pointMassMap` and `join_pointMass`). -/
theorem convOf_pointMass {G : Type*} [Mul G] (x : G) (ν : Dist G) :
    convOf (Dist.pointMass x) ν = ν.map (fun y => x * y) := by
  rw [convOf, distProductFinsupp, ← joinMapComm]
  simp only [Convexity.StdSimplex.map_map]
  rw [pointMassMap, Dist.join_pointMass]

/-- **The product-convolution identity** (Fubini over the product law): the
    convolution of the independent product laws is the independent product of
    the convolutions.
    `convOf (distProductFinsupp μ₁ μ₂) (distProductFinsupp ν₁ ν₂) =
       distProductFinsupp (convOf μ₁ ν₁) (convOf μ₂ ν₂)`.
    Both sides are the law on `α × β` of `(x₁ * x₂, y₁ * y₂)` for independent
    draws from `μ₁ μ₂` and `ν₁ ν₂` — the product law factors over the two
    components, and the identity is the Fubini swap of the four sum blocks.
    Proved by `ext1` + the `mapDomain`/`join` simp chain (the same set the
    deck-level `convMapEqApplyMap` and `distProductFinsupp_mass` use), landing the
    two sides as nested sums over `μ₁ μ₂ ν₁ ν₂`; the Fubini swap is a single
    `Finsupp.sum_comm` (swapping the `μ₂` and `ν₁` blocks) applied inside the
    outer sums, and the residual pointwise equality is a ring rearrangement of
    the four-weight product.  `Fintype`-free, generic over the group. -/
theorem convOf_prod {α β : Type*} [Mul α] [Mul β]
    (μ₁ : Dist α) (μ₂ : Dist β) (ν₁ : Dist α) (ν₂ : Dist β) :
    convOf (distProductFinsupp μ₁ μ₂) (distProductFinsupp ν₁ ν₂) =
      distProductFinsupp (convOf μ₁ ν₁) (convOf μ₂ ν₂) := by
  ext1
  simp [convOf, distProductFinsupp, Convexity.StdSimplex.map, Convexity.StdSimplex.join,
    Finsupp.mapDomain, Finsupp.sum_sum_index, Finsupp.smul_sum, add_smul]
  have hL : (μ₁.weights.sum fun a b => μ₂.weights.sum fun a_1 b_1 => ν₁.weights.sum fun a_2 b_2 =>
      ν₂.weights.sum fun a_3 b_3 => Finsupp.single (a * a_2, a_1 * a_3) (b * b_1 * (b_2 * b_3)))
      = (μ₁.weights.sum fun a b => ν₁.weights.sum fun a_2 b_2 => μ₂.weights.sum fun a_1 b_1 =>
      ν₂.weights.sum fun a_3 b_3 => Finsupp.single (a * a_2, a_1 * a_3) (b * b_1 * (b_2 * b_3))) := by
    apply Finsupp.sum_congr
    intro a _
    exact Finsupp.sum_comm _ _ _
  rw [hL]
  apply Finsupp.sum_congr
  intro a _
  apply Finsupp.sum_congr
  intro b _
  apply Finsupp.sum_congr
  intro a_1 _
  apply Finsupp.sum_congr
  intro a_3 _
  congr 1
  ring

/-- **Convolution through a homomorphism (the conv-map identity).**  Pushing
    a convolution through a group homomorphism is the convolution of the
    pushed-forward laws:
    `(convOf μ ν).map f = convOf (μ.map f) (ν.map f)`.

    Both sides are the law on `H` of the product of two independent draws; the
    pushforward of the product sum is computed by the fiber decomposition of the
    pushforward mass (`Dist.map_mass_eq_univ_fiber`), and the two sides are
    reconciled by the fiber-sum collapse — the H-fiber-sum product form of the
    tensor-fiber sum rewrites to the G-pair sum, using the homomorphism
    identity `f (a * b) = f a * f b`.  `Fintype`-based, generic over the
    source and target groups; `DecidableEq` needed for the product-sum
    bookkeeping. -/
theorem convOf_map_comp {G H : Type*} [Fintype G] [Fintype H] [Mul G] [Mul H]
    [DecidableEq G] [DecidableEq H]
    (f : G → H) (hf : ∀ a b : G, f (a * b) = f a * f b) (μ ν : Dist G) :
    convOf (μ.map f) (ν.map f) = (convOf μ ν).map f := by
  classical
  ext z
  change Dist.mass (Convexity.StdSimplex.map (fun w => w.1 * w.2)
      (distProductFinsupp (μ.map f) (ν.map f))) z =
    Dist.mass ((Convexity.StdSimplex.map (fun w => w.1 * w.2) (distProductFinsupp μ ν)).map f) z
  rw [Convexity.StdSimplex.map_map]
  simp only [Dist.map_mass_eq_univ_fiber]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp
  have hmassH : ∀ (p q : Dist H) (a b : H),
      Dist.mass (distProductFinsupp p q) (a, b) = Dist.mass p a * Dist.mass q b := by
    intro p q a b
    exact distProductFinsupp_mass p q a b
  have hmassG : ∀ (p q : Dist G) (a b : G),
      Dist.mass (distProductFinsupp p q) (a, b) = Dist.mass p a * Dist.mass q b := by
    intro p q a b
    exact distProductFinsupp_mass p q a b
  simp only [hmassH, hmassG, Dist.map_mass_eq_univ_fiber]
  have hfact : ∀ x x_1 : H,
      (if x * x_1 = z then (∑ x_2 : G, if f x_2 = x then μ.mass x_2 else 0) * (∑ x_3 : G, if f x_3 = x_1 then ν.mass x_3 else 0) else 0)
      = (∑ x_2 : G, if f x_2 = x then μ.mass x_2 else 0) * (if x * x_1 = z then (∑ x_3 : G, if f x_3 = x_1 then ν.mass x_3 else 0) else 0) := by
    intro x x_1
    by_cases hc : x * x_1 = z
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
  simp only [hfact]
  have hfactor : ∀ x : H, (∑ x_1 : H, (∑ x_2 : G, if f x_2 = x then μ.mass x_2 else 0) * (if x * x_1 = z then (∑ x_3 : G, if f x_3 = x_1 then ν.mass x_3 else 0) else 0))
      = (∑ x_2 : G, if f x_2 = x then μ.mass x_2 else 0) * ∑ x_1 : H, (if x * x_1 = z then (∑ x_3 : G, if f x_3 = x_1 then ν.mass x_3 else 0) else 0) := by
    intro x
    rw [← Finset.mul_sum]
  simp only [hfactor]
  have hcoll : ∀ x : H, (∑ x_1 : H, if x * x_1 = z then (∑ x_3 : G, if f x_3 = x_1 then ν.mass x_3 else 0) else 0)
      = ∑ x_3 : G, if x * (f x_3) = z then ν.mass x_3 else 0 := by
    intro x
    have hinner : ∀ x_1 : H,
        (if x * x_1 = z then (∑ x_3 : G, if f x_3 = x_1 then ν.mass x_3 else 0) else 0)
        = ∑ x_3 : G, if x * x_1 = z then (if f x_3 = x_1 then ν.mass x_3 else 0) else 0 := by
      intro x_1
      by_cases hc : x * x_1 = z
      · rw [ite_eq_left hc]; simp [hc]
      · rw [ite_eq_right hc]; simp [hc]
    simp only [hinner]
    rw [Finset.sum_comm]
    have hper1 : ∀ x_3 : G,
        (∑ x_1 : H, if x * x_1 = z then (if f x_3 = x_1 then ν.mass x_3 else 0) else 0)
        = if x * (f x_3) = z then ν.mass x_3 else 0 := by
      intro x_3
      rw [Finset.sum_eq_single (f x_3)]
      · simp
      · intro b _ hne
        by_cases h1 : x * b = z
        · by_cases h2 : f x_3 = b
          · exact (hne h2.symm).elim
          · simp [h1, h2]
        · simp [h1]
      · intro hneg
        exact absurd (Finset.mem_univ (f x_3)) hneg
    rw [Finset.sum_congr rfl (fun x_3 _ => hper1 x_3)]
  simp only [hcoll]
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have hper3 : ∀ x_2 : G, (∑ x : H, ∑ j : G, (if f x_2 = x then μ.mass x_2 else 0) * (if x * f j = z then ν.mass j else 0))
      = μ.mass x_2 * ∑ j : G, if (f x_2) * f j = z then ν.mass j else 0 := by
    intro x_2
    have hfact : ∀ x : H, (∑ j : G, (if f x_2 = x then μ.mass x_2 else 0) * (if x * f j = z then ν.mass j else 0))
        = (if f x_2 = x then μ.mass x_2 else 0) * ∑ j : G, if x * f j = z then ν.mass j else 0 := by
      intro x
      rw [← Finset.mul_sum]
    rw [show (∑ x : H, ∑ j : G, (if f x_2 = x then μ.mass x_2 else 0) * (if x * f j = z then ν.mass j else 0))
        = ∑ x : H, (if f x_2 = x then μ.mass x_2 else 0) * ∑ j : G, if x * f j = z then ν.mass j else 0 from Finset.sum_congr rfl (fun x _ => hfact x)]
    rw [Finset.sum_eq_single (f x_2)]
    · rw [ite_eq_left rfl]
    · intro b _ hne
      by_cases h1 : f x_2 = b
      · exact (hne h1.symm).elim
      · simp [h1]
    · intro hneg
      exact absurd (Finset.mem_univ (f x_2)) hneg
  rw [Finset.sum_congr rfl (fun x_2 _ => hper3 x_2)]
  have hper4 : ∀ x_2 : G, (μ.mass x_2 * ∑ j : G, if (f x_2) * f j = z then ν.mass j else 0)
      = ∑ j : G, if f (x_2 * j) = z then μ.mass x_2 * ν.mass j else 0 := by
    intro x_2
    rw [Finset.mul_sum]
    have hper4_aux : ∀ j : G, (μ.mass x_2 * if (f x_2) * f j = z then ν.mass j else 0)
        = if f (x_2 * j) = z then μ.mass x_2 * ν.mass j else 0 := by
      intro j
      rw [hf x_2 j]
      simp [mul_ite]
    rw [Finset.sum_congr rfl (fun j _ => hper4_aux j)]
  rw [Finset.sum_congr rfl (fun x_2 _ => hper4 x_2)]
  rw [show (Finset.univ : Finset (G × G)) = (Finset.univ : Finset (G)) ×ˢ (Finset.univ : Finset (G)) from by
    ext q
    simp [Finset.mem_univ]]
  rw [Finset.sum_product]

/-- **Deck-level form** of the conv-map identity: pushing a deck-level
    convolution through a deck homomorphism is the convolution of the pushed
    laws.  Direct corollary of `convOf_map_comp` (the deck-level `conv` is the
    `Deck N` specialization of `convOf`). -/
theorem conv_map_comp {N : Nat} (μ ν : Dist (Deck N)) (f : Deck N → Deck N)
    (hf_mul : ∀ a b : Deck N, f (a * b) = f a * f b) :
    conv (μ.map f) (ν.map f) = (conv μ ν).map f :=
  convOf_map_comp f hf_mul μ ν

/-- **The t-fold convolution power of a pushed law is the pushforward of the
    t-fold convolution power** — the iteration/exponentiation form of
    `convOf_map_comp`.  Both sides are the law on `H` of `t` independent
    pushed draws composed left-to-right; the base case is the point mass at
    `f 1` (the identity of `H`) and the step is one application of
    `convOf_map_comp` inside the `Nat.rec`.  Generic over the groups. -/
theorem convOfPow_map_comp {G H : Type*} [Mul G] [One G] [Mul H] [One H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (f : G → H) (hf : ∀ a b : G, f (a * b) = f a * f b) (hf1 : f 1 = 1)
    (μ : Dist G) (t : Nat) :
    convOfPow (μ.map f) t = (convOfPow μ t).map f := by
  induction t with
  | zero =>
    show Dist.pointMass (1 : H) = (Dist.pointMass (1 : G)).map f
    rw [pointMassMap, hf1]
  | succ t ih =>
    show convOf (convOfPow (μ.map f) t) (μ.map f) = (convOf (convOfPow μ t) μ).map f
    rw [ih, convOf_map_comp f hf]

/-- The product law of two point masses is the point mass of the product. -/
theorem distProductFinsupp_pointMass {α β : Type*} (a : α) (b : β) :
    distProductFinsupp (Dist.pointMass a) (Dist.pointMass b) = Dist.pointMass (a, b) := by
  unfold distProductFinsupp
  rw [pointMassMap]
  rw [pointMassMap, Dist.join_pointMass]

/-- **The t-fold convolution power of an independent product law is the
    independent product of the t-fold powers** — the iteration/exponentiation
    form of the `convOf_prod` Fubini identity.  Both sides are the law of
    `(x₁^t, y₁^t) * (x₂^t, y₂^t)`-style products accumulated `t` times; the base
    case is the product point-mass identity, the step is one application of
    `convOf_prod` inside the `Nat.rec`.  Generic over the group; no Fintype. -/
theorem convOfPow_distProductFinsupp {α β : Type*} [Mul α] [Mul β] [One α] [One β]
    (μ : Dist α) (ν : Dist β) (t : Nat) :
    convOfPow (distProductFinsupp μ ν) t =
      distProductFinsupp (convOfPow μ t) (convOfPow ν t) := by
  induction t with
  | zero =>
    show Dist.pointMass (1 : α × β) = distProductFinsupp (Dist.pointMass (1 : α))
      (Dist.pointMass (1 : β))
    rw [distProductFinsupp_pointMass]
    rfl
  | succ t ih =>
    show convOf (convOfPow (distProductFinsupp μ ν) t) (distProductFinsupp μ ν) =
      distProductFinsupp (convOf (convOfPow μ t) μ) (convOf (convOfPow ν t) ν)
    rw [ih, convOf_prod]


/-- **The t-fold convolution power of the deck-level product law, in `distProduct` form.**  The
    deck-level consumer of `convOfPow_distProductFinsupp`: the t-fold convolution power of the
    `Fintype`-based `distProduct` law on the product group is the `distProduct` of the t-fold
    powers.  Stated over both product forms (bridged by `distProduct_eq_distProductFinsupp`) so
    the `Fintype`-based `distProduct` — the form the two-pile corrected-law bridge
    `rhoRoundFiniteCorrected_eq_productPullLaw` builds on — is available for the t-fold
    factorization directly. -/
theorem powConv_distProduct {α β : Type*} [Fintype α] [Fintype β] [Mul α] [Mul β] [One α] [One β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (μ : Dist α) (ν : Dist β) (t : Nat) :
    convOfPow (distProduct μ ν) t = distProduct (convOfPow μ t) (convOfPow ν t) := by
  rw [distProduct_eq_distProductFinsupp μ ν,
    distProduct_eq_distProductFinsupp (convOfPow μ t) (convOfPow ν t)]
  exact convOfPow_distProductFinsupp μ ν t


/-- The deck-level form of the point-mass convolution law, as a direct
    corollary of the generic `convOf_pointMass` (the deck `conv` is the same
    `map`/`join` shape, specialized to `Deck N`).  Useful for read-back laws
    like "the first-step kernel applied to a point mass is the translate of the
    second law by the point". -/
theorem conv_pointMass {N : Nat} (x : Deck N) (W : Dist (Deck N)) :
    conv (Dist.pointMass x) W = W.map (fun y => x * y) :=
  convOf_pointMass x W

/-- The identity permutation acts trivially on any deck. -/
theorem reflAct (d : Deck N) : act (Equiv.refl (Fin N)) d = d := by
  simp [act, Equiv.refl_trans]

/-- **One-step convolution compatibility** (the join–map crack):  applying the
    action kernel of `W` to the pushed deck law `(μ).map (·.trans d)` equals
    pushing the one-step convolution `conv μ W`.  The two sides are both
    `((μ.map (λ p, W.map (λ q, (p, q)))).join).map (λ z, act (z.1 * z.2) d)`:
    the left side via `permutationActionKernel_eq_map` (a definitional
    unfolding) and `joinMapComm`;  the right side via the definition of
    `conv` and `distProductFinsupp`. -/
theorem convMapEqApplyMap (μ W : Dist (Deck N)) (d : Deck N) :
    FiniteKernel.apply (μ.map (fun p => act p d)) (permutationActionKernel W) =
    (conv μ W).map (fun p => act p d) := by
  unfold FiniteKernel.apply
  rw [Convexity.StdSimplex.map_map]
  -- `permutationActionKernel W (act x d)` is definitionally
  -- `W.map (fun q => act q (act x d))` (`permutationActionKernel_eq_map` is
  -- `@[defeq]`):  spell it out so the two sides share a spine.
  change (μ.map (fun (x : Deck N) => (W.map (fun (q : Deck N) => act q (act x d)) : Dist (Deck N)))).join =
      (conv μ W).map (fun p => act p d)
  have hinner : (fun x : Deck N => W.map (fun q => act q (act x d))) =
                (fun x => (W.map (fun q => (x, q))).map (fun z => act (z.1 * z.2) d)) := by
    funext x
    have h1 : (W.map (fun q => (x, q))).map (fun z => act (z.1 * z.2) d) =
              W.map (fun q => act (x * q) d) := by
      rw [Convexity.StdSimplex.map_map]
    have h2 : W.map (fun q => act q (act x d)) = W.map (fun q => act (x * q) d) := by
      exact congrArg (fun f => W.map f) (funext fun q => by rw [← act_composition])
    simpa [h1] using h2
  -- Left side:  pull the inner push out of the join.
  have hL : (μ.map (fun x => W.map (fun q => act q (act x d)))).join =
      ((μ.map (fun p => W.map (fun q => (p, q)))).join).map (fun z => act (z.1 * z.2) d) := by
    rw [hinner, ← Convexity.StdSimplex.map_map, joinMapComm]
  -- Right side:  unfold `conv` and `distProductFinsupp`.
  have hR : (conv μ W).map (fun p => act p d) =
      ((μ.map (fun p => W.map (fun q => (p, q)))).join).map (fun z => act (z.1 * z.2) d) := by
    unfold conv
    rw [Convexity.StdSimplex.map_map, distProductFinsupp]
  simp [hL, hR]

/-- **The action-convolution headline**:  the law of `t` successive runs of
    the permutation action kernel from a point mass on `d` equals the
    pushforward of the `t`-fold convolution power of the action law.  I.e.
    `FiniteKernel.run (permutationActionKernel W) t (Dist.pointMass d) =
    (powConv W t).map (·.trans d)`.  Proved by a simultaneous induction on
    the run count:  the `n + 1` step is `convMapEqApplyMap` followed by the
    induction hypothesis and `powConv`'s recursive definition;  the base
    (`t = 0`) is `powConv W 0 = pointMass (Equiv.refl (Fin N))` (the
    `Nat.recOn 0` base of `powConv`) plus `pointMassMap` and `reflAct`. -/
theorem powConvRunEq (W : Dist (Deck N)) (t : Nat) (d : Deck N) :
    FiniteKernel.run (permutationActionKernel W) t (Dist.pointMass d) =
    (powConv W t).map (fun p => act p d) := by
  have hstrong : ∀ (n j : Nat),
      FiniteKernel.run (permutationActionKernel W) n ((powConv W j).map (fun p => act p d)) =
      (powConv W (n + j)).map (fun p => act p d) := by
    intro n
    induction n with
    | zero =>
        simp [zero_add]
    | succ n ih =>
        intro j
        have hstep : FiniteKernel.run (permutationActionKernel W) (n + 1) ((powConv W j).map (fun p => act p d)) =
            FiniteKernel.run (permutationActionKernel W) n (FiniteKernel.apply ((powConv W j).map (fun p => act p d)) (permutationActionKernel W)) := by
          rfl
        rw [hstep, convMapEqApplyMap]
        rw [show (conv (powConv W j) W) = (powConv W (j + 1)) from rfl]
        rw [ih (j + 1)]
        simp [Nat.add_comm, Nat.add_left_comm]
  have hbase : (powConv W 0).map (fun p => act p d) = Dist.pointMass d := by
    show (Dist.pointMass (Equiv.refl (Fin N))).map (fun p => act p d) = Dist.pointMass d
    rw [pointMassMap, reflAct]
  simpa [hbase, Nat.add_zero] using hstrong t 0

end FiniteDeck
end Shufflemath
