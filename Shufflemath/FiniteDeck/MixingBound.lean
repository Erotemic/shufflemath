module

public import Shufflemath.FiniteDeck.MultiExchange
public import Shufflemath.FiniteDeck.PositionAction
public import Shufflemath.GSR
public import Shufflemath.TotalVariation
public import Shufflemath.Finite
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open Classical

variable {N : Nat}

/-!
## The unrestricted uniform position-swap kernel and its adjacent-deck contraction bound

M8a-core of the arbitrary-finite-deck campaign: the deck-level **uniform
position-transposition kernel** — from a deck, pick an ordered pair `(a, b)`
uniformly from `Fin N × Fin N` (`N^2` pairs, the `a = b` pairs being no-ops) and
apply the position transposition `{a, b}` to the current deck — its
uniform-deck stationarity, and the **first-step contraction bound**: two decks
differing by one position transposition ("adjacent decks") are at TV at most
`1 - 4 / N^2` after one step, via the two-sided coupling
`z ↦ (act z d, act (φ z) e)` where `φ` swaps `(u,v)` with `(u,u)` and `(v,u)`
with `(v,v)`, fixing every other ordered pair.

The full run-t induction (`TV ≤ (1 - 4/N^2)^t`, strong induction to
`(N-1) * rho^t` for arbitrary starts, and the mixture extension to arbitrary
initial laws) is the documented follow-up; see `docs/lean_plan.md`.
-/

/-- **The unrestricted uniform position-swap kernel**: from a deck `d`, pick an
    ordered pair `(a, b) ∈ Fin N × Fin N` uniformly and return the deck with the
    cards at positions `a` and `b` exchanged. -/
noncomputable def positionSwapKernel (hN : 0 < N) : FiniteKernel (Deck N) (Deck N) := by
  letI : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
  exact permutationActionKernel ((GSR.uniformDist (Fin N × Fin N)).map
    (fun ab => transposition ab.1 ab.2))

/-- The kernel at `d` is the pushforward of the uniform pair law. -/
theorem positionSwapKernel_eq (hN : 0 < N) [Nonempty (Fin N × Fin N)] (d : Deck N) :
    positionSwapKernel hN d =
      (GSR.uniformDist (Fin N × Fin N)).map (fun ab => (transposition ab.1 ab.2).trans d) := by
  haveI : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
  unfold positionSwapKernel
  rw [permutationActionKernel, Convexity.StdSimplex.map_map]

/-! ### Generic-N reindexing helpers (pattern from `TerminalResetLower`) -/

/-- Reindexing helper: the uniform reindex of the weights around a fixed deck `y`
    runs over a bijection of the deck type, so the sum is the whole mass. -/
theorem reindexWeights_gen (y : Deck N) (noise : Dist (Deck N)) :
    (∑ j : Deck N, noise.weights (y.trans j.symm)) = 1 := by
  let e : Deck N ≃ Deck N := {
    toFun := fun j => y.trans j.symm
    invFun := fun k => (y.symm.trans k).symm
    left_inv := by
      intro j
      change (y.symm.trans (y.trans j.symm)).symm = j
      rw [← Equiv.trans_assoc]
      rw [Equiv.symm_trans_self, Equiv.refl_trans, Equiv.symm_symm]
    right_inv := by
      intro k
      change y.trans ((y.symm.trans k).symm).symm = k
      rw [Equiv.symm_symm]
      rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans] }
  have h : (∑ j : Deck N, noise.weights (y.trans j.symm)) = ∑ z : Deck N, noise.weights z :=
    Equiv.sum_comp e (fun j => noise.weights j)
  rw [h]
  exact (Dist.sum_mass noise : (∑ x, noise.weights x) = 1)

/-- Kernel-averaging height: the fiber of a single deterministic deck under
    `noise.map (·.trans j)` is exactly the singleton `{y.trans j.symm}`. -/
theorem mass_map_trans_single_gen (y j : Deck N) (noise : Dist (Deck N)) :
    Dist.mass (noise.map (fun p => p.trans j)) y = noise.weights (y.trans j.symm) := by
  rw [Dist.map_mass_eq_univ_fiber]
  rw [Finset.sum_eq_single (y.trans j.symm)]
  · have hc : (y.trans j.symm).trans j = y := by
      rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
    simp [hc]
    rfl
  · intro x _ hxne
    have hnc : ¬ (x.trans j = y) := by
      intro hx
      have hxeq : x = y.trans j.symm := by
        have h1 := congrArg (Equiv.trans · j.symm) hx
        rw [Equiv.trans_assoc] at h1
        rw [Equiv.self_trans_symm, Equiv.trans_refl] at h1
        exact h1
      exact hxne hxeq
    rw [ite_eq_right hnc]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Uniform decks are stationary** under any `permutationActionKernel`. -/
theorem stationary_permutationActionKernel (noise : Dist (Deck N)) :
    FiniteKernel.apply (GSR.uniformDist (Deck N)) (permutationActionKernel noise) =
      GSR.uniformDist (Deck N) := by
  classical
  ext y
  change Dist.mass (FiniteKernel.apply (GSR.uniformDist (Deck N)) (permutationActionKernel noise)) y =
    Dist.mass (GSR.uniformDist (Deck N)) y
  simp only [FiniteKernel.apply_mass, GSR.mass_uniformDist]
  rw [← Finset.mul_sum]
  simp only [permutationActionKernel]
  have h1 : (∑ j : Deck N, Dist.mass (noise.map (fun p => p.trans j)) y) =
      ∑ j : Deck N, noise.weights (y.trans j.symm) :=
    Finset.sum_congr rfl (fun j _ => mass_map_trans_single_gen y j noise)
  rw [h1, reindexWeights_gen]
  rw [mul_one]

/-- **Uniform decks are stationary** under the position-swap kernel. -/
theorem positionSwapKernel_stationary (hN : 0 < N) :
    FiniteKernel.apply (GSR.uniformDist (Deck N)) (positionSwapKernel hN) =
      GSR.uniformDist (Deck N) := by
  haveI : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
  unfold positionSwapKernel
  apply stationary_permutationActionKernel _

/-! ### Helper lemmas -/

theorem cardTransposition_comm (a b x : Fin N) :
    cardTransposition a b x = cardTransposition b a x := by
  by_cases hab : a = b
  · subst hab
    simp [cardTransposition]
  · by_cases ha : x = a
    · subst ha
      simp [cardTransposition, hab]
    · by_cases hb : x = b
      · subst hb
        simp [cardTransposition, hab]
      · simp [cardTransposition, ha, hb]

theorem cardTransposition_self (u x : Fin N) : cardTransposition u u x = x := by
  by_cases hx : x = u
  · subst hx
    simp [cardTransposition]
  · simp [cardTransposition, hx]

theorem transposition_self (u : Fin N) : transposition u u = Equiv.refl (Fin N) := by
  ext x
  rw [transposition_apply]
  simp [cardTransposition_self]

theorem transposition_comm (a b : Fin N) : transposition a b = transposition b a := by
  ext x
  rw [transposition_apply, transposition_apply, cardTransposition_comm]

theorem transposition_involution_deck (a b : Fin N) (d : Deck N) :
    (transposition a b).trans ((transposition a b).trans d) = d := by
  ext i
  simp only [Equiv.trans_apply]
  rw [transposition_apply, transposition_apply]
  simp only [cardTransposition_involution]

theorem deck_precomp_bijective (p : Deck N) :
    Function.Bijective (fun d : Deck N => p.trans d) := by
  constructor
  · intro x y hxy
    dsimp only at hxy
    have h1 := congrArg (Equiv.trans p.symm) hxy
    simp only [Equiv.symm_trans_self, Equiv.refl_trans, ← Equiv.trans_assoc] at h1
    exact h1
  · intro y
    refine ⟨p.symm.trans y, ?_⟩
    change (p.trans (p.symm.trans y)) = y
    rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

/-! ### The phi-coupling -/

/-- The **φ-coupling** on the ordered-pair space: the involution swapping
    `(u,v)` with `(u,u)` and `(v,u)` with `(v,v)`, fixing every other pair. -/
def phiSwap (u v : Fin N) (z : Fin N × Fin N) : Fin N × Fin N :=
  if z = (u, v) then (u, u)
  else if z = (u, u) then (u, v)
  else if z = (v, u) then (v, v)
  else if z = (v, v) then (v, u)
  else z

theorem phiSwap_fixed_outside (u v : Fin N) (z : Fin N × Fin N)
    (h1 : z ≠ (u, v)) (h2 : z ≠ (u, u)) (h3 : z ≠ (v, u)) (h4 : z ≠ (v, v)) :
    phiSwap u v z = z := by
  unfold phiSwap
  simp [h1, h2, h3, h4]

theorem phiSwap_1 (u v : Fin N) : phiSwap u v (u, v) = (u, u) := by
  simp [phiSwap]

theorem phiSwap_2 (u v : Fin N) (huv : u ≠ v) : phiSwap u v (u, u) = (u, v) := by
  have h1 : (u, u) ≠ (u, v) := fun h => by
    simp only [Prod.ext_iff] at h
    exact huv h.2
  unfold phiSwap
  rw [if_neg h1, if_pos rfl]

theorem phiSwap_3 (u v : Fin N) (huv : u ≠ v) : phiSwap u v (v, u) = (v, v) := by
  have h1 : (v, u) ≠ (u, v) := fun h => by
    simp only [Prod.ext_iff] at h
    exact huv h.2
  have h2 : (v, u) ≠ (u, u) := fun h => by
    simp only [Prod.ext_iff] at h
    exact huv h.1.symm
  unfold phiSwap
  rw [if_neg h1, if_neg h2, if_pos rfl]

theorem phiSwap_4 (u v : Fin N) (huv : u ≠ v) : phiSwap u v (v, v) = (v, u) := by
  have h1 : (v, v) ≠ (u, v) := fun h => by
    simp only [Prod.ext_iff] at h
    exact huv h.1.symm
  have h2 : (v, v) ≠ (u, u) := fun h => by
    simp only [Prod.ext_iff] at h
    exact huv h.1.symm
  have h3 : (v, v) ≠ (v, u) := fun h => by
    simp only [Prod.ext_iff] at h
    exact huv h.2.symm
  unfold phiSwap
  rw [if_neg h1, if_neg h2, if_neg h3, if_pos rfl]

theorem phiSwap_involutive (u v : Fin N) (huv : u ≠ v) (z : Fin N × Fin N) :
    phiSwap u v (phiSwap u v z) = z := by
  by_cases h1 : z = (u, v)
  · subst h1
    rw [phiSwap_1, phiSwap_2 u v huv]
  · by_cases h2 : z = (u, u)
    · subst h2
      rw [phiSwap_2 u v huv, phiSwap_1]
    · by_cases h3 : z = (v, u)
      · subst h3
        rw [phiSwap_3 u v huv, phiSwap_4 u v huv]
      · by_cases h4 : z = (v, v)
        · subst h4
          rw [phiSwap_4 u v huv, phiSwap_3 u v huv]
        · rw [phiSwap_fixed_outside u v z h1 h2 h3 h4]
          exact phiSwap_fixed_outside u v z h1 h2 h3 h4

noncomputable def phiEquiv (u v : Fin N) (huv : u ≠ v) : (Fin N × Fin N) ≃ (Fin N × Fin N) := by
  have hbij : Function.Bijective (phiSwap u v) := by
    constructor
    · intro a b hab
      have h_a := phiSwap_involutive u v huv a
      have h_b := phiSwap_involutive u v huv b
      have h1 : (phiSwap u v) (phiSwap u v a) = (phiSwap u v) (phiSwap u v b) := by rw [hab]
      rw [h_a, h_b] at h1
      exact h1
    · intro y
      exact ⟨phiSwap u v y, phiSwap_involutive u v huv y⟩
  exact Equiv.ofBijective (phiSwap u v) hbij

/-- **Pushing uniform through a bijection of the source.**
    `(uniformDist Y).map (f ∘ φ) = (uniformDist Y).map f` for a bijection `φ`. -/
theorem uniformDist_map_bijection_comp {Y Z : Type*} [Fintype Y] [Nonempty Y]
    (φ : Y ≃ Y) (f : Y → Z) :
    (GSR.uniformDist Y).map (fun y => f (φ y)) = (GSR.uniformDist Y).map f := by
  rw [← Convexity.StdSimplex.map_map]
  rw [GSR.map_bijective_uniformDist φ]

/-- The four ordered pairs where the coupling can agree. -/
noncomputable def fourthSet (u v : Fin N) : Finset (Fin N × Fin N) :=
  insert (u, v) (insert (u, u) (insert (v, u) ({(v, v)})))

theorem fourthSet_card (u v : Fin N) (huv : u ≠ v) : (fourthSet u v).card = 4 := by
  have h3 : (u, v) ≠ (u, u) := fun h => by
    simp only [Prod.ext_iff] at h
    exact huv h.2.symm
  have h4 : (u, v) ≠ (v, u) := fun h => by
    simp only [Prod.ext_iff] at h
    exact huv h.1
  have h5 : (u, v) ≠ (v, v) := fun h => by
    simp only [Prod.ext_iff] at h
    exact huv h.1
  have h6 : (u, u) ≠ (v, u) := fun h => by
    simp only [Prod.ext_iff] at h
    exact huv h.1
  have h7 : (u, u) ≠ (v, v) := fun h => by
    simp only [Prod.ext_iff] at h
    exact huv h.1
  have h8 : (v, u) ≠ (v, v) := fun h => by
    simp only [Prod.ext_iff] at h
    exact huv h.2
  rw [fourthSet, Finset.card_insert_of_notMem (show (u, v) ∉
      (insert (u, u) (insert (v, u) ({(v, v)}))) from by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      intro h
      rcases h with h1 | h2 | h3
      · exact h3 h1
      · exact h4 h2
      · exact h5 h3)]
  rw [Finset.card_insert_of_notMem (show (u, u) ∉ (insert (v, u) ({(v, v)})) from by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      intro h
      rcases h with h1 | h2
      · exact h6 h1
      · exact h7 h2)]
  rw [Finset.card_insert_of_notMem (show (v, u) ∉ ({(v, v)} : Finset (Fin N × Fin N)) from by
      simp only [Finset.mem_singleton]
      intro h
      exact h8 h)]
  rw [Finset.card_singleton]

/-- **The boundary deck is not the initial deck.** -/
theorem transposition_neq_refl (u v : Fin N) (huv : u ≠ v) : transposition u v ≠ Equiv.refl (Fin N) := by
  intro h
  have h2 : (transposition u v) u = u := by
    rw [h]
    rfl
  rw [transposition_apply] at h2
  simp [cardTransposition] at h2
  exact huv h2.symm

/-- **The boundary deck is not the initial deck.** -/
theorem transposition_mul_deck_ne (u v : Fin N) (huv : u ≠ v) (d : Deck N) :
    (transposition u v).trans d ≠ d := by
  intro h
  have h2 : (transposition u v) = Equiv.refl (Fin N) := by
    ext i
    have h4 := congrArg (fun dd => dd i) h
    rw [Equiv.trans_apply] at h4
    have hinj := d.injective h4
    simp [hinj]
  exact transposition_neq_refl u v huv h2

/-- **The φ-coupling mismatch characterization.** With `e = (transposition u v).trans d`,
    the two coupled maps agree on exactly the four-element set. -/
theorem act_map_eq_act_phiSwap (u v : Fin N) (huv : u ≠ v) (d e : Deck N)
    (he : e = (transposition u v).trans d) (z : Fin N × Fin N) :
    ((transposition z.1 z.2).trans d = (transposition (phiSwap u v z).1 (phiSwap u v z).2).trans e)
      ↔ z ∈ fourthSet u v := by
  constructor
  · -- mp: maps agree → z ∈ 4set
    intro hz
    by_cases h1 : z = (u, v)
    · subst h1
      simp [fourthSet]
    · by_cases h2 : z = (u, u)
      · subst h2
        simp [fourthSet]
      · by_cases h3 : z = (v, u)
        · subst h3
          simp [fourthSet]
        · by_cases h4 : z = (v, v)
          · subst h4
            simp [fourthSet]
          · -- z ∉ 4set: phiSwap fixes z — maps disagree via deck_precomp injectivity
            have hphi : phiSwap u v z = z := phiSwap_fixed_outside u v z h1 h2 h3 h4
            rw [hphi] at hz
            -- hz : (transposition z.1 z.2).trans d = (transposition z.1 z.2).trans e
            have hinj := deck_precomp_bijective (transposition z.1 z.2)
            have hde : d = e := by exact hinj.injective hz
            have hcon : (transposition u v).trans d = d := he.symm.trans hde.symm
            exact False.elim (transposition_mul_deck_ne u v huv d hcon)
  · -- mpr: z ∈ 4set → maps agree
    intro hz
    simp only [fourthSet, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz | hz
    · -- z = (u, v)
      subst hz
      rw [phiSwap_1, Prod.fst, Prod.snd, transposition_self, Equiv.refl_trans]
      exact he.symm
    · -- z = (u, u)
      subst hz
      rw [phiSwap_2 u v huv, Prod.fst, Prod.snd, transposition_self, Equiv.refl_trans, he]
      exact (transposition_involution_deck u v d).symm
    · -- z = (v, u)
      subst hz
      rw [phiSwap_3 u v huv, Prod.fst, Prod.snd, transposition_comm, transposition_self, Equiv.refl_trans]
      exact he.symm
    · -- z = (v, v)
      subst hz
      rw [phiSwap_4 u v huv, Prod.fst, Prod.snd, transposition_self, Equiv.refl_trans, transposition_comm, he]
      exact (transposition_involution_deck u v d).symm

/-- **The first-step contraction bound.** Two adjacent decks — differing by one
    position transposition — are at TV at most `1 - 4 / N^2` after one step of the
    uniform position-swap kernel. -/
theorem positionSwapKernel_tv_first_step (hN : 0 < N) (u v : Fin N) (huv : u ≠ v)
    (d e : Deck N) (he : e = (transposition u v).trans d) :
    Dist.tv (positionSwapKernel hN d) (positionSwapKernel hN e) ≤ 1 - 4 / N ^ 2 := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push_neg at hlt
    interval_cases N <;> first
      | exact absurd hN (by omega)
      | (have hu : u = v := by ext i; interval_cases i <;> rfl; exact absurd hu huv)
  haveI : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
  have hkernel_e : positionSwapKernel hN e =
      (GSR.uniformDist (Fin N × Fin N)).map
        (fun ab => (transposition (phiSwap u v ab).1 (phiSwap u v ab).2).trans e) := by
    rw [positionSwapKernel_eq hN e]
    exact (uniformDist_map_bijection_comp (phiEquiv u v huv) _).symm
  have hkernel_d : positionSwapKernel hN d =
      (GSR.uniformDist (Fin N × Fin N)).map (fun ab => (transposition ab.1 ab.2).trans d) :=
    positionSwapKernel_eq hN d
  rw [hkernel_d, hkernel_e]
  have hmass : ∀ w : Fin N × Fin N, Dist.mass (GSR.uniformDist (Fin N × Fin N)) w =
      ((N * N : Nat) : Rat)⁻¹ := fun w => by
    rw [GSR.mass_uniformDist]
    congr 1
    simp [Fintype.card_prod, Fintype.card_fin]
  have hmis_set : (Finset.univ.filter (fun w : Fin N × Fin N =>
      ¬((transposition w.1 w.2).trans d = (transposition (phiSwap u v w).1 (phiSwap u v w).2).trans e)))
      = Finset.univ \ fourthSet u v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, and_true, Finset.mem_sdiff]
    by_cases hw : (transposition w.1 w.2).trans d = (transposition (phiSwap u v w).1 (phiSwap u v w).2).trans e
    · have h4 : w ∈ fourthSet u v := (act_map_eq_act_phiSwap u v huv d e he w).mp hw
      simp [hw, h4]
    · have h4 : ¬ (w ∈ fourthSet u v) := fun hmem => hw ((act_map_eq_act_phiSwap u v huv d e he w).mpr hmem)
      simp [hw, h4]
  have hcard_univ : (Finset.univ : Finset (Fin N × Fin N)).card = N * N := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hcard_mismatch : (Finset.univ \ fourthSet u v).card = N * N - 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_univ, fourthSet_card u v huv]
  have hsub : (4 : Nat) ≤ N * N := by
    nlinarith [hN2]
  have hsum : (Finset.univ : Finset (Fin N × Fin N)).sum
      (fun w => (if (transposition w.1 w.2).trans d = (transposition (phiSwap u v w).1 (phiSwap u v w).2).trans e
        then (0 : Rat) else Dist.mass (GSR.uniformDist (Fin N × Fin N)) w)) =
      ((N * N - 4 : Nat) : Rat) * ((N * N : Nat) : Rat)⁻¹ := by
    simp only [hmass]
    have hflipped : (Finset.univ : Finset (Fin N × Fin N)).sum
        (fun w => (if (transposition w.1 w.2).trans d = (transposition (phiSwap u v w).1 (phiSwap u v w).2).trans e
          then (0 : Rat) else ((N * N : Nat) : Rat)⁻¹)) =
        (Finset.univ : Finset (Fin N × Fin N)).sum
          (fun w => (if ¬((transposition w.1 w.2).trans d = (transposition (phiSwap u v w).1 (phiSwap u v w).2).trans e)
            then ((N * N : Nat) : Rat)⁻¹ else (0 : Rat))) := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : (transposition w.1 w.2).trans d = (transposition (phiSwap u v w).1 (phiSwap u v w).2).trans e
      · simp [hw]
      · simp [hw]
    rw [hflipped, ← Finset.sum_filter, hmis_set, Finset.sum_const, nsmul_eq_mul, hcard_mismatch]
  have hbound := Dist.tv_maps_le_mismatch (GSR.uniformDist (Fin N × Fin N))
    (fun ab => (transposition ab.1 ab.2).trans d)
    (fun ab => (transposition (phiSwap u v ab).1 (phiSwap u v ab).2).trans e)
  have hFinal : ((N * N - 4 : Nat) : Rat) * ((N * N : Nat) : Rat)⁻¹ ≤ 1 - 4 / N ^ 2 := by
    have hNN : (N * N : Rat) ≠ 0 := by positivity
    have hpos : (N : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub' : (4 : Nat) ≤ N * N := hsub
    rw [Nat.cast_sub hsub', Nat.cast_mul]
    field_simp [hNN, hpos]
    exact le_refl _
  refine hbound.trans (by rw [hsum]; exact hFinal)

end FiniteDeck
end Shufflemath
