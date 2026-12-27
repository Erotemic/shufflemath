module

public import Earlier.FiniteDeck.MultiExchange
public import Earlier.FiniteDeck.PositionAction
public import Earlier.GSR
public import Earlier.TotalVariation
public import Earlier.Finite
public import Earlier.Markov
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

The full run-t induction is landed (`positionSwapKernel_run_tv_le` for adjacent
decks, `positionSwapKernel_run_tv_le_arbitrary` for arbitrary starts). The
mixture extension to arbitrary initial laws is landed as well
(`positionSwapKernel_tv_run_uniform` / `positionSwapKernel_tv_run_uniform_of_law`
— the mixing bounds toward the uniform law). See `docs/lean_plan.md`.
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


/-! ### The run-t contraction bound (F2)

The one-step contraction bound above (`positionSwapKernel_tv_first_step`) is the
`t = 1` case of the strong t-step contraction: two adjacent decks stay at TV at
most `(1 - 4 / N^2)^t` after `t` folds of the position-swap kernel. The induction
matches the t = 0/1 pattern of the first-step proof: a `run` after a coupled
first noise identifies as a shared uniform law over per-pair run laws
(`positionSwapKernel_run_map_mixture`), the per-pair continuation TV is bounded
by the t-step IH on the complement of the mismatch set, and the four mismatched
pairs contribute zero. -/

/-- **Adjacency under precomposition**: precomposing a transposition with a deck
bijection is a transposition of the preimages. -/
theorem transposition_transposition_precompose (tz : Fin N ≃ Fin N) (u v : Fin N)
    (huv : u ≠ v) (d : Deck N) :
    tz.trans ((transposition u v).trans d) =
      (transposition (tz.symm u) (tz.symm v)).trans (tz.trans d) := by
  have hvu : v ≠ u := fun h => huv h.symm
  ext x
  simp only [Equiv.trans_apply, transposition_apply, cardTransposition]
  by_cases hux : x = tz.symm u
  · subst hux
    simp [Equiv.apply_symm_apply, cardTransposition, hvu, huv]
  · by_cases hvx : x = tz.symm v
    · subst hvx
      simp [Equiv.apply_symm_apply, cardTransposition, hvu, huv]
    · have h1 : tz x ≠ u := by
        intro h
        have hx : x = tz.symm u := by
          have hh := congrArg tz.symm h
          rw [Equiv.symm_apply_apply] at hh
          exact hh
        exact hux hx
      have h2 : tz x ≠ v := by
        intro h
        have hx : x = tz.symm v := by
          have hh := congrArg tz.symm h
          rw [Equiv.symm_apply_apply] at hh
          exact hh
        exact hvx hx
      simp [cardTransposition, h1, h2, hux, hvx]

/-- **Run after a uniform pushforward**: running the position-swap kernel `t` times
from a uniform-over-pairs deck is the shared uniform law over the per-pair run
laws. The kernel-level content of the first-step coupling. -/
theorem positionSwapKernel_run_map_mixture (hN : 0 < N) {X : Type*} [Fintype X] [Nonempty X]
    (f : X → Deck N) (t : Nat) :
    FiniteKernel.run (positionSwapKernel hN) t ((GSR.uniformDist X).map f) =
      FiniteKernel.apply (GSR.uniformDist X)
        (fun z => FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass (f z))) := by
  rw [FiniteKernel.run_compPow, GSR.apply_map_kernel]
  have h : (fun z => (FiniteKernel.compPow (positionSwapKernel hN) t) (f z)) =
      fun z => FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass (f z)) := by
    funext z
    rw [FiniteKernel.run_compPow, FiniteKernel.apply_pointMass]
  exact congrArg (fun K => FiniteKernel.apply (GSR.uniformDist X) K) h

/-- **The t-step run-t contraction bound** (F2): two adjacent decks — differing by
one position transposition — are at TV at most `(1 - 4 / N^2)^t` after `t` folds
of the uniform position-swap kernel, with a point-mass start. -/
theorem positionSwapKernel_run_tv_le (hN : 0 < N) :
    ∀ (t : Nat) (d e : Deck N) (u v : Fin N) (huv : u ≠ v)
      (he : e = (transposition u v).trans d),
      Dist.tv (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d))
        (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass e)) ≤
      (1 - 4 / (N : Rat) ^ 2) ^ t := by
  haveI : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
  intro t
  induction t with
  | zero =>
    intro d e u v huv he
    show Dist.tv (Dist.pointMass d) (Dist.pointMass e) ≤ (1 - 4 / N ^ 2) ^ 0
    rw [pow_zero]
    exact Dist.tv_le_one _ _
  | succ t ih =>
    intro d e u v huv he
    show Dist.tv (FiniteKernel.run (positionSwapKernel hN) t
        (FiniteKernel.apply (Dist.pointMass d) (positionSwapKernel hN)))
        (FiniteKernel.run (positionSwapKernel hN) t
        (FiniteKernel.apply (Dist.pointMass e) (positionSwapKernel hN))) ≤
      (1 - 4 / (N : Rat) ^ 2) ^ (Nat.succ t)
    rw [FiniteKernel.apply_pointMass, FiniteKernel.apply_pointMass]
    rw [positionSwapKernel_eq hN d, positionSwapKernel_eq hN e]
    have he2 : (GSR.uniformDist (Fin N × Fin N)).map
        (fun ab => (transposition ab.1 ab.2).trans e) =
        (GSR.uniformDist (Fin N × Fin N)).map
        (fun ab => (transposition (phiSwap u v ab).1 (phiSwap u v ab).2).trans e) :=
      (uniformDist_map_bijection_comp (phiEquiv u v huv) _).symm
    rw [he2]
    rw [FiniteKernel.run_compPow]
    rw [FiniteKernel.run_compPow]
    rw [GSR.apply_map_kernel]
    rw [GSR.apply_map_kernel]
    have hk1 : (fun z : Fin N × Fin N => (FiniteKernel.compPow (positionSwapKernel hN) t) ((transposition z.1 z.2).trans d)) =
        fun z : Fin N × Fin N => FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass ((transposition z.1 z.2).trans d)) := by
      funext z
      rw [FiniteKernel.run_compPow, FiniteKernel.apply_pointMass]
    have hk2 : (fun z : Fin N × Fin N => (FiniteKernel.compPow (positionSwapKernel hN) t) ((transposition (phiSwap u v z).1 (phiSwap u v z).2).trans e)) =
        fun z : Fin N × Fin N => FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass ((transposition (phiSwap u v z).1 (phiSwap u v z).2).trans e)) := by
      funext z
      rw [FiniteKernel.run_compPow, FiniteKernel.apply_pointMass]
    have e1 := congrArg (fun K => FiniteKernel.apply (GSR.uniformDist (Fin N × Fin N)) K) hk1
    have e2 := congrArg (fun K => FiniteKernel.apply (GSR.uniformDist (Fin N × Fin N)) K) hk2
    rw [e1, e2]
    have hpm := Dist.pairedMixtureTV (GSR.uniformDist (Fin N × Fin N))
      (fun z : Fin N × Fin N => FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass ((transposition z.1 z.2).trans d)))
      (fun z : Fin N × Fin N => FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass ((transposition (phiSwap u v z).1 (phiSwap u v z).2).trans e)))
    refine hpm.trans ?_
    have hmass : ∀ w : Fin N × Fin N, Dist.mass (GSR.uniformDist (Fin N × Fin N)) w =
        ((N * N : Nat) : Rat)⁻¹ := fun w => by
      rw [GSR.mass_uniformDist]
      congr 1
      simp [Fintype.card_prod, Fintype.card_fin]
    have hterm : ∀ z : Fin N × Fin N,
        Dist.mass (GSR.uniformDist (Fin N × Fin N)) z *
          Dist.tv (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass ((transposition z.1 z.2).trans d)))
            (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass ((transposition (phiSwap u v z).1 (phiSwap u v z).2).trans e))) ≤
        Dist.mass (GSR.uniformDist (Fin N × Fin N)) z *
          (if z ∈ fourthSet u v then (0 : Rat) else (1 - 4 / (N : Rat) ^ 2) ^ t) := by
      intro z
      by_cases hz : z ∈ fourthSet u v
      · rw [if_pos hz]
        have heq : (transposition z.1 z.2).trans d =
            (transposition (phiSwap u v z).1 (phiSwap u v z).2).trans e :=
          (act_map_eq_act_phiSwap u v huv d e he z).mpr hz
        rw [heq]
        simp [Dist.tv_self]
      · rw [if_neg hz]
        have hz4set : z ≠ (u, v) ∧ z ≠ (u, u) ∧ z ≠ (v, u) ∧ z ≠ (v, v) := by
          simp only [fourthSet, Finset.mem_insert, Finset.mem_singleton] at hz
          push_neg at hz
          exact hz
        have hphi : phiSwap u v z = z := phiSwap_fixed_outside u v z
          hz4set.1 hz4set.2.1 hz4set.2.2.1 hz4set.2.2.2
        have hφ : (transposition (phiSwap u v z).1 (phiSwap u v z).2).trans e =
            (transposition z.1 z.2).trans e := by
          rw [hphi]
        rw [hφ]
        have hadj : (transposition z.1 z.2).trans e =
            (transposition ((transposition z.1 z.2).symm u) ((transposition z.1 z.2).symm v)).trans
              ((transposition z.1 z.2).trans d) := by
          have h := transposition_transposition_precompose (transposition z.1 z.2) u v huv d
          rw [← he] at h
          exact h
        have hdisj : (transposition z.1 z.2).symm u ≠ (transposition z.1 z.2).symm v := by
          intro h
          exact huv ((transposition z.1 z.2).symm.injective h)
        have ihtv := ih ((transposition z.1 z.2).trans d) ((transposition z.1 z.2).trans e)
          ((transposition z.1 z.2).symm u) ((transposition z.1 z.2).symm v) hdisj hadj
        apply mul_le_mul_of_nonneg_left ihtv
        exact Dist.mass_nonneg _ _
    calc (∑ z : Fin N × Fin N, Dist.mass (GSR.uniformDist (Fin N × Fin N)) z *
          Dist.tv (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass ((transposition z.1 z.2).trans d)))
            (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass ((transposition (phiSwap u v z).1 (phiSwap u v z).2).trans e))))
        ≤ ∑ z : Fin N × Fin N, Dist.mass (GSR.uniformDist (Fin N × Fin N)) z *
            (if z ∈ fourthSet u v then (0 : Rat) else (1 - 4 / (N : Rat) ^ 2) ^ t) :=
        Finset.sum_le_sum fun z _ => hterm z
      _ = ((N * N - 4 : Nat) : Rat) * ((N * N : Nat) : Rat)⁻¹ * (1 - 4 / (N : Rat) ^ 2) ^ t := by
        simp only [hmass]
        have hflipped : (Finset.univ : Finset (Fin N × Fin N)).sum
            (fun z => ((N * N : Nat) : Rat)⁻¹ * (if z ∈ fourthSet u v then (0 : Rat)
              else (1 - 4 / (N : Rat) ^ 2) ^ t)) =
            (Finset.univ : Finset (Fin N × Fin N)).sum
              (fun z => ((N * N : Nat) : Rat)⁻¹ * (if ¬ z ∈ fourthSet u v then (1 - 4 / (N : Rat) ^ 2) ^ t else (0 : Rat))) := by
          apply Finset.sum_congr rfl
          intro z _
          by_cases hz : z ∈ fourthSet u v
          · simp [hz]
          · simp [hz]
        rw [hflipped, ← Finset.mul_sum]
        have hcard_set : (Finset.univ.filter (fun z : Fin N × Fin N => ¬ z ∈ fourthSet u v)) = Finset.univ \ fourthSet u v := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff]
        have hcard : ((Finset.univ : Finset (Fin N × Fin N)).filter (fun z => ¬ z ∈ fourthSet u v)).card = N * N - 4 := by
          rw [hcard_set, Finset.card_sdiff_of_subset (Finset.subset_univ _), fourthSet_card u v huv]
          simp [Fintype.card_prod, Fintype.card_fin]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
        ring
      _ ≤ (1 - 4 / (N : Rat) ^ 2) ^ (Nat.succ t) := by
        have hN2 : 2 ≤ N := by
          by_contra hlt
          push_neg at hlt
          interval_cases N <;> first
            | exact absurd hN (by omega)
            | (have hu : u = v := by ext i; interval_cases i <;> rfl; exact absurd hu huv)
        have hNN : (N * N : Rat) ≠ 0 := by positivity
        have hpos : (N : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub : (4 : Nat) ≤ N * N := by nlinarith [hN2]
        have hstep : ((N * N - 4 : Nat) : Rat) * ((N * N : Nat) : Rat)⁻¹ = 1 - 4 / (N : Rat) ^ 2 := by
          rw [Nat.cast_sub hsub, Nat.cast_mul]
          field_simp [hNN, hpos]
          ring
        rw [hstep]
        have e1 : (1 - 4 / (N : Rat) ^ 2) ^ (Nat.succ t) = (1 - 4 / (N : Rat) ^ 2) ^ t * (1 - 4 / (N : Rat) ^ 2) := pow_succ _ _
        rw [e1]
        exact le_of_eq (mul_comm _ _)

/-! ### Arbitrary-start run-t contraction bound (F2-arbitrary)

The `(N - 1) * rho^t` follow-up of the M8a arc: two arbitrary decks `d` and `e` —
not necessarily adjacent — are at TV at most `(N - 1) * rho^t` after `t` folds of the
uniform position-swap kernel, with a point-mass start. The proof builds a
transposition chain

  `d = d₀, d₁ = τ₁.trans d₀, ..., dₘ = e`

connecting the two starts (`τ₁, ..., τₘ` position transpositions with
`prod = d.symm * e`, the permutation taking `d` to `e`), applies the per-step
adjacency bound along the chain, and sums. The chain comes from
`perm_is_product_of_transpositions` — any permutation of `Fin N` is a product of
`support.card - 1` position transpositions (a nontrivial permutation moves at least
two positions, so `support.card - 1 ≤ N - 1`) — via the chain identity
`applyChain τs d = (τs.prod).trans d`.
-/

/-- The deck obtained from `d` by applying the chain of transpositions `τs`, one
    transposition at a time, each act applied on top of the previous deck (the
    leftmost transposition is applied first). -/
def applyChain (τs : List (Deck N)) (d : Deck N) : Deck N :=
  τs.foldl (fun acc τ => τ.trans acc) d

/-- **The chain identity**: applying a chain of transpositions to a deck is the
    same as applying the chain's product to the deck's positions. -/
theorem applyChain_prod (τs : List (Deck N)) (d : Deck N) :
    applyChain τs d = τs.prod.trans d := by
  induction τs generalizing d with
  | nil => rfl
  | cons τ τs ih =>
    have hid : applyChain (τ :: τs) d = applyChain τs (τ.trans d) := rfl
    rw [hid, ih, List.prod_cons, perm_mul_eq_trans_flip, Equiv.trans_assoc]

/-- The one-step support-decrease: swapping `x ↔ π x` for a nonfixed `x` removes
    the nonfixed point `x` and can only shrink the support. -/
theorem card_swap_mul_support_lt (π : Equiv.Perm (Fin N)) (x : Fin N) (hx : π x ≠ x) :
    Finset.card ((Equiv.swap x (π x)) * π).supportFinset < Finset.card π.supportFinset := by
  have hfx : (Equiv.swap x (π x) * π) x = x := by
    rw [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right]
  have hx_mem : x ∈ π.supportFinset := Equiv.Perm.mem_support.mpr hx
  have hsub : (Equiv.swap x (π x) * π).supportFinset ⊆ π.supportFinset.erase x := by
    intro z hz
    rw [Equiv.Perm.mem_support] at hz
    rw [Finset.mem_erase]
    have hx_ne_z : z ≠ x := by
      intro h
      subst h
      rw [hfx] at hz
      exact hz rfl
    refine ⟨hx_ne_z, ?_⟩
    rw [Equiv.Perm.mem_support]
    intro hz2
    have hz_tau : (Equiv.swap x (π x) * π) z = Equiv.swap x (π x) (π z) := rfl
    rw [hz_tau, hz2] at hz
    by_cases hz_eq : z = π x
    · subst hz_eq
      have h : π (π x) = π x := hz2
      have := π.injective h
      exact hx this
    · rw [Equiv.swap_apply_of_ne_of_ne hx_ne_z hz_eq] at hz
      exact hz rfl
  have hcard : Finset.card ((Equiv.swap x (π x) * π).supportFinset) ≤ Finset.card (π.supportFinset.erase x) :=
    Finset.card_le_card hsub
  have hcard_erase : Finset.card (π.supportFinset.erase x) = Finset.card π.supportFinset - 1 :=
    Finset.card_erase_of_mem hx_mem
  rw [hcard_erase] at hcard
  have hx_pos : 0 < Finset.card π.supportFinset := Finset.card_pos.mpr ⟨x, hx_mem⟩
  omega

/-- **A nontrivial permutation has support card at least 2.** A permutation moving
    exactly one point is impossible: injectivity would force the moved point to
    equal its image. -/
theorem support_card_ge_two_of_nontrivial (π : Equiv.Perm (Fin N)) (hπ : π ≠ 1) :
    2 ≤ Finset.card π.supportFinset := by
  have hne : π.supportFinset ≠ ∅ := by
    intro h
    apply hπ
    rw [← Equiv.Perm.support_eq_empty_iff]
    exact h
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  rw [Equiv.Perm.mem_support] at hx
  have h2 : π (π x) ≠ π x := by
    intro h
    have := π.injective h
    exact hx this
  have hx' : π x ∈ π.supportFinset := Equiv.Perm.mem_support.mpr h2
  have hx_ne : x ≠ π x := hx.symm
  have hsub : ({x, π x} : Finset (Fin N)) ⊆ π.supportFinset := by
    intro z hz
    have hz' : z = x ∨ z = π x := by
      rcases Finset.mem_insert.mp hz with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Finset.mem_singleton.mp h2)
    rcases hz' with rfl | rfl
    · exact Equiv.Perm.mem_support.mpr hx
    · exact hx'
  have hcard : 2 ≤ Finset.card ({x, π x} : Finset (Fin N)) := by
    simp [hx_ne]
  exact hcard.trans (Finset.card_le_card hsub)

/-- **Any permutation of `Fin N` is a product of at most `support.card - 1`
position transpositions** (in particular at most `N - 1`) — the classical
"move a nonfixed point, then repeat" induction, with the support-decrease step
`card_swap_mul_support_lt`. -/
theorem perm_is_product_of_transpositions (π : Equiv.Perm (Fin N)) :
    ∃ l : List (Equiv.Perm (Fin N)),
      (∀ g ∈ l, ∃ a b, g = Equiv.swap a b ∧ a ≠ b) ∧ l.prod = π ∧
        l.length ≤ Finset.card π.supportFinset - 1 := by
  induction hn : Finset.card π.supportFinset using Nat.strong_induction_on generalizing π with
  | ind n ih =>
    by_cases hz : π.supportFinset = ∅
    · have hπ : π = 1 := Equiv.Perm.support_eq_empty_iff.mp hz
      refine ⟨[], ?_, ?_, ?_⟩
      · simp
      · rw [hπ]
        rfl
      · simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hz
      rw [Equiv.Perm.mem_support] at hx
      have hsub_card : Finset.card ((Equiv.swap x (π x)) * π).supportFinset < Finset.card π.supportFinset :=
        card_swap_mul_support_lt π x hx
      have hn_lt : Finset.card ((Equiv.swap x (π x)) * π).supportFinset < n := by omega
      obtain ⟨l', hl', prod', len⟩ := ih (Finset.card ((Equiv.swap x (π x)) * π).supportFinset) hn_lt ((Equiv.swap x (π x)) * π) (rfl)
      refine ⟨Equiv.swap x (π x) :: l', ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨x, π x, rfl, hx.symm⟩
        · obtain ⟨a, b, hab, hne⟩ := hl' g hg'
          exact ⟨a, b, hab, hne⟩
      · rw [List.prod_cons, prod']
        have hτinv : Equiv.swap x (π x) * (Equiv.swap x (π x) * π) = π := by
          rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
        exact hτinv
      · rw [List.length_cons]
        have hn2 : 2 ≤ n := by
          have h := support_card_ge_two_of_nontrivial π (by
            intro h
            apply hz
            rw [h]
            exact Equiv.Perm.support_one)
          rw [hn] at h
          exact h
        have htotal : l'.length + 1 ≤ n - 1 := by
          have hl := len
          have hm := hn_lt
          have h2 := hn2
          omega
        exact htotal

/-- `transposition` and `Equiv.swap` are the same equiv (both are the involution
swapping `u ↔ v`). -/
theorem transposition_eq_swap (u v : Fin N) : transposition u v = Equiv.swap u v := by
  ext x
  simp [transposition_apply, cardTransposition, Equiv.swap_apply_def]

/-- **TV over a transposition chain**: the run-`t` TV between the point-mass laws
    at the two ends of a transposition chain is at most the number of chain steps
    times the per-step run-`t` contraction bound. Each chain step is a single
    position transposition, so the per-step bound is the adjacency one
    (`positionSwapKernel_run_tv_le`). -/
theorem tv_chain_le (hN : 0 < N) (t : Nat) (τs : List (Deck N)) (d : Deck N)
    (hτs : ∀ g ∈ τs, ∃ a b, g = Equiv.swap a b ∧ a ≠ b) :
    Dist.tv (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d))
      (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass (applyChain τs d)))
      ≤ (τs.length : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t := by
  induction τs generalizing d with
  | nil =>
    simp only [applyChain, List.foldl_nil, List.length_nil, Nat.cast_zero, zero_mul, Dist.tv_self]
    exact le_refl _
  | cons τ τs ih =>
    have hτ : ∃ a b, τ = Equiv.swap a b ∧ a ≠ b := hτs τ List.mem_cons_self
    obtain ⟨u, v, huv, huv_ne⟩ := hτ
    subst huv
    have h_tail : ∀ g ∈ τs, ∃ a b, g = Equiv.swap a b ∧ a ≠ b := by
      intro g hg
      exact hτs g (List.mem_cons_of_mem _ hg)
    have hswap : Equiv.swap u v = transposition u v := (transposition_eq_swap u v).symm
    have hstep := positionSwapKernel_run_tv_le hN t d ((Equiv.swap u v).trans d) u v huv_ne
      (by rw [hswap])
    have hstep' : Dist.tv (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d))
        (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass ((Equiv.swap u v).trans d)))
        ≤ (1 - 4 / (N : Rat) ^ 2) ^ t := hstep
    have hid : applyChain (Equiv.swap u v :: τs) d = applyChain τs ((Equiv.swap u v).trans d) := rfl
    rw [hid]
    have hrem_tv := ih ((Equiv.swap u v).trans d) h_tail
    calc Dist.tv (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d))
          (FiniteKernel.run (positionSwapKernel hN) t
            (Dist.pointMass (applyChain τs ((Equiv.swap u v).trans d))))
        ≤ Dist.tv (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d))
            (FiniteKernel.run (positionSwapKernel hN) t
              (Dist.pointMass ((Equiv.swap u v).trans d)))
          + Dist.tv (FiniteKernel.run (positionSwapKernel hN) t
            (Dist.pointMass ((Equiv.swap u v).trans d)))
            (FiniteKernel.run (positionSwapKernel hN) t
              (Dist.pointMass (applyChain τs ((Equiv.swap u v).trans d)))) :=
        Dist.tv_triangle _ _ _
      _ ≤ (1 - 4 / (N : Rat) ^ 2) ^ t + (τs.length : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t := by
        have h1 := hstep'
        have h2 := hrem_tv
        linarith
      _ = ((Equiv.swap u v :: τs).length : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t := by
        rw [List.length_cons]
        push_cast
        ring

/-- **Arbitrary-start run-t contraction bound (F2-arbitrary)**: two arbitrary decks
    `d` and `e` — not necessarily adjacent — are at TV at most `(N - 1) * rho^t`
    after `t` folds of the uniform position-swap kernel with a point-mass start.
    The proof is the strong-induction chain: `d.symm * e` is a product of
    at most `support.card - 1 ≤ N - 1` position transpositions, each step of the
    chain is one adjacency (`positionSwapKernel_run_tv_le`), and the triangle
    inequality sums the per-step bounds. -/
theorem positionSwapKernel_run_tv_le_arbitrary (hN : 0 < N) (t : Nat) (d e : Deck N) :
    Dist.tv (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d))
      (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass e))
      ≤ ((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t := by
  by_cases hN1 : N = 1
  · subst hN1
    have hd : d = 1 := by
      ext x
      fin_cases x <;> simp
    have he : e = 1 := by
      ext x
      fin_cases x <;> simp
    rw [hd, he]
    show Dist.tv (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass 1))
      (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass 1)) ≤ _
    rw [Dist.tv_self]
    simp
  · obtain ⟨τs, hT, hprod, nlen⟩ := perm_is_product_of_transpositions (d.symm * e)
    have hFinalDeck : applyChain τs d = e := by
      rw [applyChain_prod, hprod]
      have he : (d.symm * e).trans d = e := by
        ext x
        simp [perm_mul_eq_trans_flip, Equiv.trans_apply]
      exact he
    have htv := tv_chain_le hN t τs d hT
    rw [hFinalDeck] at htv
    have nlen' : τs.length ≤ N - 1 := by
      have hcard : Finset.card (Equiv.Perm.supportFinset (d.symm * e)) ≤ N := by
        have hsub : Equiv.Perm.supportFinset (d.symm * e) ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
        have h := Finset.card_le_card hsub
        rwa [Finset.card_univ, Fintype.card_fin] at h
      omega
    have hbase : 0 ≤ (1 - 4 / (N : Rat) ^ 2) := by
      have hN2 : 2 ≤ N := by omega
      have hN2rat : (2 : Rat) ≤ (N : Rat) := by exact_mod_cast hN2
      have hNsq : (4 : Rat) ≤ (N : Rat) ^ 2 := by nlinarith
      have hNpos : (0 : Rat) < (N : Rat) ^ 2 := by positivity
      have hle4 : (4 : Rat) / (N : Rat) ^ 2 ≤ 1 := by
        rw [div_le_one hNpos]
        exact hNsq
      linarith
    have hpow : 0 ≤ (1 - 4 / (N : Rat) ^ 2) ^ t := pow_nonneg hbase t
    have hcast : (τs.length : Rat) ≤ ((N - 1 : Nat) : Rat) := by exact_mod_cast nlen'
    exact htv.trans (mul_le_mul_of_nonneg_right hcast hpow)


/-! ### The mixture extension to arbitrary initial laws (F4)

The deterministic (point-mass-start) mixing bound and its arbitrary-initial-law
extension. The engine is the **mixture-of-runs identity**
(`apply_run_pointMass_eq`) — mixing the point-mass laws over a law `μ` and running
the kernel is the same as running the kernel from `μ` — plus the uniform-deck
stationarity over any run-`t` fold (`positionSwapKernel_stationary_run`). Mixing
`run t` over the uniform law recovers the uniform law itself, and the one-reference
mixture bound then yields both deterministic- and arbitrary-initial-law mixing
bounds of shape `(N - 1) * ρ^t` (via the arbitrary-start bound of the F2-arbitrary
arc as the per-point-mass component bound). -/

/-- **Mixture-of-runs identity**: mixing the point-mass laws over `μ` and
`run`-ing the kernel `K` is the same as running the kernel from the mixture law.
Proved abstractly in `K`, `μ`, `t` — never specializing the deck size. -/
theorem apply_run_pointMass_eq (K : FiniteKernel (Deck N) (Deck N)) (t : Nat) (μ : Dist (Deck N)) :
    FiniteKernel.apply μ (fun e => FiniteKernel.run K t (Dist.pointMass e)) =
      FiniteKernel.run K t μ := by
  induction t with
  | zero =>
    show FiniteKernel.apply μ (FiniteKernel.deterministic id) = μ
    rw [GSR.apply_deterministic]
    simp only [Convexity.StdSimplex.map_id]
  | succ n ih =>
    simp only [FiniteKernel.run_succ_add]
    rw [← ih]
    rw [FiniteKernel.apply_comp]
    rfl

/-- Uniform decks are stationary over any run-`t` fold of the position-swap kernel. -/
theorem positionSwapKernel_stationary_run (hN : 0 < N) (t : Nat) :
    FiniteKernel.run (positionSwapKernel hN) t (GSR.uniformDist (Deck N)) =
      GSR.uniformDist (Deck N) :=
  stationary_run t _ _ (positionSwapKernel_stationary hN)

/-- **Deterministic-start mixing bound** (F4): the run-`t` law from a deterministic
    start `d` is at TV at most `(N - 1) * ρ^t` from the uniform law — the mixing
    toward `uniformDist`. The mixture is `apply (uniformDist) (fun e => run t (pointMass e))`,
    which equals the uniform law by the mixture-of-runs identity + stationarity; the
    per-component TV is the arbitrary-start bound. -/
theorem positionSwapKernel_tv_run_uniform (hN : 0 < N) (t : Nat) (d : Deck N) :
    Dist.tv (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d))
      (GSR.uniformDist (Deck N)) ≤ ((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t := by
  have hmix : FiniteKernel.apply (GSR.uniformDist (Deck N))
      (fun e => FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass e)) =
      GSR.uniformDist (Deck N) := by
    rw [apply_run_pointMass_eq]
    exact positionSwapKernel_stationary_run hN t
  have hS : (GSR.uniformDist (Deck N)).weights.support ⊆ (Finset.univ : Finset (Deck N)) :=
    Finset.subset_univ _
  have hbound := mixtureTV_le (GSR.uniformDist (Deck N))
    (fun e => FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass e))
    (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d)) Finset.univ hS
  rw [hmix] at hbound
  have hper : ∀ e : Deck N,
      tvFinsupp (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass e))
        (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d))
        ≤ ((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t := by
    intro e
    rw [← tv_eq_tvFinsupp]
    exact positionSwapKernel_run_tv_le_arbitrary hN t e d
  have hsum : (Finset.univ : Finset (Deck N)).sum
      (fun e => Dist.mass (GSR.uniformDist (Deck N)) e *
        tvFinsupp (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass e))
          (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d)))
      ≤ ((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t := by
    calc (Finset.univ : Finset (Deck N)).sum
          (fun e => Dist.mass (GSR.uniformDist (Deck N)) e *
            tvFinsupp (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass e))
              (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d)))
        ≤ (Finset.univ : Finset (Deck N)).sum
            (fun e => Dist.mass (GSR.uniformDist (Deck N)) e *
              (((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t)) := by
          apply Finset.sum_le_sum
          intro e _
          exact mul_le_mul_of_nonneg_left (hper e) (Dist.mass_nonneg _ e)
      _ = ((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t := by
        rw [← Finset.sum_mul]
        rw [Dist.sum_mass]
        ring
  have hgoal : tvFinsupp (GSR.uniformDist (Deck N))
      (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d))
      ≤ ((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t :=
    hbound.trans hsum
  rw [← tv_eq_tvFinsupp] at hgoal
  rw [Dist.tv_comm (GSR.uniformDist (Deck N)) (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass d))] at hgoal
  exact hgoal

/-- **Arbitrary-initial-law mixing bound** (F4): any initial law `μ` is at TV at most
    `(N - 1) * ρ^t` from the uniform law after `t` folds — the mixture extension of the
    deterministic-start bound: the run-`t` law is the mixture of the point-mass runs
    over `μ`, and the per-component bound is `positionSwapKernel_tv_run_uniform`. -/
theorem positionSwapKernel_tv_run_uniform_of_law (hN : 0 < N) (t : Nat) (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.run (positionSwapKernel hN) t μ)
      (GSR.uniformDist (Deck N)) ≤ ((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t := by
  have hmix : FiniteKernel.apply μ
      (fun e => FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass e)) =
      FiniteKernel.run (positionSwapKernel hN) t μ :=
    apply_run_pointMass_eq _ t μ
  have hS : μ.weights.support ⊆ (Finset.univ : Finset (Deck N)) := Finset.subset_univ _
  have hbound := mixtureTV_le μ
    (fun e => FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass e))
    (GSR.uniformDist (Deck N)) Finset.univ hS
  rw [hmix] at hbound
  have hper : ∀ e : Deck N,
      tvFinsupp (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass e))
        (GSR.uniformDist (Deck N))
        ≤ ((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t := by
    intro e
    have h := positionSwapKernel_tv_run_uniform hN t e
    rw [tv_eq_tvFinsupp] at h
    exact h
  have hsum : (Finset.univ : Finset (Deck N)).sum
      (fun e => Dist.mass μ e *
        tvFinsupp (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass e))
          (GSR.uniformDist (Deck N)))
      ≤ ((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t := by
    calc (Finset.univ : Finset (Deck N)).sum
          (fun e => Dist.mass μ e *
            tvFinsupp (FiniteKernel.run (positionSwapKernel hN) t (Dist.pointMass e))
              (GSR.uniformDist (Deck N)))
        ≤ (Finset.univ : Finset (Deck N)).sum
            (fun e => Dist.mass μ e *
              (((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t)) := by
          apply Finset.sum_le_sum
          intro e _
          exact mul_le_mul_of_nonneg_left (hper e) (Dist.mass_nonneg _ e)
      _ = ((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t := by
        rw [← Finset.sum_mul]
        rw [Dist.sum_mass]
        ring
  have hgoal : tvFinsupp (FiniteKernel.run (positionSwapKernel hN) t μ)
      (GSR.uniformDist (Deck N))
      ≤ ((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t :=
    hbound.trans hsum
  rw [← tv_eq_tvFinsupp] at hgoal
  exact hgoal

/-- **Combined with `Dist.tv_le_one`**: the arbitrary-initial-law bound is capped at
    `1` — the TV never separates by more than one. -/
theorem positionSwapKernel_tv_run_uniform_le_min (hN : 0 < N) (t : Nat) (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.run (positionSwapKernel hN) t μ)
      (GSR.uniformDist (Deck N)) ≤
        min 1 (((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t) :=
  le_min (Dist.tv_le_one _ _) (positionSwapKernel_tv_run_uniform_of_law hN t μ)

end FiniteDeck
end Shufflemath

