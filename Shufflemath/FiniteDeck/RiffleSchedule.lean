module

public import Shufflemath.FiniteDeck.TerminalReset
public import Shufflemath.ProtocolCertificate

@[expose] public section

namespace Shufflemath
namespace FiniteDeck
namespace RiffleSchedule

/-!
# The operational 3-exchange + r-left + s-right binary-riffle schedule (L1)

The L1 deliverable of the November 28 literature-informed handoff: the
exchange-then-riffles schedule as a *real* costed protocol whose kernel is
the r-left-then-s-right binary-riffle composition, with the exact cost export
`3 * c_exchange + r * c_left + s * c_right`.  The central algebraic fact is
the kernel identity

```
comp (compPow (leftRiffleKernel) r) (compPow (rightRiffleKernel) s)
  = PAK (rhoRoundFiniteCorrectedU N m hm hLpos hRpos (2^r) (2^s))
```

(the same law the `22+21` / `22+22` certificates in `TerminalReset.lean`
apply as a *single* final kernel).  The identities are:

* the deck-level t-fold power of a product law is the product of the
  deck-level t-fold powers — `compPow_pak_eq_pak_powConv` twice, then
  `comp_pak_eq_pak_conv`, then `convOf_map_comp` through the two-pile
  embedding, then `convOf_prod` (Fubini over the two piles);
* `powConv_pullLaw`/`powConv_pullLaw_generic` and the two identity-power /
  point-mass convolution identities on the per-pile factors;
* the terminal value `PAK (rhoRoundFiniteCorrectedU ...)` is the definition
  of the corrected law — so the composite kernel and the certificate kernel
  agree definitionally, which is what makes the 22+21 TV certificate apply
  to the operational schedule unchanged.

No 99!-permutation enumeration and no redefinition of the certificate; the
public theorems are the cost and TV statement for the schedule, plus the
generic algebra it stands on.
-/

open FiniteDeck ProtocolCertificate

/-- The left-pile binary-riffle deck law: the alphabet-`2` pullback law on the
left pile, identity on the right, pushed through the two-pile embedding. -/
noncomputable def leftNoiseLaw (N m : Nat) (hm : m ≤ N) (hLpos : 0 < m) (_hRpos : 0 < N - m) :
    Dist (Equiv.Perm (Fin N)) :=
  (distProduct (BinaryStableSort.pullLaw m 2 (by norm_num) hLpos)
    (Dist.pointMass (1 : Equiv.Perm (Fin (N - m))))).map (roundEmbedMap N m hm)

/-- The right-pile binary-riffle deck law: identity on the left, alphabet-`2`
pullback law on the right. -/
noncomputable def rightNoiseLaw (N m : Nat) (hm : m ≤ N) (_hLpos : 0 < m) (hRpos : 0 < N - m) :
    Dist (Equiv.Perm (Fin N)) :=
  (distProduct (Dist.pointMass (1 : Equiv.Perm (Fin m)))
    (BinaryStableSort.pullLaw (N - m) 2 (by norm_num) hRpos)).map (roundEmbedMap N m hm)

/-- One left binary riffle step — the law pushed through its deck action. -/
noncomputable def leftRiffleKernel (N m : Nat) (hm : m ≤ N) (hLpos : 0 < m) (hRpos : 0 < N - m) :
    FiniteKernel (Deck N) (Deck N) :=
  permutationActionKernel (leftNoiseLaw N m hm hLpos hRpos)

/-- One right binary riffle step. -/
noncomputable def rightRiffleKernel (N m : Nat) (hm : m ≤ N) (hLpos : 0 < m) (hRpos : 0 < N - m) :
    FiniteKernel (Deck N) (Deck N) :=
  permutationActionKernel (rightNoiseLaw N m hm hLpos hRpos)

/-- The r-left-then-s-right binary-riffle composite kernel. -/
noncomputable def leftRightsComposite (N m : Nat) (hm : m ≤ N) (hLpos : 0 < m) (hRpos : 0 < N - m)
    (r s : Nat) : FiniteKernel (Deck N) (Deck N) :=
  FiniteKernel.comp (FiniteKernel.compPow (leftRiffleKernel N m hm hLpos hRpos) r)
    (FiniteKernel.compPow (rightRiffleKernel N m hm hLpos hRpos) s)

/-- K first, then `n` copies of K is `compPow K (n+1)`. -/
private theorem comp_compPow {α : Type*} (K : FiniteKernel α α) (n : Nat) :
    FiniteKernel.comp K (FiniteKernel.compPow K n) = FiniteKernel.compPow K (n + 1) := by
  induction n with
  | zero =>
    simp [FiniteKernel.compPow_succ]
  | succ n ih =>
    show FiniteKernel.comp K (FiniteKernel.compPow K (n + 1)) = FiniteKernel.compPow K (n + 2)
    rw [FiniteKernel.compPow_succ]
    rw [← FiniteKernel.comp_assoc]
    rw [ih]
    rfl

/-- The schedule's kernel composition of replicas: `n` copies of the same
kernel compose to the `n`-fold `compPow`. -/
private theorem compList_replicate {α : Type*} (K : FiniteKernel α α) (n : Nat) :
    compList (List.replicate n K) = FiniteKernel.compPow K n := by
  induction n with
  | zero => simp [compList, FiniteKernel.compPow_zero]
  | succ n ih =>
    show compList (List.replicate (n + 1) K) = FiniteKernel.compPow K (n + 1)
    rw [List.replicate_succ, compList_cons, ih]
    exact comp_compPow K n

/-- The schedule split: the `r`-left-then-`s`-right replica composition equals
the `compPow` of the left run followed by the `compPow` of the right run. -/
private theorem compList_replicate_append {α : Type*} (K L : FiniteKernel α α) (r s : Nat) :
    compList (List.replicate r K ++ List.replicate s L) =
      FiniteKernel.comp (FiniteKernel.compPow K r) (FiniteKernel.compPow L s) := by
  induction r generalizing s with
  | zero =>
    simp [List.replicate_zero, List.nil_append, compList_replicate, FiniteKernel.compPow_zero,
      FiniteKernel.comp_id_left]
  | succ r ih =>
    show compList (List.replicate (r + 1) K ++ List.replicate s L) = _
    rw [List.replicate_succ, List.cons_append, compList_cons, ih, ← FiniteKernel.comp_assoc]
    show FiniteKernel.comp (FiniteKernel.comp K (FiniteKernel.compPow K r)) (FiniteKernel.compPow L s) = _
    rw [comp_compPow]

/-- Three-replica schedule identity: the `n`-exchange-then-`r`-left-then-`s`-right
composition is the exchange `n`-pow followed by the left/right `compPow`s. -/
private theorem compList_schedule {α : Type*} (S L R : FiniteKernel α α) (n r s : Nat) :
    compList (List.replicate n S ++ List.replicate r L ++ List.replicate s R) =
      FiniteKernel.comp (FiniteKernel.compPow S n)
        (FiniteKernel.comp (FiniteKernel.compPow L r) (FiniteKernel.compPow R s)) := by
  induction n with
  | zero =>
    simp [List.replicate_zero, List.nil_append, compList_replicate_append, FiniteKernel.compPow_zero,
      FiniteKernel.comp_id_left]
  | succ n ih =>
    show compList (List.replicate (n + 1) S ++ List.replicate r L ++ List.replicate s R) = _
    rw [List.replicate_succ]
    show compList ((S :: List.replicate n S) ++ List.replicate r L ++ List.replicate s R) = _
    rw [List.cons_append]
    show compList (S :: (List.replicate n S ++ List.replicate r L ++ List.replicate s R)) = _
    rw [compList_cons]
    rw [ih, ← FiniteKernel.comp_assoc, comp_compPow]

/-- The 3-exchange composition: `comp (compPow S 3) X` is the triple `S`-fold
composition around `X`. -/
private theorem comp_compPow_S3 {α : Type*} (S X : FiniteKernel α α) :
    FiniteKernel.comp (FiniteKernel.compPow S 3) X =
      S.comp (S.comp (S.comp X)) := by
  simp only [FiniteKernel.compPow_succ, FiniteKernel.compPow_zero]
  rw [FiniteKernel.comp_assoc, FiniteKernel.comp_id_left, FiniteKernel.comp_assoc]

/-- **Left point mass convolution is the identity.**  Generic over any monoid. -/
private theorem convOf_pointMass_left {G : Type*} [Monoid G] (ν : Dist G) :
    convOf (Dist.pointMass (1 : G)) ν = ν := by
  rw [convOf_pointMass]
  simp [Convexity.StdSimplex.map]

/-- **Right point mass convolution is the identity.**  Generic over any monoid. -/
private theorem convOf_pointMass_right {G : Type*} [Monoid G] [Fintype G] [DecidableEq G]
    (ν : Dist G) :
    convOf ν (Dist.pointMass (1 : G)) = ν := by
  ext z
  show Dist.mass (convOf ν (Dist.pointMass 1)) z = ν.weights z
  unfold convOf
  rw [Dist.map_mass_eq_univ_fiber]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  show (∑ x_1 : G, ∑ x_2 : G,
      if x_1 * x_2 = z then (distProductFinsupp ν (Dist.pointMass 1)).weights (x_1, x_2) else 0) =
    ν.weights z
  simp only [distProductFinsupp_mass, Dist.pointMass]
  have h : ∀ x_1 : G,
      ∑ x_2 ∈ (Finset.univ : Finset G),
        (if x_1 * x_2 = z then ν.weights x_1 * (Convexity.StdSimplex.single 1).weights x_2 else 0) =
        (if x_1 = z then ν.weights x_1 else 0) := by
    intro x_1
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) (fun b _ hb => by simp [hb])]
    simp
  rw [Finset.sum_congr rfl (fun x_1 _ => h x_1)]
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _) (fun b _ hb => by simp [hb])]
  simp

/-- The t-fold convolution power of the identity point mass is the identity. -/
private theorem powConv_pointMass_id {G : Type*} [Monoid G] (t : Nat) :
    convOfPow (Dist.pointMass (1 : G)) t = Dist.pointMass (1 : G) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show convOf (convOfPow (Dist.pointMass (1 : G)) t) (Dist.pointMass (1 : G)) =
      Dist.pointMass (1 : G)
    rw [ih]
    exact convOf_pointMass_left (Dist.pointMass (1 : G))

/-- **The t-fold power of the left noise law.**  The `t`-fold deck-level power of
the left-pile alphabet-`2` binary-riffle kernel's law is the left-pile
`2^t`-label pullback law (identity on the right), pushed through the embedding. -/theorem powConv_leftNoiseLaw (N m : Nat) (hm : m ≤ N) (hLpos : 0 < m) (hRpos : 0 < N - m)
    (t : Nat) :
    powConv (leftNoiseLaw N m hm hLpos hRpos) t =
      (distProduct (FiniteDeck.powConv (BinaryStableSort.pullLaw m 2 (by norm_num) hLpos) t)
                   (Dist.pointMass (1 : Equiv.Perm (Fin (N - m))))).map (roundEmbedMap N m hm) := by
  have hf : ∀ p q : Equiv.Perm (Fin m) × Equiv.Perm (Fin (N - m)),
      roundEmbedMap N m hm (p * q) = roundEmbedMap N m hm p * roundEmbedMap N m hm q := by
    rintro ⟨pl₁, pr₁⟩ ⟨pl₂, pr₂⟩
    exact BinaryStableSort.roundEmbedMap_mul N m hm pl₁ pl₂ pr₁ pr₂
  have hf1 : roundEmbedMap N m hm (1 : Equiv.Perm (Fin m) × Equiv.Perm (Fin (N - m))) = 1 := by
    show FiniteDeck.embed_m N m hm (Equiv.refl (Fin m)) (Equiv.refl (Fin (N - m))) =
      Equiv.refl (Fin N)
    exact BinaryStableSort.embed_m_refl N m hm
  calc powConv (leftNoiseLaw N m hm hLpos hRpos) t
      = (convOfPow (distProduct (BinaryStableSort.pullLaw m 2 (by norm_num) hLpos)
                               (Dist.pointMass (1 : Equiv.Perm (Fin (N - m))))) t).map
          (roundEmbedMap N m hm) := by
        exact convOfPow_map_comp (roundEmbedMap N m hm) hf hf1 _ t
    _ = (distProduct (convOfPow (BinaryStableSort.pullLaw m 2 (by norm_num) hLpos) t)
                     (convOfPow (Dist.pointMass (1 : Equiv.Perm (Fin (N - m)))) t)).map (roundEmbedMap N m hm) := by
        rw [powConv_distProduct]
    _ = (distProduct (FiniteDeck.powConv (BinaryStableSort.pullLaw m 2 (by norm_num) hLpos) t)
                     (Dist.pointMass (1 : Equiv.Perm (Fin (N - m))))).map (roundEmbedMap N m hm) := by
        rw [powConv_pointMass_id]
        rfl

/-- **The t-fold power of the right noise law.** -/
theorem powConv_rightNoiseLaw (N m : Nat) (hm : m ≤ N) (hLpos : 0 < m) (hRpos : 0 < N - m)
    (t : Nat) :
    powConv (rightNoiseLaw N m hm hLpos hRpos) t =
      (distProduct (Dist.pointMass (1 : Equiv.Perm (Fin m)))
                   (FiniteDeck.powConv (BinaryStableSort.pullLaw (N - m) 2 (by norm_num) hRpos) t)).map
        (roundEmbedMap N m hm) := by
  have hf : ∀ p q : Equiv.Perm (Fin m) × Equiv.Perm (Fin (N - m)),
      roundEmbedMap N m hm (p * q) = roundEmbedMap N m hm p * roundEmbedMap N m hm q := by
    rintro ⟨pl₁, pr₁⟩ ⟨pl₂, pr₂⟩
    exact BinaryStableSort.roundEmbedMap_mul N m hm pl₁ pl₂ pr₁ pr₂
  have hf1 : roundEmbedMap N m hm (1 : Equiv.Perm (Fin m) × Equiv.Perm (Fin (N - m))) = 1 := by
    show FiniteDeck.embed_m N m hm (Equiv.refl (Fin m)) (Equiv.refl (Fin (N - m))) =
      Equiv.refl (Fin N)
    exact BinaryStableSort.embed_m_refl N m hm
  calc powConv (rightNoiseLaw N m hm hLpos hRpos) t
      = (convOfPow (distProduct (Dist.pointMass (1 : Equiv.Perm (Fin m)))
                               (BinaryStableSort.pullLaw (N - m) 2 (by norm_num) hRpos)) t).map
          (roundEmbedMap N m hm) := by
        exact convOfPow_map_comp (roundEmbedMap N m hm) hf hf1 _ t
    _ = (distProduct (convOfPow (Dist.pointMass (1 : Equiv.Perm (Fin m))) t)
                     (convOfPow (BinaryStableSort.pullLaw (N - m) 2 (by norm_num) hRpos) t)).map
          (roundEmbedMap N m hm) := by
        rw [powConv_distProduct]
    _ = (distProduct (Dist.pointMass (1 : Equiv.Perm (Fin m)))
                     (FiniteDeck.powConv (BinaryStableSort.pullLaw (N - m) 2 (by norm_num) hRpos) t)).map
          (roundEmbedMap N m hm) := by
        rw [powConv_pointMass_id]
        rfl

/-- **The fundamental kernel identity.**  Composing `r` left riffles then `s`
right riffles equals the single corrected finite kernel with left labels `2^r`
and right labels `2^s` — exactly the kernel the `22+21`/`22+22` certificates
apply as a single final kernel. -/
theorem leftRightsComposite_eq_correctedU (N m : Nat) (hm : m ≤ N) (hLpos : 0 < m) (hRpos : 0 < N - m)
    (r s : Nat) :
    leftRightsComposite N m hm hLpos hRpos r s =
      permutationActionKernel
        (rhoRoundFiniteCorrectedU N m hm hLpos hRpos (2 ^ r) (pow_pos (by norm_num) r)
          (2 ^ s) (pow_pos (by norm_num) s)) := by
  unfold leftRightsComposite leftRiffleKernel rightRiffleKernel
  rw [BinaryStableSort.compPow_pak_eq_pak_powConv, BinaryStableSort.compPow_pak_eq_pak_powConv,
    BinaryStableSort.comp_pak_eq_pak_conv]
  rw [powConv_leftNoiseLaw, powConv_rightNoiseLaw]
  have hf : ∀ p q : Equiv.Perm (Fin m) × Equiv.Perm (Fin (N - m)),
      roundEmbedMap N m hm (p * q) = roundEmbedMap N m hm p * roundEmbedMap N m hm q := by
    rintro ⟨pl₁, pr₁⟩ ⟨pl₂, pr₂⟩
    exact BinaryStableSort.roundEmbedMap_mul N m hm pl₁ pl₂ pr₁ pr₂
  show permutationActionKernel (convOf
      ((distProduct (FiniteDeck.powConv (BinaryStableSort.pullLaw m 2 (by norm_num) hLpos) r)
                    (Dist.pointMass (1 : Equiv.Perm (Fin (N - m))))).map (roundEmbedMap N m hm))
      ((distProduct (Dist.pointMass (1 : Equiv.Perm (Fin m)))
                    (FiniteDeck.powConv (BinaryStableSort.pullLaw (N - m) 2 (by norm_num) hRpos) s)).map
        (roundEmbedMap N m hm))) =
    permutationActionKernel
      (rhoRoundFiniteCorrectedU N m hm hLpos hRpos (2 ^ r) (pow_pos (by norm_num) r)
        (2 ^ s) (pow_pos (by norm_num) s))
  rw [convOf_map_comp (roundEmbedMap N m hm) hf]
  congr 1
  have hL : convOf
        (distProduct (FiniteDeck.powConv (BinaryStableSort.pullLaw m 2 (by norm_num) hLpos) r)
                     (Dist.pointMass (1 : Equiv.Perm (Fin (N - m)))))
        (distProduct (Dist.pointMass (1 : Equiv.Perm (Fin m)))
                     (FiniteDeck.powConv (BinaryStableSort.pullLaw (N - m) 2 (by norm_num) hRpos) s)) =
      distProduct
        (FiniteDeck.powConv (BinaryStableSort.pullLaw m 2 (by norm_num) hLpos) r)
        (FiniteDeck.powConv (BinaryStableSort.pullLaw (N - m) 2 (by norm_num) hRpos) s) := by
    rw [distProduct_eq_distProductFinsupp, distProduct_eq_distProductFinsupp, convOf_prod]
    rw [convOf_pointMass_right]
    rw [convOf_pointMass_left]
    rw [← distProduct_eq_distProductFinsupp]
  rw [hL]
  rw [← rhoRoundFiniteCorrectedU_eq_perPilePowConv N m hm hLpos hRpos r s]

noncomputable def riffleSchedule (N m : Nat) (hm : m ≤ N) (hLpos : 0 < m) (hRpos : 0 < N - m)
    (S : FiniteKernel (Deck N) (Deck N)) (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right)
    (r s : Nat) : List (CostedKernel (Deck N)) :=
  List.replicate 3 ⟨S, c_exchange, hc⟩ ++
  List.replicate r ⟨leftRiffleKernel N m hm hLpos hRpos, c_left, hl⟩ ++
  List.replicate s ⟨rightRiffleKernel N m hm hLpos hRpos, c_right, hr⟩

/-- The cost export of the schedule: `3 * c_exchange + r * c_left + s * c_right`. -/
theorem riffleSchedule_cost (N m : Nat) (hm : m ≤ N) (hLpos : 0 < m) (hRpos : 0 < N - m)
    (S : FiniteKernel (Deck N) (Deck N)) (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) (r s : Nat) :
    CostedKernel.protocolCost (riffleSchedule N m hm hLpos hRpos S c_exchange c_left c_right hc hl hr r s) =
      3 * c_exchange + (r * c_left + s * c_right) := by
  unfold riffleSchedule CostedKernel.protocolCost
  simp only [List.map_append, List.map_replicate, List.sum_replicate, List.map_append,
    List.sum_append]
  ring

/-- **The composite kernel of the operational schedule.** -/
theorem kernelOfCosted_riffleSchedule (N m : Nat) (hm : m ≤ N) (hLpos : 0 < m) (hRpos : 0 < N - m)
    (S : FiniteKernel (Deck N) (Deck N)) (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) (r s : Nat) :
    kernelOfCosted (riffleSchedule N m hm hLpos hRpos S c_exchange c_left c_right hc hl hr r s) =
      FiniteKernel.comp S (FiniteKernel.comp S (FiniteKernel.comp S
        (leftRightsComposite N m hm hLpos hRpos r s))) := by
  unfold kernelOfCosted leftRightsComposite
  have hlist : List.map CostedKernel.step
      (riffleSchedule N m hm hLpos hRpos S c_exchange c_left c_right hc hl hr r s) =
      List.replicate 3 S ++ List.replicate r (leftRiffleKernel N m hm hLpos hRpos) ++
        List.replicate s (rightRiffleKernel N m hm hLpos hRpos) := by
    simp [riffleSchedule]
  rw [hlist, compList_schedule]
  exact comp_compPow_S3 S (FiniteKernel.comp
    (FiniteKernel.compPow (leftRiffleKernel N m hm hLpos hRpos) r)
    (FiniteKernel.compPow (rightRiffleKernel N m hm hLpos hRpos) s))

/-- **L1 — the explicit 3-exchange + 22-left-riffle + 21-right-riffle schedule.**
Three literal exchanges (`TerminalReset.S`, the A3 swap kernel), then 22 left
binary-riffle steps (left pile of size 50, `2^22` labels), then 21 right
binary-riffle steps (right pile of size 49, `2^21` labels) — each step a
*distinct* physical kernel (the exchange kernel is `TerminalReset.S`,
the left/right kernels are the two within-pile binary-riffle law action
kernels; no shared placeholder).  The schedule's kernel is the 3-exchange
composition of the single 22+21 corrected finite kernel (the A3 orientation-
corrected law), its cost export is `3 * c_exchange + (22 * c_left + 21 * c_right)`,
and the terminal TV is `< 1/1000` for **every deterministic 99-card start** —
the A3 `22+21` certificate `terminal_22_21_anyDeck` applied to exactly this
schedule. -/
theorem riffleSchedule_22_21_cost_and_certificate (d : Deck 99)
    (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    CostedKernel.protocolCost
        (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
          TerminalReset.S c_exchange c_left c_right hc hl hr 22 21) =
      3 * c_exchange + (22 * c_left + 21 * c_right) ∧
    kernelOfCosted
        (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
          TerminalReset.S c_exchange c_left c_right hc hl hr 22 21) =
      FiniteKernel.comp TerminalReset.S
        (FiniteKernel.comp TerminalReset.S (FiniteKernel.comp TerminalReset.S
          (FiniteDeck.permutationActionKernel (rhoRoundFiniteCorrectedU 99 50
            (by norm_num) (by norm_num) (by norm_num) (2 ^ 22) (by norm_num) (2 ^ 21)
            (by norm_num))))) ∧
    Dist.tv (FiniteKernel.apply (FiniteKernel.run TerminalReset.S 3 (Dist.pointMass d))
        (FiniteDeck.permutationActionKernel (rhoRoundFiniteCorrectedU 99 50 (by norm_num) (by norm_num) (by norm_num) (2 ^ 22) (by norm_num) (2 ^ 21) (by norm_num))))
      (GSR.uniformDist (Deck 99)) < (1 : Rat) / 1000 := by
  have hcost := riffleSchedule_cost 99 50 (by norm_num) (by norm_num) (by norm_num)
    TerminalReset.S c_exchange c_left c_right hc hl hr 22 21
  have hkernel := kernelOfCosted_riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
    TerminalReset.S c_exchange c_left c_right hc hl hr 22 21
  rw [leftRightsComposite_eq_correctedU] at hkernel
  exact ⟨hcost, hkernel, TerminalReset.terminal_22_21_anyDeck d⟩

/-! ## Direct execution (the apply-pointMass form)

The certificates state the TV of the *run then corrected kernel* form
(`FiniteKernel.apply (FiniteKernel.run S 3 μ) (PAK correctedU)`).  The schedule
itself is an *operational* object: three `S` kernel steps then the costed
16+16 / 22+21 composite.  These corollaries close the same bounds in the
direct-execution form — `FiniteKernel.apply (pointMass d) (kernelOfCosted schedule)` —
by the `apply`/`comp` chain (`apply (pointMass d) (comp S (comp S (comp S X)))` =
`apply (run S 3 (pointMass d)) X`) and `kernelOfCosted_riffleSchedule`. -/

/-- **The 3-exchange execution identity.** Applying the 3-`S`-then-final-kernel
composition to a deterministic start is the same as running `S` for 3 steps and
applying the final kernel once. -/
private theorem apply_comp_S3_eq_apply_run_S3 (d : Deck 99) (X : FiniteKernel (Deck 99) (Deck 99)) :
    FiniteKernel.apply (Dist.pointMass d)
        (FiniteKernel.comp TerminalReset.S (FiniteKernel.comp TerminalReset.S
          (FiniteKernel.comp TerminalReset.S X))) =
      FiniteKernel.apply (FiniteKernel.run TerminalReset.S 3 (Dist.pointMass d)) X := by
  rw [← FiniteKernel.apply_comp, ← FiniteKernel.apply_comp, ← FiniteKernel.apply_comp]
  rw [FiniteKernel.run_succ, FiniteKernel.run_succ, FiniteKernel.run_succ]
  rfl

/-- **Direct execution — 16+16.** Applying the costed 16+16 (32-riffle) composite
kernel to a deterministic 99-card start lands within total variation `< 1/1000`
of the uniform deck — the direct-execution form of the 16+16 exact-TV
certificate (`TerminalReset.terminal_16_16_anyDeck`). -/
theorem riffleSchedule_16_16_direct_apply_tv_lt (d : Deck 99)
    (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (kernelOfCosted (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
          TerminalReset.S c_exchange c_left c_right hc hl hr 16 16)))
      (GSR.uniformDist (Deck 99)) < (1 : Rat) / 1000 := by
  rw [kernelOfCosted_riffleSchedule, leftRightsComposite_eq_correctedU,
    rhoRoundFiniteCorrectedU_eq_rhoRoundFiniteCorrected]
  rw [apply_comp_S3_eq_apply_run_S3]
  exact TerminalReset.terminal_16_16_anyDeck d

/-- **Direct execution — 22+21 (43-riffle).** The same direct-execution form for
the 22+21 schedule — the 43-riffle specialization of the A3 certificate, closed
by the same `apply`/`comp` chain. -/
theorem riffleSchedule_22_21_direct_apply_tv_lt (d : Deck 99)
    (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (kernelOfCosted (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
          TerminalReset.S c_exchange c_left c_right hc hl hr 22 21)))
      (GSR.uniformDist (Deck 99)) < (1 : Rat) / 1000 := by
  rw [kernelOfCosted_riffleSchedule, leftRightsComposite_eq_correctedU]
  rw [apply_comp_S3_eq_apply_run_S3]
  exact TerminalReset.terminal_22_21_anyDeck d

/-- **L1 — the explicit 16+16 (32-riffle) operational schedule.** Three literal
exchanges (`TerminalReset.S`), then 16 left riffles (left pile of size 50,
`2^16` labels) then 16 right riffles (right pile of size 49, `2^16` labels).
The schedule's kernel is the 3-exchange composition of the single 16+16 corrected
finite kernel (the A4 orientation-corrected law), its cost export is
`3 * c_exchange + (16 * c_left + 16 * c_right)`, and the terminal TV — in the
direct-execution form — is `< 1/1000` for **every deterministic 99-card start**. -/
theorem riffleSchedule_16_16_cost_and_certificate (d : Deck 99)
    (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    CostedKernel.protocolCost
        (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
          TerminalReset.S c_exchange c_left c_right hc hl hr 16 16) =
      3 * c_exchange + (16 * c_left + 16 * c_right) ∧
    kernelOfCosted
        (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
          TerminalReset.S c_exchange c_left c_right hc hl hr 16 16) =
      FiniteKernel.comp TerminalReset.S
        (FiniteKernel.comp TerminalReset.S (FiniteKernel.comp TerminalReset.S
          (FiniteDeck.permutationActionKernel (rhoRoundFiniteCorrected 99 50
            (by norm_num) (by norm_num) (by norm_num) (2 ^ 16)
            (by norm_num))))) ∧
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (kernelOfCosted (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
          TerminalReset.S c_exchange c_left c_right hc hl hr 16 16)))
      (GSR.uniformDist (Deck 99)) < (1 : Rat) / 1000 := by
  have hcost := riffleSchedule_cost 99 50 (by norm_num) (by norm_num) (by norm_num)
    TerminalReset.S c_exchange c_left c_right hc hl hr 16 16
  have hkernel := kernelOfCosted_riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
    TerminalReset.S c_exchange c_left c_right hc hl hr 16 16
  rw [leftRightsComposite_eq_correctedU,
    rhoRoundFiniteCorrectedU_eq_rhoRoundFiniteCorrected] at hkernel
  exact ⟨hcost, hkernel, riffleSchedule_16_16_direct_apply_tv_lt d c_exchange c_left c_right hc hl hr⟩

end RiffleSchedule
end FiniteDeck
end Shufflemath
