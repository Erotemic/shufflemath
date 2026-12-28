module

public import Shufflemath.HumanTime.MiddleTransport

@[expose] public section

/-! # From the physical exchange to a joint test on the final orders -/

namespace Shufflemath.HumanTime.InputPacket

open Equiv Finset FiniteDeck

variable {N m t u : ℕ} (hs : ∑ i, caps N m i = N)

/-- The action of two local orders on the whole deck. -/
noncomputable def together (p : Pair m (N-m)) : Perm (Fin N) :=
  pile hs 0 p.1 * pile hs 1 p.2

lemma together_mul (hm : m ≤ N) (p q : Pair m (N-m)) :
    together hs (p*q) = together hs p * together hs q := by
  have comm : ∀ y x, pile hs 0 y * pile hs 1 x = pile hs 1 x * pile hs 0 y :=
    embed_comm hs hm
  simp only [together,Prod.fst_mul,Prod.snd_mul,map_mul,mul_assoc]
  rw [← mul_assoc (pile hs 0 q.1),comm _ p.2,mul_assoc]

lemma phase_joint (r : ℕ) (σ : Deck N) (g : Deck N → ℝ) :
    ex (phaseKernel hs (r,r) σ) g =
      avg fun p => joint m (N-m) r p * g (σ * together hs p) := by
  rw [phase_reorder,avg_prod_type]
  simp only [joint,together,reorder,← avg_mul,mul_assoc]
  rfl

lemma ideal_joint (σ : Deck N) (g : Deck N → ℝ) :
    ex (pileIdealProtocol N 2 (caps N m) hs σ) g =
      avg fun p => g (σ * together hs p) := by
  rw [ideal_evenly,avg_prod_type]
  simp only [together,mixPile,reorder,one_mul,mul_assoc]
  rfl

variable (sa : ∑ i, caps m t i = m) (sb : ∑ i, caps (N-m) u i = N-m)

/-- Translate a pair of uniform output position maps to the pair of
forward orders used in the actual last batch. -/
lemma finish_test (hm : m ≤ N) (c : ℕ) (σ : Deck N) (g : Deck N → ℝ)
    (y : Orders m t × Orders (N-m) u) :
    (avg fun z => tensorKernel (finish sa c) (finish sb c) y z *
      g (σ * together hs z⁻¹)) =
    ex (phaseKernel hs (c,c) (σ * together hs (act sa y.1,act sb y.2))) g := by
  let a : Pair m (N-m) := (act sa y.1,act sb y.2)
  let e := (Equiv.mulLeft a).trans (Equiv.inv _)
  have weight (z) : tensorKernel (finish sa c) (finish sb c) y z = joint m (N-m) c (z*a)⁻¹ := rfl
  rw [phase_joint,← avg_equiv e (fun z => tensorKernel (finish sa c) (finish sb c) y z *
    g (σ * together hs z⁻¹))]
  congr 1
  funext p
  rw [weight,show e p = (a*p)⁻¹ from rfl,inv_inv,together_mul hs hm,mul_inv_rev,
    inv_inv,inv_mul_cancel_left,mul_assoc]

/-- It suffices that internal permutations can cross the exchange T
by reindexing their four packet coordinates. -/
theorem exchange_bound (hm : m < N) (h0 : 0 < m) (ht : t ≤ m) (hu : u ≤ N-m)
    (T : Perm (Fin N)) (e : Perm (Orders m t × Orders (N-m) u))
    (cross : ∀ y, together hs (routing sa sb e y) * T =
      T * together hs (act sa y.1,act sb y.2))
    {W Z M : ℚ} {c r : ℕ}
    (bounds : MomentBound (tensorKernel (finish sa c) (finish sb c)) W Z)
    (hm0 : 0 ≤ M) (cost : budget m (N-m) t u r W Z ≤ (2*M)^2)
    {g : Deck N → ℝ} (hg : Within 1 g) (σ : Deck N) :
    let G := fun τ => ex (phaseKernel hs (c,c) (τ * T)) g
    |ex (phaseKernel hs (r,r) σ) G -
      ex (pileIdealProtocol N 2 (caps N m) hs σ) G| ≤ (M : ℝ) := by
  dsimp only
  rw [phase_joint,ideal_joint]
  refine middle_transport sa sb h0 (by omega) ht hu e bounds hm0 cost _
    (fun p => g (σ * together hs p.1 * T * together hs p.2⁻¹)) (hg.comp _) ?_
  intro p y
  rw [finish_test hs sa sb hm.le c (σ * together hs p * T) g y,together_mul hs hm.le]
  simp only [mul_assoc,cross]

end Shufflemath.HumanTime.InputPacket
