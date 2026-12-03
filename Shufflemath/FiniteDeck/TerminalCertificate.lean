module

public import Shufflemath.FiniteDeck.PhysicalProtocol
public import Shufflemath.FiniteDeck.IdealResetBridge

@[expose] public section

/-!
# The generic terminal certificate (bounded-closure guide §1)

Assembles the physical protocol's total TV bound — the allocation-level
marginal TV on top of the per-pile collision telescope — from two existing
TV bounds:

* `physicalPileProtocol_tv_le_telescopeBound_powerTwo` — the physical protocol
  is within the telescope bound of the ideal protocol (every start law);
* `pileIdealProtocol_eq_reset` + `apply_sourceIdealResetKernel_tv_eq_marginal_tv` —
  the ideal protocol's marginal law is the fiber marginal.

The result is a uniform-target bound of the form
`Dist.tv (apply μ F) U ≤ telescope + Dist.tv (μ.map O) (marginalLaw O)`,
where `U := GSR.uniformDist (Deck N)` and `O := obsAlloc P hP` at the block
partition. No cap-stone terms are needed.
-/

namespace Shufflemath
namespace FiniteDeck

/-- The generic terminal certificate: for every start law `μ`, the physical
`t i`-binary-riffle protocol is within the collision telescope plus the
marginal TV of the start law. -/
theorem physicalPileProtocol_tv_le_telescopeBound_add_marginal (N p : Nat)
    (n : Fin p → Nat) (hsum : (∑ k, n k) = N) (t : Fin p → Nat) (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ
        (physicalPileProtocol N p n hsum (fun i => 2 ^ t i) (fun i => by positivity)))
      (GSR.uniformDist (Deck N)) ≤
      pileTelescopeBound p n (fun i => 2 ^ t i) +
        Dist.tv (μ.map (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
          (FiberDisintegration.marginalLaw (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))) := by
  have hfirst := physicalPileProtocol_tv_le_telescopeBound_powerTwo N p n hsum t μ
  have hsecond :
      Dist.tv (FiniteKernel.apply μ (pileIdealProtocol N p n hsum)) (GSR.uniformDist (Deck N)) =
        Dist.tv (μ.map (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
          (FiberDisintegration.marginalLaw (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))) := by
    rw [pileIdealProtocol_eq_reset N p n hsum]
    exact apply_sourceIdealResetKernel_tv_eq_marginal_tv N p
      (blockCap N p n) (blockIsPartition N p n hsum) μ
  calc Dist.tv (FiniteKernel.apply μ
          (physicalPileProtocol N p n hsum (fun i => 2 ^ t i) (fun i => by positivity)))
        (GSR.uniformDist (Deck N)) ≤
        Dist.tv (FiniteKernel.apply μ
            (physicalPileProtocol N p n hsum (fun i => 2 ^ t i) (fun i => by positivity)))
          (FiniteKernel.apply μ (pileIdealProtocol N p n hsum)) +
          Dist.tv (FiniteKernel.apply μ (pileIdealProtocol N p n hsum))
            (GSR.uniformDist (Deck N)) :=
        Dist.tv_triangle _ _ _
    _ = Dist.tv (FiniteKernel.apply μ
          (physicalPileProtocol N p n hsum (fun i => 2 ^ t i) (fun i => by positivity)))
          (FiniteKernel.apply μ (pileIdealProtocol N p n hsum)) +
          Dist.tv (μ.map (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
            (FiberDisintegration.marginalLaw (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))) := by
        rw [hsecond]
    _ ≤ pileTelescopeBound p n (fun i => 2 ^ t i) +
          Dist.tv (μ.map (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
            (FiberDisintegration.marginalLaw (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))) :=
        add_le_add_left hfirst _

/-- The prefix-of-arbitrary-costed-ops form of the generic terminal certificate:
`kernelOfCosted (pre ++ post) = comp (kernelOfCosted pre) (kernelOfCosted post)`. -/
theorem kernelOfCosted_append {N : Nat} (pre post : List (CostedKernel (Deck N))) :
    ProtocolCertificate.kernelOfCosted (pre ++ post) =
      FiniteKernel.comp (ProtocolCertificate.kernelOfCosted pre)
        (ProtocolCertificate.kernelOfCosted post) := by
  induction pre with
  | nil =>
    simp [ProtocolCertificate.kernelOfCosted_nil]
  | cons K pre' preih =>
    rw [List.cons_append, ProtocolCertificate.kernelOfCosted_cons]
    rw [preih]
    rw [← FiniteKernel.comp_assoc]
    rw [ProtocolCertificate.kernelOfCosted_cons]

/-- Apply the generic terminal theorem to `apply μ (kernelOfCosted pre)`: the
physical protocol prefix (arbitrary declared operations) followed by the
`t i`-riffle terminal, with the collision telescope plus marginal TV bound. -/
theorem physicalPrefix_tv_le_telescopeBound_add_marginal (N p : Nat)
    (n : Fin p → Nat) (hsum : (∑ k, n k) = N) (t : Fin p → Nat)
    (pre : List (CostedKernel (Deck N))) (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply (FiniteKernel.apply μ (ProtocolCertificate.kernelOfCosted pre))
        (physicalPileProtocol N p n hsum (fun i => 2 ^ t i) (fun i => by positivity)))
      (GSR.uniformDist (Deck N)) ≤
      pileTelescopeBound p n (fun i => 2 ^ t i) +
        Dist.tv ((FiniteKernel.apply μ (ProtocolCertificate.kernelOfCosted pre)).map
          (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
          (FiberDisintegration.marginalLaw (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))) :=
  physicalPileProtocol_tv_le_telescopeBound_add_marginal N p n hsum t
    (FiniteKernel.apply μ (ProtocolCertificate.kernelOfCosted pre))

end Shufflemath.FiniteDeck
