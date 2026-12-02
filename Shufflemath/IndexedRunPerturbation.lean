module

public import Shufflemath.IndexedRun
public import Shufflemath.Perturbation

@[expose] public section

/-!
# Heterogeneous run perturbation

Two step sequences over the same varying-carrier schedule differ by at most the
`t`-step weighted sum of per-step discrepancies, damped by the Dobrushin
coefficient of every later step (the heterogeneous weighted telescope). For the
transfer schedules of `FiniteDeck/IndexedTransfer`, this turns the one-step
transfer kernel discrepancy into a whole-schedule bound — no homogeneous
"run K t" required.

Additionally, the kernel-level form of the heterogeneous composite:
running from a point mass through an `indexedKernel` is exactly running the
heterogeneous step sequence — `apply mu (indexedKernel step t) = indexedRun step mu t`.
-/

namespace Shufflemath

variable {X : Nat → Type*}

/-- The weighted telescope bound for a time-varying kernel sequence: the
per-step discrepancy `Δ i` damped by the Dobrushin coefficient of every
later step `d i`. Defined recursively because the carrier changes at each
step, so there is no fixed-length product to take. -/
noncomputable def indexedTelescope (d Δ : (t : Nat) → Rat) : Nat → Rat
  | 0 => 0
  | t + 1 => indexedTelescope d Δ t * d t + Δ t

/-- One-step bound for the difference of two runs of the same schedule:
the TV after one more step is at most the previous TV damped by the Dobrushin
coefficient of the step at time `t`, plus the discrepancy between the two
step kernels at time `t`. -/
theorem indexedRun_tv_succ_le
    (stepA stepB : (t : Nat) → FiniteKernel (X t) (X (Nat.succ t)))
    [instX : ∀ t, Fintype (X t)] [instD : ∀ t, DecidableEq (X t)] [_instNE : ∀ t, Nonempty (X t)]
    (μ : Dist (X 0)) (t : Nat) :
    Dist.tv (indexedRun stepA μ (Nat.succ t)) (indexedRun stepB μ (Nat.succ t)) ≤
      Dobrushin.dobrushinCoeff (stepA t) * Dist.tv (indexedRun stepA μ t) (indexedRun stepB μ t)
        + kernelDiscrepancy (stepA t) (stepB t) := by
  simp only [indexedRun_succ]
  have hTV1 : Dist.tv (FiniteKernel.apply (indexedRun stepA μ t) (stepA t))
      (FiniteKernel.apply (indexedRun stepB μ t) (stepA t)) ≤
      Dobrushin.dobrushinCoeff (stepA t) * Dist.tv (indexedRun stepA μ t) (indexedRun stepB μ t) :=
    Dobrushin.dobrushin_contraction (stepA t) (indexedRun stepA μ t) (indexedRun stepB μ t)
  have hTV2 : Dist.tv (FiniteKernel.apply (indexedRun stepB μ t) (stepA t))
      (FiniteKernel.apply (indexedRun stepB μ t) (stepB t)) ≤
      kernelDiscrepancy (stepA t) (stepB t) :=
    apply_discrepancy_bound (stepA t) (stepB t) (indexedRun stepB μ t)
  exact Dist.tv_triangle _ _ _ |>.trans (add_le_add hTV1 hTV2)

/-- The heterogeneous weighted-telescope bound for the exact run: two
step sequences over the same varying-carrier schedule differ by at most the
`t`-step weighted sum of per-step discrepancies. -/
theorem indexedRun_tv_le_indexedTelescope
    (stepA stepB : (t : Nat) → FiniteKernel (X t) (X (Nat.succ t)))
    [instX : ∀ t, Fintype (X t)] [instD : ∀ t, DecidableEq (X t)] [_instNE : ∀ t, Nonempty (X t)]
    (μ : Dist (X 0)) (t : Nat) :
    Dist.tv (indexedRun stepA μ t) (indexedRun stepB μ t) ≤
      indexedTelescope (fun i => Dobrushin.dobrushinCoeff (stepA i)) (fun i => kernelDiscrepancy (stepA i) (stepB i)) t := by
  induction t with
  | zero => simp [indexedTelescope]
  | succ t ih =>
    have hstep := indexedRun_tv_succ_le stepA stepB μ t
    calc Dist.tv (indexedRun stepA μ (Nat.succ t)) (indexedRun stepB μ (Nat.succ t))
        ≤ Dobrushin.dobrushinCoeff (stepA t) * Dist.tv (indexedRun stepA μ t) (indexedRun stepB μ t)
          + kernelDiscrepancy (stepA t) (stepB t) := hstep
      _ ≤ Dobrushin.dobrushinCoeff (stepA t) * indexedTelescope
            (fun i => Dobrushin.dobrushinCoeff (stepA i)) (fun i => kernelDiscrepancy (stepA i) (stepB i)) t
          + kernelDiscrepancy (stepA t) (stepB t) :=
            add_le_add
              (mul_le_mul_of_nonneg_left ih (Dobrushin.dobrushinCoeff_nonneg (stepA t)))
              (le_refl _)
      _ = indexedTelescope (fun i => Dobrushin.dobrushinCoeff (stepA i))
            (fun i => kernelDiscrepancy (stepA i) (stepB i)) (Nat.succ t) := by
            rw [indexedTelescope]
            ring

/-- Running from a point mass and extending the composite kernel equals running
the heterogeneous composite kernel: `apply mu (indexedKernel step t) = indexedRun step mu t`.
This is the kernel-level form of the heterogeneous composite — no dependent
inductive family needed anywhere. -/
theorem apply_indexedKernel (step : (t : Nat) → FiniteKernel (X t) (X (Nat.succ t)))
    [instX : ∀ t, Fintype (X t)] [instD : ∀ t, DecidableEq (X t)] [_instNE : ∀ t, Nonempty (X t)]
    (μ : Dist (X 0)) (t : Nat) :
    FiniteKernel.apply μ (indexedKernel step t) = indexedRun step μ t := by
  induction t generalizing μ with
  | zero =>
    show FiniteKernel.apply μ (FiniteKernel.identity : FiniteKernel (X 0) (X 0)) = μ
    exact FiniteKernel.apply_id_left μ
  | succ t ih =>
    have instX0 : Fintype (X 0) := instX 0
    have instXD : DecidableEq (X 0) := instD 0
    have instXt : Fintype (X t) := instX t
    have instDXt : DecidableEq (X t) := instD t
    have instXt1 : Fintype (X (Nat.succ t)) := instX (Nat.succ t)
    have instXDXt : DecidableEq (X (Nat.succ t)) := instD (Nat.succ t)
    ext z
    simp only [indexedRun_succ]
    show Dist.mass (FiniteKernel.apply μ (indexedKernel step (Nat.succ t))) z =
      Dist.mass (FiniteKernel.apply (indexedRun step μ t) (step t)) z
    rw [FiniteKernel.apply_mass, FiniteKernel.apply_mass]
    have hIH : ∀ x : X 0, indexedRun step (Dist.pointMass x) t = (indexedKernel step t) x := by
      intro x
      have h := ih (Dist.pointMass x)
      rw [FiniteKernel.apply_pointMass] at h
      exact h.symm
    have hmass : ∀ x : X 0, Dist.mass (indexedKernel step (Nat.succ t) x) z =
        ∑ y, Dist.mass ((indexedKernel step t) x) y * Dist.mass (step t y) z := by
      intro x
      show Dist.mass (indexedRun step (Dist.pointMass x) (Nat.succ t)) z = _
      rw [indexedRun_succ, FiniteKernel.apply_mass, hIH x]
    simp only [hmass]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← ih, FiniteKernel.apply_mass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring

end Shufflemath
