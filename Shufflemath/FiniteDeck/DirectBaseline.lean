module

public import Shufflemath.FiniteDeck.RiffleSchedule
public import Shufflemath.FiniteDeck.RelabelInvariance
public import Shufflemath.FiniteDeck.EulerianBridge

public meta import Shufflemath.FiniteDeck.ExactTV

@[expose] public section

namespace Shufflemath
namespace FiniteDeck
namespace DirectBaseline

/-!
# The direct 99-card full-deck binary-riffle baseline (guide §1.3)

A genuine *candidate*, not a reference relabel: the direct full-deck binary-riffle
schedule is the `t`-fold iterated full-deck binary stable sort — the alphabet-`2^t`
pullback stable-sort kernel — with cost `t * c_full` and exact TV
`(localTVNum N (2^t) : Rat) / localTVDen N (2^t)` from any deterministic start.

* `fullDeckBinaryRiffleKernel` / `directBaselineSchedule` — the costed schedule.
* `directBaselineSchedule_cost` / `directBaselineSchedule_kernel` — the scalar
  cost export (`t * c_full`) and the `compPow` kernel identity.
* `directBaselineSchedule_kernel_eq_pak` — the kernel is exactly the
  `2^t`-alphabet pullback action kernel (via `BinaryStableSort.compPow_pullLaw`).
* `directBaseline_execution_tv` — the headline operational statement: the TV of
  the actual kernel from **any** deterministic start equals the closed scalar
  exact-TV value of the `2^t`-label full-deck pullback law.  Proof is through
  the relabel bijection (`RelabelInvariance.tv_bijective_invariance` +
  `uniformDeck_relabel_invariant`): pushing through the same bijection leaves TV
  invariant, and the uniform law is fixed by it — so the execution TV is the
  law-level `Dist.tv`, which `localTV_eq_tv_pullLaw` recasts as
  `localTVNum/localTVDen`.  No 99! enumeration anywhere.
* `directBaseline_99_17_certified` — at N=99, `t = 17` certify strict `< 1/1000`.
* `directBaseline_99_16_fails` — at N=99, `t = 16` fails (`1/1000 ≤ TV`).  Together
  with the t=17 strict bound this certifies the first-passing t is 17 (TV of the
  exact scalar family is checked at the boundary; the exact evaluator has no
  t≤16 shortcut — both boundary facts are closed native_decide checks).
* `directBaseline_17_cost_lt_terminal` — the direct certificate beats the
  terminal 32-riffle certificate exactly when `17 * c_full < 3 * c_exchange +
  (16 * c_left + 16 * c_right)` (equality is a tie) — the guide's
  direct-vs-terminal comparison.

The `N = 0` edge case (identity kernel, TV 0) is a separate degenerate branch with
no `0 < N` hypothesis; it is intentionally not a new theorem here.
-/

open FiniteDeck ProtocolCertificate

/-- **The full-deck binary-riffle kernel.**  One alphabet-2 binary stable sort
on the full deck — the direct baseline's step kernel. -/
noncomputable def fullDeckBinaryRiffleKernel (N : Nat) (hn : 0 < N) :
    FiniteKernel (Deck N) (Deck N) :=
  permutationActionKernel (BinaryStableSort.pullLaw N 2 (by norm_num) hn)

/-- The direct-baseline costed schedule: `t` full-deck binary-riffle steps,
each costing `c_full`. -/
noncomputable def directBaselineSchedule (N : Nat) (hn : 0 < N) (c_full : Rat)
    (hc : 0 ≤ c_full) (t : Nat) : List (CostedKernel (Deck N)) :=
  List.replicate t ⟨fullDeckBinaryRiffleKernel N hn, c_full, hc⟩

/-- **The cost export of the direct baseline.** -/
theorem directBaselineSchedule_cost (N : Nat) (hn : 0 < N) (c_full : Rat)
    (hc : 0 ≤ c_full) (t : Nat) :
    CostedKernel.protocolCost (directBaselineSchedule N hn c_full hc t) =
      t * c_full := by
  unfold directBaselineSchedule CostedKernel.protocolCost
  simp only [List.map_replicate, List.sum_replicate]
  ring

/-- `comp K (compPow K n) = compPow K (n + 1)`. -/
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

/-- **The `t`-fold deck kernel of the direct baseline.**  `compList` of `t`
replicas of the same kernel is the `t`-fold `compPow`. -/
theorem directBaselineSchedule_kernel (N : Nat) (hn : 0 < N) (c_full : Rat)
    (hc : 0 ≤ c_full) (t : Nat) :
    kernelOfCosted (directBaselineSchedule N hn c_full hc t) =
      FiniteKernel.compPow (fullDeckBinaryRiffleKernel N hn) t := by
  unfold directBaselineSchedule kernelOfCosted
  simp only [List.map_replicate]
  induction t with
  | zero =>
    simp [compList, FiniteKernel.compPow_zero]
  | succ t ih =>
    show compList (List.replicate (t + 1) (fullDeckBinaryRiffleKernel N hn)) = _
    rw [List.replicate_succ, compList_cons, ih]
    exact comp_compPow (fullDeckBinaryRiffleKernel N hn) t

/-- **The direct-baseline kernel is the `2^t`-alphabet pullback kernel.** -/
theorem directBaselineSchedule_kernel_eq_pak (N : Nat) (hn : 0 < N) (c_full : Rat)
    (hc : 0 ≤ c_full) (t : Nat) :
    kernelOfCosted (directBaselineSchedule N hn c_full hc t) =
      permutationActionKernel (BinaryStableSort.pullLaw N (2 ^ t) (by positivity) hn) := by
  rw [directBaselineSchedule_kernel]
  exact BinaryStableSort.compPow_pullLaw N hn t

/-- **The headline execution TV of the direct baseline.**  The actual costed
schedule applied to any deterministic `d` has exact TV equal to the closed
scalar `(localTVNum N (2^t) : Rat) / localTVDen N (2^t)` — the decomposition
through the relabel bijection (`RelabelInvariance.tv_bijective_invariance` +
`uniformDeck_relabel_invariant`). -/
theorem directBaseline_execution_tv (N : Nat) (hn : 0 < N) (c_full : Rat)
    (hc : 0 ≤ c_full) (t : Nat) (d : Deck N) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (kernelOfCosted (directBaselineSchedule N hn c_full hc t)))
        (GSR.uniformDist (Deck N)) =
      (localTVNum N (2 ^ t) : Rat) / localTVDen N (2 ^ t) := by
  rw [directBaselineSchedule_kernel_eq_pak, FiniteKernel.apply_pointMass]
  have hTv : Dist.tv
      ((BinaryStableSort.pullLaw N (2 ^ t) (by positivity) hn).map
        (fun p => Equiv.trans p d))
      (GSR.uniformDist (Deck N)) =
      Dist.tv (BinaryStableSort.pullLaw N (2 ^ t) (by positivity) hn)
        (GSR.uniformDist (Deck N)) := by
    have h := tv_bijective_invariance (relabel_equiv d)
      (BinaryStableSort.pullLaw N (2 ^ t) (by positivity) hn) (GSR.uniformDist (Deck N))
    rw [show (relabel_equiv d).toFun = (fun p : Deck N => Equiv.trans p d) from rfl] at h
    rw [uniformDeck_relabel_invariant N d] at h
    exact h
  show Dist.tv ((permutationActionKernel
      (BinaryStableSort.pullLaw N (2 ^ t) (by positivity) hn)) d)
      (GSR.uniformDist (Deck N)) = _
  rw [show (permutationActionKernel
      (BinaryStableSort.pullLaw N (2 ^ t) (by positivity) hn)) d =
      (BinaryStableSort.pullLaw N (2 ^ t) (by positivity) hn).map
        (fun p => Equiv.trans p d) from rfl]
  rw [hTv]
  exact (localTV_eq_tv_pullLaw N (2 ^ t) (by positivity) hn).symm

/-- **The 17-riffle direct certificate.**  At N=99, the direct schedule with
17 binary riffles lands within `< 1/1000` TV of the uniform deck from any
deterministic start — a closed scalar `native_decide` check on the exact-TV
value (never the deck permutation type). -/
theorem directBaseline_99_17_certified (d : Deck 99) (c_full : Rat) (hc : 0 ≤ c_full) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (kernelOfCosted (directBaselineSchedule 99 (by norm_num) c_full hc 17)))
        (GSR.uniformDist (Deck 99)) < (1 : Rat) / 1000 := by
  rw [directBaseline_execution_tv]
  native_decide

/-- **t=16 fails the direct certificate.**  At N=99, the 16-riffle direct
schedule lands at TV at least `1/1000` from any deterministic start — t=17 is
the first direct-baseline t that certifies the threshold. -/
theorem directBaseline_99_16_fails (d : Deck 99) (c_full : Rat) (hc : 0 ≤ c_full) :
    (1 : Rat) / 1000 ≤
      Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (kernelOfCosted (directBaselineSchedule 99 (by norm_num) c_full hc 16)))
        (GSR.uniformDist (Deck 99)) := by
  rw [directBaseline_execution_tv]
  native_decide

/-- **When the direct baseline beats the 32-riffle terminal certificate.**  The
direct certificate is strictly cheaper exactly when
`17 * c_full < 3 * c_exchange + (16 * c_left + 16 * c_right)`; at equality it is
a tie. -/
theorem directBaseline_17_cost_lt_terminal (c_full c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_full) (hcE : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right)
    (h : 17 * c_full < 3 * c_exchange + (16 * c_left + 16 * c_right)) :
    CostedKernel.protocolCost (directBaselineSchedule 99 (by norm_num) c_full hc 17) <
      CostedKernel.protocolCost (RiffleSchedule.riffleSchedule 99 50
        (by norm_num) (by norm_num) (by norm_num)
        TerminalReset.S c_exchange c_left c_right hcE hl hr 16 16) := by
  rw [directBaselineSchedule_cost, RiffleSchedule.riffleSchedule_cost]
  exact h

end DirectBaseline
end FiniteDeck
end Shufflemath
