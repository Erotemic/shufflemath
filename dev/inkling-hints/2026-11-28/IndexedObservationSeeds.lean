module

public import Shufflemath.IndexedRun

@[expose] public section

namespace Shufflemath.Nov28Seeds

-- UNCOMPILED CANDIDATES. No Fintype/DecidableEq on an entire raw histogram space.
open FiniteKernel

 theorem apply_det_support_seed {X Y : Type*} (mu : Dist X) (f : X → Y) :
    apply mu (deterministic f) = mu.map f := by
  change (mu.map (deterministic f)).join = mu.map f
  have h := map_det_join_eq_map mu (fun x : X => x) f
  -- If map_id expects `id`, `change` the function to id before simp.
  simpa only [Convexity.StdSimplex.map_id] using h

 theorem indexed_observe_seed {X Y : Nat → Type*}
    (K : (t : Nat) → FiniteKernel (X t) (X (Nat.succ t)))
    (Q : (t : Nat) → FiniteKernel (Y t) (Y (Nat.succ t)))
    (f : (t : Nat) → X t → Y t)
    (hsq : ∀ t, comp (K t) (deterministic (f (Nat.succ t))) =
      comp (deterministic (f t)) (Q t))
    (mu : Dist (X 0)) (t : Nat) :
    (indexedRun K mu t).map (f t) = indexedRun Q (mu.map (f 0)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let nu := indexedRun K mu t
    calc
      (indexedRun K mu (Nat.succ t)).map (f (Nat.succ t)) =
          (apply nu (K t)).map (f (Nat.succ t)) := rfl
      _ = apply (apply nu (K t)) (deterministic (f (Nat.succ t))) :=
        (apply_det_support_seed _ _).symm
      _ = apply nu (comp (K t) (deterministic (f (Nat.succ t)))) := apply_comp _ _ _
      _ = apply nu (comp (deterministic (f t)) (Q t)) := congrArg (apply nu) (hsq t)
      _ = apply (apply nu (deterministic (f t))) (Q t) := (apply_comp _ _ _).symm
      _ = apply (nu.map (f t)) (Q t) := congrArg (fun z => apply z (Q t)) (apply_det_support_seed _ _)
      _ = indexedRun Q (mu.map (f 0)) (Nat.succ t) := by
        rw [indexedRun_succ]
        exact congrArg (fun z => apply z (Q t)) ih

-- For deterministic ordered draws, the hypothesis hsq with unordered owner
-- is FALSE. Apply this theorem only for a genuinely lumpable operation, or
-- compare a reference schedule which includes the uniform fiber reset.

end Shufflemath.Nov28Seeds
