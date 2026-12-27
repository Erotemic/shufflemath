module

public import Shufflemath.HumanTime.ManyHands
public import Shufflemath.HumanTime.PilePlans

@[expose] public section

/-!
# Repricing a mixing bound with a different physical deal

The rate used by `hands_factor` only depends on the table. A script that cuts
each source once per outgoing packet can use that same rate, with its own
checked counts of cuts, stacks and carries.
-/

namespace Shufflemath.HumanTime.PilePlans

open FiniteDeck

/-- Apply a power bound to a checked deal. The passes of each phase can
be chosen separately. Only the number of routes enters the power bound. -/
theorem Fits.reaches_of_powers {N cap p : ℕ} {n pl source : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {v : ℚ}
    (F : Fits N p n pl T source v) {a t z : ℕ × ℕ × ℕ × ℕ}
    (go : Goes N cap p n T Action.tallyOf a t z)
    {r : Fin p → ℕ} {rs : List (Fin p → ℕ)} (pos : 0 < rs.length)
    {d ε : ℚ} (d0 : 0 ≤ d)
    (hd : ∀ {u : Fin N → Fin p} {κ : Equiv.Perm (Fin N)} (hκ : κ * κ = 1),
      (∀ i, room u i = n i) → (∀ i j, room (fun x => (u (κ x), u x)) (i, j) = T i j) →
      powers (round_fair (u := u) hκ).symmetric (2 * rs.length) ≤ ((2 * d) ^ 2 : ℚ))
    (tv : d + ((r :: rs).map (sweepTV (sizes p n))).sum ≤ ε) :
    (script p n T r rs).Reaches cap N ε
      (a + (((r :: rs).map (phaseSum Action.tallyOf (slot p) (full p n))).sum + rs.length • t + z)) := by
  obtain ⟨K, hK, D⟩ := F.exists_deals
  obtain ⟨h, sum⟩ := (go.start_runs.append (deals_run
    (fun u => by rw [F.full_slot]; exact ⟨F.two u, go.small u⟩) go.route_runs go.finish_runs r rs)).plays
    Script.tally_lens go.one
  have mix : Mixes F.size K fun k => if k = rs.length then d else 1 := by
    refine mixes_of_round (u := F.pile) F.size F.pile_posn (F.involution hK) fun k => ?_
    by_cases hk : k = rs.length
    · subst k
      refine Or.inr ⟨pos, ?_⟩
      rw [ite_eq_left rfl]
      have pw := hd (F.involution hK) (F.room_pile hK) (F.room_pairs hK)
      push_cast at pw
      have d0 : (0 : ℝ) ≤ d := by exact_mod_cast d0
      have := Real.sqrt_le_iff.mpr ⟨by linarith, pw⟩
      linarith
    · left; simp [hk]
  refine ⟨h, (D.tv_le_sum F.size (fun u => two_pos.trans_le (F.two u)) mix h).trans ?_, sum⟩
  rw [ite_eq_left rfl]
  exact Rat.cast_le.mpr tv

end Shufflemath.HumanTime.PilePlans
