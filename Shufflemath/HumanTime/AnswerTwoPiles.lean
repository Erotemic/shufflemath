module

public import Shufflemath.HumanTime.Answer
public import Shufflemath.HumanTime.UpperBound
public import Shufflemath.HumanTime.SharpSwaps

@[expose] public section

/-!
# Answers for every deck in two piles

No catalogue is needed: `two_piles_work` holds for every deck, hand, split and number of riffles, and asks only for numbers that the kernel
finds: how far the riffles leave each pile from uniform, and the ideal exchanges the deck.
-/

namespace Shufflemath.HumanTime

open FiniteDeck

/-- `e` bounds both errors of a phase: in full, and in slices of uniform order. -/
def PhaseBelow (N m : ℕ) (v : ℚ) (r : ℕ × ℕ) (e : ℚ × ℚ) : Prop := phaseTV N m r ≤ e.1 ∧ phaseSlicedTV N m v r ≤ e.2

instance (N m : ℕ) (v : ℚ) (r : ℕ × ℕ) (e : ℚ × ℚ) : Decidable (PhaseBelow N m v r e) := inferInstanceAs (Decidable (_ ∧ _))

/-- Bounds for two, three, ... exchanges. -/
def fromTwo (L : List ℚ) : ℕ → ℚ
  | 0 | 1 => 1
  | n + 2 => L.getD n 1

/-- Bounds `L` on the distance of two, three, ... ideal exchanges. -/
def ChainsBelow (N m k W : ℕ) (L : List ℚ) : Prop :=
  ∀ i < L.length, 0 ≤ L.getD i 1 ∧ ChainBelow N m k W (i + 2) (L.getD i 1).num.toNat (L.getD i 1).den

instance (N m k W : ℕ) (L : List ℚ) : Decidable (ChainsBelow N m k W L) := inferInstanceAs (Decidable (∀ _ < _, _))

lemma ChainsBelow.above {N m k W : ℕ} {L : List ℚ} (h : ChainsBelow N m k W L) (hm : m ≤ N) (hk : k ≤ min m (N - m)) :
    Above (far N m k) (fromTwo L)
  | 0 | 1 => ⟨far_nonneg .., .inr rfl⟩
  | n + 2 => ⟨far_nonneg .., by
      by_cases c : n < L.length
      · exact .inl (chain_below hm hk (h n c).1 (h n c).2)
      · exact .inr (by simp [fromTwo, List.getElem?_eq_none (not_lt.mp c)])⟩

/-- **Riffle two piles, exchange `k` cards, riffle again, and so on**: `p` lists the riffles of both piles in each phase with bounds on what they leave. -/
theorem two_piles_near {cap N m k W : ℕ} {r : ℕ × ℕ} {rs : List (ℕ × ℕ)} {v : ℚ} {e : ℚ × ℚ} {es : List (ℚ × ℚ)} {L : List ℚ} {ε : ℚ}
    (sizes : m < N ∧ 0 < m ∧ 0 < k ∧ k ≤ m ∧ k ≤ N - m) (cuts : Junction (m - k) k v ∧ Junction k (N - m - k) v) (len : es.length = rs.length)
    (errs : ∀ p ∈ (r :: rs).zip (e :: es), PhaseBelow N m v p.1 p.2) (chains : ChainsBelow N m k W L ∧ rs.length < L.length + 2 ∧ 2 ≤ rs.length)
    (tv : planTV (fromTwo L) (e :: es) ≤ ε) (h : (twoPiles m k r rs).Plays cap N 0 0) : (twoPiles m k r rs).tv N 0 0 ≤ ε := by
  obtain ⟨hm, h0m, h0k, hk0, hk1⟩ := sizes
  have v0 := cuts.1.2.2.1
  have q := chains.1.above hm.le (le_min hk0 hk1)
  have last : far N m k rs.length ≤ fromTwo L rs.length := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' chains.2.2
    rw [hn]
    have c : n < L.length := by omega
    exact chain_below hm.le (le_min hk0 hk1) (chains.1 n c).1 (chains.1 n c).2
  refine (twoPiles_tv_le hm h0m h0k hk0 hk1 cuts.1 cuts.2 h).trans (Rat.cast_le.mpr (le_trans ?_ tv))
  have a : (r :: rs) = ((r :: rs).zip (e :: es)).map Prod.fst := (List.map_fst_zip (by simp [len])).symm
  have b : (e :: es) = ((r :: rs).zip (e :: es)).map Prod.snd := (List.map_snd_zip (by simp [len])).symm
  conv_lhs => rw [a, List.map_map]
  conv_rhs => rw [b]
  refine planTV_mono q _ (by simpa [len] using last) fun p hp => ?_
  have x := errs p hp
  exact ⟨⟨add_nonneg (pass_nonneg h0m _) (pass_nonneg (by omega) _), x.1⟩,
    add_nonneg (sliced_nonneg _ v0.le _) (sliced_nonneg _ v0.le _), x.2⟩

/-- **The printed steps work** if they say what that script does. -/
theorem two_piles_work {cap N m k : ℕ} (W : ℕ) {r : ℕ × ℕ} {rs : List (ℕ × ℕ)} {v : ℚ} {e : ℚ × ℚ} {es : List (ℚ × ℚ)} {L : List ℚ} {ε U : ℚ}
    {P : Profile} {steps : Steps}
    (sizes : m < N ∧ 0 < m ∧ 0 < k ∧ k ≤ m ∧ k ≤ N - m) (cuts : Junction (m - k) k v ∧ Junction k (N - m - k) v) (len : es.length = rs.length)
    (errs : ∀ p ∈ (r :: rs).zip (e :: es), PhaseBelow N m v p.1 p.2) (chains : ChainsBelow N m k W L ∧ rs.length < L.length + 2 ∧ 2 ≤ rs.length)
    (tv : planTV (fromTwo L) (e :: es) ≤ ε) (legal : (twoPiles m k r rs).Legal cap (newView N 0))
    (one : ∀ i ≠ 0, (twoPiles m k r rs).view (newView N 0) i = []) (said : (twoPiles m k r rs).say [0] = steps.expand)
    (ends : (twoPiles m k r rs).seats [0] = [0]) (ok : steps.Ok cap [N] [N]) (cost : steps.cost P [N] = U) : steps.Works cap N ε P U :=
  have h : (twoPiles m k r rs).Plays cap N 0 0 := ⟨legal, one⟩
  h.works (two_piles_near sizes cuts len errs chains tv h) (by omega) le_rfl said ends ok cost

/-- **The same for two swaps with the ends in mean square** (`TwoSwaps.lean`), which needs fewer riffles at loose thresholds. -/
theorem two_swaps_work {N m k a c cap : ℕ} {b : ℕ × ℕ} {v z l y t ε U : ℚ} {P : Profile} {steps : Steps} (h : EndNumbers N m k a c v z l y)
    (piles : PileFront m (m - k) a v z ∧ PileFront (N - m) k a v z ∧ rifflePassTV m b.1 + rifflePassTV (N - m) b.2 ≤ t) (sum : t + y ≤ ε)
    (legal : (twoPiles m k (a, a) [b, (c, c)]).Legal cap (newView N 0)) (one : ∀ i ≠ 0, (twoPiles m k (a, a) [b, (c, c)]).view (newView N 0) i = [])
    (said : (twoPiles m k (a, a) [b, (c, c)]).say [0] = steps.expand) (ends : (twoPiles m k (a, a) [b, (c, c)]).seats [0] = [0])
    (ok : steps.Ok cap [N] [N]) (cost : steps.cost P [N] = U) : steps.Works cap N ε P U :=
  have hp : (twoPiles m k (a, a) [b, (c, c)]).Plays cap N 0 0 := ⟨legal, one⟩
  hp.works ((two_swaps_near h piles.1 piles.2.1 piles.2.2 hp).trans (Rat.cast_le.mpr sum))
    (by have := h.2.2.2.2.2.2.1.1; have := h.2.2.2.2.2.2.1.2.1; omega) le_rfl said ends ok cost

/-- Verify the printed steps using the exact joint middle distance and reversal. -/
theorem sharp_swaps_work {N m k a c cap : ℕ} {b : ℕ × ℕ} {l ε U : ℚ} {P : Profile} {steps : Steps}
    (h : SharpSwaps N m k a b c l ε)
    (legal : (twoPiles m k (a,a) [b,(c,c)]).Legal cap (newView N 0))
    (one : ∀ i ≠ 0, (twoPiles m k (a,a) [b,(c,c)]).view (newView N 0) i = [])
    (said : (twoPiles m k (a,a) [b,(c,c)]).say [0] = steps.expand)
    (ends : (twoPiles m k (a,a) [b,(c,c)]).seats [0] = [0])
    (ok : steps.Ok cap [N] [N]) (cost : steps.cost P [N] = U) : steps.Works cap N ε P U :=
  have hp : (twoPiles m k (a,a) [b,(c,c)]).Plays cap N 0 0 := ⟨legal, one⟩
  hp.works (h.near hp) (by have := h.1.2.1; omega) le_rfl said ends ok cost

end Shufflemath.HumanTime
