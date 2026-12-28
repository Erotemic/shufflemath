module

public import Shufflemath.HumanTime.PacketEnds

@[expose] public section

/-!
# The fifth cut

The combinatorial argument in `Packets` only uses three requirements on
which marked-card counts are possible. Here we discharge these for both
Commander sizes by counting subsets of a uniform deck.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ} {as : Script ι} {r r' : ι}
  {T : ((ι → List ℕ) → ℝ) → ℝ}

/-- If 25 cards from a fixed group of at most 50 always reach a fixed group
of at most 50 places, a Commander deck is more than 0.381 from uniform.
The in-hand mixers may use any law. -/
theorem commander_quota (h : as.Plays cap n r r')
    (H : Handled n r as T) (hn : n = 99 ∨ n = 100) {A B : Finset (Fin n)}
    (ha : #A ≤ 50) (hb : #B ≤ 50) (forced : Never T fun S => drawCount A B (S r') < 25) :
    381 / 1000 < lawTV n T r' := by
  refine lt_of_lt_of_le ?_ (h.tv_ge_of_quota H ha hb (by omega) (by omega) forced)
  have num : 1000 * drawWays n 50 50 (25 ≤ ·) < 619 * n.choose 50 := by
    rcases hn with rfl | rfl <;>
      simp only [drawWays, Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  have real : 1000 * (drawWays n 50 50 (25 ≤ ·) : ℝ) < 619 * (n.choose 50 : ℝ) := by
    exact_mod_cast num
  have pos : (0 : ℝ) < n.choose 50 := by exact_mod_cast Nat.choose_pos (by omega : 50 ≤ n)
  rw [lt_sub_comm, div_lt_iff₀ pos]
  linarith

namespace Packets

lemma count_deck {Ω : Type*} (g : Ω → Perm (Fin n)) (A B : Finset (Fin n)) (w : Ω) :
    count (names Ω n) g A B w = drawCount A B (deck (g w)) := by
  simp [count, hits, marked, names, Multiset.filter_map, drawCount, deck, ← Fin.ext_iff,
    Finset.card_def]

set_option maxHeartbeats 2000000 in
/-- For the two large groups in the width test no single count has mass above 1/5.
The check uses 2 deck sizes, 2 near-halves, 18 possible other sizes, and 51 counts. -/
lemma peak {a b j : ℕ} (hn : n = 99 ∨ n = 100) (ha : a ≤ 50) (hb : b ≤ 50)
    (large : 50 ≤ a + 1 ∧ n ≤ 3*b ∨ 50 ≤ b + 1 ∧ n ≤ 3*a) (hj : j ≤ b) :
    5 * (a.choose j * (n-a).choose (b-j)) ≤ n.choose b := by
  have test : ∀ n ∈ [99,100], ∀ d ∈ Icc 49 50, ∀ e ∈ Icc 33 50, ∀ j ∈ range 51,
      5 * (d.choose j * (n-d).choose (e-j)) ≤ n.choose e ∧
      5 * (e.choose j * (n-e).choose (d-j)) ≤ n.choose d := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  specialize test n (by simpa using hn)
  rcases large with h|h
  · exact (test a (by rw [mem_Icc]; omega) b (by rw [mem_Icc]; omega)
      j (by rw [mem_range]; omega)).1
  · exact (test b (by rw [mem_Icc]; omega) a (by rw [mem_Icc]; omega)
      j (by rw [mem_range]; omega)).2

lemma interval {a b : ℕ} (hn : n = 99 ∨ n = 100) (ha : a ≤ 50) (hb : b ≤ 50)
    (large : 50 ≤ a + 1 ∧ n ≤ 3*b ∨ 50 ≤ b + 1 ∧ n ≤ 3*a) (k : ℕ) :
    5 * drawWays n a b (· ∈ Icc k (k+2)) ≤ 3 * n.choose b := by
  rw [drawWays, mul_sum]
  calc
    _ ≤ ∑ j ∈ range (b+1), if j ∈ Icc k (k+2) then n.choose b else 0 := by
      apply sum_le_sum
      intro j hj
      split
      · exact peak hn ha hb large (Nat.le_of_lt_succ (mem_range.mp hj))
      · simp
    _ ≤ ∑ _j ∈ Icc k (k+2), n.choose b := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset (fun _ hj => (mem_filter.mp hj).2)
    _ = _ := by simp [Nat.card_Icc]; omega

lemma rare {x b : ℕ} (hb : b ≤ n) (le : 5 * x ≤ 3 * n.choose b) :
    (381 / 1000 : ℝ) < 1 - x / (n.choose b : ℝ) := by
  have real : (5 : ℝ) * x ≤ 3 * (n.choose b : ℝ) := by exact_mod_cast le
  have pos : (0 : ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos hb
  rw [lt_sub_comm, div_lt_iff₀ pos]
  linarith

end Packets

open Packets

/-- Close the support tests using the same marked-card event for either
orientation of the packet path. -/
lemma Script.Plays.commander_spread {Ω : Type*} [Inhabited Ω] (h : as.Plays cap n r r')
    (H : Handled n r as T) (hn : n = 99 ∨ n = 100) (tv : lawTV n T r' ≤ 381 / 1000)
    (g : Ω → Perm (Fin n))
    (lift : ∀ (P : List ℕ → Prop), (∀ w, ¬ P (deck (g w))) → Never T fun S => P (S r')) :
    Spread 50 (names Ω n) g := by
  refine ⟨?_,?_,?_⟩
  · intro A B small
    by_contra! bad
    have forced : Never T fun S => drawCount A B (S r') < 1 :=
      lift (fun l => drawCount A B l < 1) fun w => by
        rw [←count_deck]; exact (bad w).not_gt
    apply tv.not_gt
    rcases small with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · refine lt_of_lt_of_le (rare (by omega) ?_)
        (h.tv_ge_of_quota H ha.le hb (by omega) (by omega) forced)
      rcases hn with rfl | rfl <;>
        simp only [drawWays,Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
    · refine lt_of_lt_of_le (rare (by omega) ?_)
        (h.tv_ge_of_quota H ha hb.le (by omega) (by omega) forced)
      rcases hn with rfl | rfl <;>
        simp only [drawWays,Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  · intro A B ha hb
    by_contra! bad
    refine tv.not_gt (commander_quota h H hn ha hb (lift (fun l => drawCount A B l < 25) ?_))
    intro w
    rw [←count_deck]
    have := bad w
    omega
  · intro A B ha hb large
    classical
    by_contra! bad
    have exists_count : ∃ k, ∃ w, count (names Ω n) g A B w = k := ⟨_, default, rfl⟩
    let k := Nat.find exists_count
    obtain ⟨w,eq⟩ := Nat.find_spec exists_count
    apply tv.not_gt
    refine lt_of_lt_of_le (rare (by omega) (interval hn ha hb large k))
      (h.tv_ge_of_draw_count H A B (· ∈ Icc k (k+2)) (lift (fun l => drawCount A B l ∉ Icc k (k+2)) ?_))
    intro v
    rw [not_not,←count_deck,mem_Icc]
    exact ⟨Nat.find_min' exists_count ⟨v,rfl⟩,by rw [←show count _ _ _ _ w = k from eq]; exact bad w v⟩

/-- At either Commander size a fixed script with four cuts or fewer stays
more than 0.381 from uniform, for any law of the in-hand shuffles. -/
theorem Script.Plays.five_cuts_by (h : as.Plays 50 n r r') (H : Handled n r as T)
    (hn : n = 99 ∨ n = 100) {ε : ℝ} (hε : lawTV n T r' ≤ ε) (small : ε ≤ 381 / 1000) :
    5 ≤ as.total Action.cutCount (newView n r) := by
  obtain ⟨E,sure,all⟩ := Packets.terminal h H (by omega)
  have L := H.isLaw h.legal
  let Ω := {S : ι → List ℕ // E S ∧ Fits n S (as.view (newView n r))}
  obtain ⟨start,fit,e⟩ := sure.exists L
  let _ : Inhabited Ω := ⟨⟨start,e,fit⟩⟩
  choose g eq using fun w : Ω => w.property.2.deck h.ends
  have order (w : Ω) : w.val r' = deck (g w) := by rw [eq w, onePile_same]
  have spread := h.commander_spread H hn (hε.trans small) g (by
    intro P hp
    exact Never.mono L sure fun S fits bad inside =>
      hp ⟨S,inside,fits⟩ (by rw [← order]; exact bad))
  obtain ⟨bs,good,readS,built⟩ := all (fun w : Ω => w.val) (fun w => w.property.1)
  have total (w : Ω) : (pieces bs).sum w = Multiset.range n := by
    rw [read_sum,readS,← w.property.2.cards,eq w,onePile_same]
    exact (sum_onePile r' (deck (g w)) (fun l : List ℕ => (l : Multiset ℕ)) rfl).symm
  have bound := spread.cost (by omega) (by omega) (by omega) good
    (fun w => (readS w).trans (order w)) total built
  omega

theorem Script.Plays.five_cuts (h : as.Plays 50 n r r') (hn : n = 99 ∨ n = 100)
    {ε : ℝ} (hε : as.tv n r r' ≤ ε) (small : ε ≤ 381 / 1000) :
    5 ≤ as.total Action.cutCount (newView n r) :=
  h.five_cuts_by (handled_expect r as) hn hε small

end Shufflemath.HumanTime
