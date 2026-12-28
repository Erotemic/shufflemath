module

public import Shufflemath.HumanTime.PacketEnds

@[expose] public section

/-!
# How many joins does it take to reach every place?

A selection of p packets after t joins has at most (p+t) hands of
possible names. If every place must see more than k hands, the first
k-1 joins cannot supply even one final place. Each later join can
supply at most one hand of places.
-/

namespace Shufflemath.HumanTime.Packets

open Multiset Equiv

variable {Ω : Type*} [Inhabited Ω] {m n s t : ℕ} {x y : Bag Ω} {P Q : Layout Ω}

omit [Inhabited Ω] in section

/-- The cards come from a single fixed supply of at most `k` names. -/
def Covered (k : ℕ) (x : Bag Ω) : Prop := ∃ A : Multiset ℕ, card A ≤ k ∧ ∀ w, x w ≤ A

lemma Covered.sub {k : ℕ} (h : Covered k y) (l : x ≤ y) : Covered k x := by
  obtain ⟨A,b,a⟩ := h
  exact ⟨A,b,fun w => (l w).trans (a w)⟩

lemma Covered.mono {a b : ℕ} (h : Covered a x) (le : a ≤ b) : Covered b x := by
  obtain ⟨A,bound,c⟩ := h
  exact ⟨A,bound.trans le,c⟩

/-- A bound for every selection of packets avoids counting the same
earlier join twice when both children of a split are later selected. -/
def Supply (m r : ℕ) (P : Layout Ω) : Prop :=
  ∀ R ≤ P, Covered ((card R + r) * m) (R : Layout Ω).sum

variable {r : ℕ}

lemma selection {R : Layout Ω} (h : R ≤ x ::ₘ P) :
    R ≤ P ∨ ∃ A ≤ P, R = x ::ₘ A := by
  classical
  by_cases hx : x ∈ R
  · exact Or.inr ⟨_,erase_le_iff_le_cons.mpr h,(cons_erase hx).symm⟩
  exact Or.inl ((le_cons_of_notMem hx).mp h)

lemma Supply.join (h : Supply m r (x ::ₘ y ::ₘ P)) : Supply m (r+1) ((x+y) ::ₘ P) := by
  intro R le
  rcases selection le with a | ⟨A,a,rfl⟩
  · exact (h R (a.trans ((le_cons_self _ y).trans (le_cons_self _ x)))).mono
      (Nat.mul_le_mul_right _ (by omega))
  have c := h _ (cons_le_cons x (cons_le_cons y a))
  simpa only [card_cons,sum_cons,add_assoc,add_comm r] using c

lemma Supply.split (h : Supply m r ((x+y) ::ₘ P)) : Supply m r (x ::ₘ y ::ₘ P) := by
  intro R le
  rcases selection le with a | ⟨A,a,rfl⟩
  · rcases selection a with b | ⟨B,b,rfl⟩
    · exact h _ (b.trans (le_cons_self _ _))
    have c := h _ (cons_le_cons (x+y) b)
    rw [sum_cons,card_cons] at c ⊢
    exact c.sub (add_le_add (show y ≤ x+y from fun _ => Multiset.le_add_left _ _) le_rfl)
  rcases selection a with b | ⟨B,b,rfl⟩
  · have c := h _ (cons_le_cons (x+y) b)
    rw [sum_cons,card_cons] at c ⊢
    exact c.sub (add_le_add (show x ≤ x+y from fun _ => Multiset.le_add_right _ _) le_rfl)
  have c := h _ (cons_le_cons (x+y) b)
  simp only [sum_cons,card_cons,add_assoc] at c ⊢
  exact c.mono (Nat.mul_le_mul_right _ (by omega))

lemma Supply.one (h : Supply m r P) (a : x ∈ P) : Covered ((r+1)*m) x := by
  have c := h _ (singleton_le.mpr a)
  simpa [add_comm] using c

end

variable {r k : ℕ}

lemma supply_init (small : FitsHand m P) (fixed : ∀ x ∈ P, Constant x) : Supply m 0 P := by
  intro R le
  have c : Constant R.sum := by
    induction R using Multiset.induction_on with
    | empty => exact fun _ => rfl
    | @cons a r ih =>
      have ha := fixed a (mem_of_le le (mem_cons_self _ _))
      have rest := ih ((le_cons_self _ _).trans le)
      exact fun w => by simp [ha w,rest w]
  rw [add_zero]
  exact ⟨R.sum default,size_sum_le (fun x hx => small x (mem_of_le le hx)), fun w => (c w).le⟩

open Classical in
noncomputable def charge (b : ℕ) (x : Bag Ω) := if Covered b x then 0 else size x

lemma charge_split (b : ℕ) (x y : Bag Ω) : charge b x + charge b y ≤ charge b (x+y) := by
  unfold charge
  rw [size_add]
  by_cases c : Covered b (x+y)
  · simp [c,c.sub left_le,c.sub right_le]
  rw [ite_eq_right c]
  split_ifs <;> omega

lemma Path.charge_le (h : Path m P Q s t) (b : ℕ) :
    (Q.map (charge b)).sum ≤ (P.map (charge b)).sum + t*m := by
  induction h with
  | nil => simp
  | @split a c _ _ _ _ _ _ ih =>
    simp only [map_cons,sum_cons] at ih ⊢
    have := charge_split b a c
    omega
  | @join x y _ _ _ _ d _ ih =>
    simp only [map_cons,sum_cons,Nat.succ_mul] at ih ⊢
    have add : charge b (x+y) ≤ m := by unfold charge; split; exact Nat.zero_le _; exact d.room
    omega

lemma Supply.zero_charge (start : Supply m r P) (few : r ≤ k) :
    (P.map (charge ((k+1)*m))).sum = 0 := by
  classical
  apply Multiset.sum_eq_zero
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
  simp [charge,(start.one hx).mono (Nat.mul_le_mul_right m (Nat.succ_le_succ few))]

/-- Discount all the joins before the first possible crossing of the threshold. -/
lemma Path.late (h : Path m P Q s t) (start : Supply m r P) (few : r ≤ k) :
    (Q.map (charge ((k+1)*m))).sum ≤ (t+r-k)*m := by
  induction h generalizing r with
  | nil => rw [start.zero_charge few]; exact Nat.zero_le _
  | split _ _ ih => exact ih start.split few
  | @join x y p q s t d g ih =>
    by_cases lt : r < k
    · rw [show t+1+r = t+(r+1) by omega]; exact ih start.join lt
    have eq : r = k := by omega
    subst r
    simpa only [start.zero_charge le_rfl,zero_add,Nat.add_sub_cancel] using
      (Path.join d g).charge_le ((k+1)*m)

/-- The final packet count and the joins after the first k both have to
cover the entire deck, one hand at a time. -/
theorem Built.cover {c : ℕ} (built : Built m c Q) (small : FitsHand m Q)
    (wide : ∀ x ∈ Q, ¬ Covered ((k+1)*m) x) :
    ∃ p t, p+t ≤ c ∧ size Q.sum ≤ p*m ∧ size Q.sum ≤ (t-k)*m := by
  classical
  obtain ⟨P,s,t,h,cost,fixed⟩ := built
  refine ⟨card Q,t,h.length ▸ cost,size_sum_le small,?_⟩
  have full (R : Layout Ω) (hr : ∀ x ∈ R, ¬ Covered ((k+1)*m) x) :
      (R.map (charge ((k+1)*m))).sum = size R.sum := by
    induction R using Multiset.induction_on with
    | empty => simp
    | @cons a r ih =>
      obtain ⟨no,rest⟩ := forall_mem_cons.mp hr
      rw [map_cons,sum_cons,ih rest,sum_cons,size_add]
      simp [charge,no]
  simpa only [full Q wide,add_zero] using
    h.late (supply_init (h.reverse.fits small) fixed) (Nat.zero_le k)

end Shufflemath.HumanTime.Packets

namespace Shufflemath.HumanTime

open Packets Finset Equiv

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n m : ℕ} {as : Script ι} {r r' : ι}
    {T : ((ι → List ℕ) → ℝ) → ℝ}

/-- One fixed position with at most `k` possible card names costs at least
`1 - k/n` in total variation. -/
theorem Script.Plays.tv_ge_of_place (h : as.Plays m n r r') (H : Handled n r as T)
    (i : Fin n) (A : Multiset ℕ) {k : ℕ} (sizeA : A.card ≤ k)
    (forced : Never T fun S => ∃ j : Fin n, j.val ∉ A ∧ (S r')[i.val]? = some j.val) :
    1 - (k : ℝ) / n ≤ lawTV n T r' := by
  let B := (univ : Finset (Fin n)).filter fun j => j.val ∈ A
  have sub : B.image Fin.val ⊆ A.toFinset := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact Multiset.mem_toFinset.mpr (mem_filter.mp ha).2
  have le : #B ≤ k := by
    rw [← card_image_of_injective _ Fin.val_injective]
    exact (card_le_card sub).trans (A.toFinset_card_le.trans sizeA)
  have miss := h.tv_ge_of_missing H Bᶜ {i} (by
    intro l hl j hj
    obtain rfl := mem_singleton.mp hl
    exact Never.mono (H.isLaw h.legal) forced fun S _ eq => ⟨j,by simpa [B] using hj,eq⟩)
  have kn : #B ≤ n := by simpa using card_le_univ B
  rw [card_compl,Fintype.card_fin,Nat.sub_sub_self kn,card_singleton,
    Nat.choose_one_right,Nat.choose_one_right] at miss
  exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast le)
    (Nat.cast_nonneg _)) _) miss

/-- In a fixed shuffle with room for `m` cards per hand, suppose every
position must see more than `(k+1)*m` possible card names. At least
`q+1` packets and `q+1+k` joins are needed whenever the given strict inequalities hold. -/
theorem Script.Plays.cover_cuts_by (h : as.Plays m n r r') (H : Handled n r as T)
    (hm : 0 < m) {ε : ℝ} (tv : lawTV n T r' ≤ ε) (q k : ℕ) (gap : ε < 1 - ((k+1) * m) / (n : ℝ))
    (hq : q*m < n) :
    2*q+k+1 ≤ as.total Action.cutCount (newView n r) := by
  apply with_outcomes h H (by omega)
  intro Ω inst g bs lift good order total built
  have free (i : Fin n) (A : Multiset ℕ) (bound : A.card ≤ (k+1)*m)
      (all : ∀ w, (g w i).val ∈ A) : False := by
    have lower := h.tv_ge_of_place H i A bound (lift
      (fun l => ∃ j : Fin n, j.val ∉ A ∧ l[i.val]? = some j.val) (by
        intro w
        rintro ⟨j,hj,eq⟩
        have e : g w i = j := by simpa [deck,← Fin.ext_iff] using eq
        exact hj (e ▸ all w)))
    push_cast at lower
    exact gap.not_ge (lower.trans tv)
  have moving (i j : Fin n) (same : ∀ w, i = g w j) : False :=
    free j {i.val} (by rw [Multiset.card_singleton]; exact Nat.mul_pos (Nat.succ_pos k) hm) (fun w => by simp [← same w])
  obtain ⟨small,fin⟩ := ends_of_moving moving good (List.finRange n) (fun w => by
    rw [order]; exact List.ext_getElem (by simp [deck]) (by simp [deck]))
  have wide (x) (hx : x ∈ pieces bs) : ¬ Covered ((k+1)*m) x := by
    obtain ⟨l,labels⟩ := fin x hx
    have pos := (small x hx).pos
    rw [size,labels,Multiset.card_map] at pos
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp pos)
    rintro ⟨A,b,le⟩
    exact free i A b fun w => Multiset.mem_of_le (le w) (by
      rw [labels]; exact Multiset.mem_map_of_mem _ hi)
  obtain ⟨p,u,cost,ps,us⟩ := built.cover small wide
  have sz : size (pieces bs).sum = n := by simp [size,total]
  rw [sz] at ps us
  have packets := Nat.lt_of_mul_lt_mul_right (hq.trans_le ps)
  have joins := Nat.lt_of_mul_lt_mul_right (hq.trans_le us)
  omega

theorem Script.Plays.cover_cuts (h : as.Plays m n r r') (hm : 0 < m)
    {ε : ℝ} (tv : as.tv n r r' ≤ ε) (q k : ℕ) (gap : ε < 1 - ((k+1) * m) / (n : ℝ))
    (hq : q*m < n) :
    2*q+k+1 ≤ as.total Action.cutCount (newView n r) :=
  h.cover_cuts_by (handled_expect r as) hm tv q k gap hq

end Shufflemath.HumanTime
