module

public import Shufflemath.HumanTime.Allocation
public import Shufflemath.HumanTime.OrderedDraws

@[expose] public section

/-!
# Cut lower bounds from ordered draws

Discard the oversize packets, which cannot contain a marked place.
Charge once for setting up the packets, then for the joins needed to
supply enough possible allocations and enough names for a single mark.
-/

namespace Shufflemath.HumanTime.Packets

open Multiset Equiv
open scoped Classical

variable {Ω : Type*} [Inhabited Ω] {n m k s t : ℕ} {P Q : Layout Ω}
  {f : Ω → Fin k → ℕ}

private def Visible (m : ℕ) (f : Ω → Fin k → ℕ) (Q : Layout Ω) :=
  ∀ x ∈ Q, (∀ w, marks f x w = marks f x default) ∧
    (Small m x ∨ (m < size x ∧ ∀ w i, f w i ∉ x w))

private lemma visible_ends {g : Ω → Perm (Fin n)} (J : Fin k ↪ Fin n)
    (moving : ∀ i, (∀ w, g w (J i) = g default (J i)) → False)
    {bs : List (Strip Ω)} (good : ∀ b ∈ bs, Good m b) (idx : List (Fin n))
    (order : ∀ w, read bs w = idx.map fun i => (g w i).val) :
    Visible m (fun w i => (g w (J i)).val) (pieces bs) := by
  induction bs generalizing idx with
  | nil => simp [Visible]
  | cons b bs ih =>
    obtain ⟨pos,len,constant⟩ := good b (by simp)
    let a := (b default).length
    have part (w : Ω) : b w = (idx.take a).map fun i => (g w i).val := by
      rw [List.map_take,←order,read_cons,show a = (b w).length from (len w).symm,List.take_left]
    have mem (w : Ω) (i : Fin k) : (g w (J i)).val ∈ bag b w ↔ J i ∈ idx.take a := by
      simp [bag,part w, -List.map_take, ← Fin.ext_iff]
    rw [pieces_cons,Visible,forall_mem_cons]
    refine ⟨⟨fun w => by ext i; simp only [mem_marks,mem],?_⟩,?_⟩
    · by_cases le : a ≤ m
      · exact .inl ⟨pos,le,len⟩
      refine .inr ⟨Nat.lt_of_not_ge le,fun w i hi => moving i fun v => ?_⟩
      have e := constant (Nat.lt_of_not_ge le) v
      rw [part v,part default] at e
      exact Fin.ext (List.map_inj_left.mp e _ ((mem w i).mp hi))
    · exact ih (fun c hc => good c (by simp [hc])) (idx.drop a) (fun w => by
        rw [List.map_drop,←order,read_cons,show a = (b w).length from (len w).symm,List.drop_left])

private lemma trim (path : Path m P Q s t) (vis : Visible m f Q)
    (inside : ∀ w i, f w i ∈ Q.sum w) :
    ∃ R S, R ≤ P ∧ S ≤ Q ∧ Path m R S s t ∧ FitsHand m S ∧
      (∀ w i, f w i ∈ S.sum w) := by
  induction Q using Multiset.strongInductionOn generalizing P with
  | _ Q ih =>
    by_cases sm : FitsHand m Q
    · exact ⟨P,Q,le_rfl,le_rfl,path,sm,inside⟩
    unfold FitsHand at sm
    push Not at sm
    obtain ⟨x,hx,no⟩ := sm
    obtain ⟨big,miss⟩ := (vis x hx).2.resolve_left no
    obtain ⟨_,sub⟩ := path.reverse.unused big hx
    have vis' : Visible m f (Q.erase x) := fun y hy => vis y (mem_of_le (erase_le _ _) hy)
    have inside' (w i) : f w i ∈ (Q.erase x).sum w := by
      have hit := inside w i
      rw [← cons_erase hx, sum_cons, Pi.add_apply, mem_add] at hit
      exact hit.resolve_left (miss w i)
    obtain ⟨R,S,r,u,rest⟩ := ih _ (erase_lt.mpr hx) sub.reverse vis' inside'
    exact ⟨R,S,r.trans (erase_le _ _),u.trans (erase_le _ _),rest⟩

lemma Path.supply (path : Path m P Q s t) {a : ℕ} (init : Supply m a P) :
    Supply m (a+t) Q := by
  induction path generalizing a with
  | nil => exact init
  | split _ _ ih => exact ih init.split
  | join _ _ ih => rw [← Nat.add_assoc, Nat.add_right_comm]; exact ih init.join

omit [Inhabited Ω] in
private lemma packet_of_mem {w : Ω} {a : ℕ} (hit : a ∈ Q.sum w) : ∃ x ∈ Q, a ∈ x w := by
  induction Q using Multiset.induction_on with
  | empty => simp at hit
  | @cons x Q ih =>
    simp only [sum_cons,Pi.add_apply,mem_add] at hit
    rcases hit with u|u
    · exact ⟨x,mem_cons_self _ _,u⟩
    obtain ⟨y,hy,e⟩ := ih u
    exact ⟨y,mem_cons_of_mem hy,e⟩


private lemma original_count {F : Finset Ω} (fixed : ∀ x ∈ P, Constant x)
    (inj : ∀ w, Function.Injective (f w)) (inside : ∀ w i, f w i ∈ P.sum w)
    (dist : Set.InjOn f F) : F.card ≤ (size P.sum).descFactorial k := by
  have c : Constant P.sum := by
    clear inside
    induction P using Multiset.induction_on with
    | empty => exact fun _ => rfl
    | cons x P ih =>
      obtain ⟨a,b⟩ := forall_mem_cons.mp fixed
      have e := ih b
      exact fun w => by simp [a w,e w]
  have h := key_count (F := F) Finset.univ (P.sum default) inj (fun w _ i _ => by
    rw [← c w]; exact inside w i)
  rw [Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin] at h
  · exact h
  · exact fun _ ha _ hb eq => dist ha hb (funext fun i => congrFun eq ⟨i,Finset.mem_univ _⟩)

private lemma budget {F : Finset Ω} {c d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (built : Built m (1+c) Q) (total : ∀ w, Q.sum w = Multiset.range n)
    (vis : Visible m f Q) (inside : ∀ w i, f w i ∈ Q.sum w)
    (inj : ∀ w, Function.Injective (f w)) (dist : Set.InjOn f F) (i : Fin k) :
    ∃ p q t : ℕ, p ≤ q*m ∧ q+t ≤ 1+c ∧ (p < n → q+t ≤ c) ∧
      F.card ≤ p.descFactorial k ∧ F.card ≤ branches m k ^ t * orders n m k d ∧
      ∃ A : Multiset ℕ, A.card ≤ (t+1)*m ∧ ∀ w, f w i ∈ A := by
  obtain ⟨P,s,t,path,cost,fixed⟩ := built
  rw [path.length] at cost
  obtain ⟨R,S,r,u,g,small,hit⟩ := trim path vis inside
  have lr : size R.sum ≤ n := by
    rw [g.total]
    obtain ⟨V,eq⟩ := exists_add_of_le u
    have e := total default
    rw [eq,sum_add,Pi.add_apply] at e
    exact le_trans (Nat.le_add_right (size S.sum) (V.sum default).card)
      (by simpa [size] using (congrArg card e).le)
  have simple : Simple R.sum := by
    rw [g.total]
    apply simple_of_le _ (show Simple Q.sum from fun w => by rw [total]; exact nodup_range _)
    obtain ⟨V,eq⟩ := exists_add_of_le u
    rw [eq,sum_add]
    exact le_self_add
  have init : ∀ x ∈ R, Constant x := fun x hx => fixed x (mem_of_le r hx)
  have all : ∀ w i, f w i ∈ R.sum w := by rw [g.total]; exact hit
  have labels : Labelled f F S := by
    intro x hx w _ v _
    have e := (vis x (mem_of_le u hx)).1
    exact (e w).trans (e v).symm
  have fit := g.reverse.fits small
  refine ⟨size S.sum,card S,t,size_sum_le small,Nat.le_trans (Nat.add_le_add_right
    (card_le_card u) _) cost,?_,?_,g.reverse.allocation hm hd fit init simple lr inj all labels dist,?_⟩
  · intro lt
    have ne : S ≠ Q := fun e => by simp [size,e,total] at lt
    have := card_lt_card (lt_of_le_of_ne u ne)
    omega
  · rw [← g.total]
    exact original_count init inj all dist
  · obtain ⟨x,hx,mem⟩ := packet_of_mem (hit default i)
    have supply := g.supply (supply_init fit init)
    rw [zero_add] at supply
    obtain ⟨A,cap,sub⟩ := supply.one hx
    refine ⟨A,cap,fun w => mem_of_le (sub w) (mem_marks.mp ?_)⟩
    rw [(vis x (mem_of_le u hx)).1 w]
    exact mem_marks.mpr mem


end Shufflemath.HumanTime.Packets

namespace Shufflemath.HumanTime

open Packets Equiv
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {m n k : ℕ}
  {as : Script ι} {r r' : ι} {T : ((ι → List ℕ) → ℝ) → ℝ} {J : Fin k ↪ Fin n}

/-- The allocation and single-place tests hold for the same join count t.
If p cards fit in the retained packets and p < n, at least one other packet
is needed. The script is fixed but the in-hand law is arbitrary. -/
theorem Script.Plays.draw_budget (h : as.Plays m n r r') (H : Handled n r as T)
    (hm : 0 < m) (hk : 0 < k) {ε : ℝ} (tv : DrawsWithin T r' J ε)
    (small : 1 < (1-ε)*n) {d : ℕ} (hd : 0 < d) :
    ∃ p q t : ℕ, p ≤ q*m ∧ q+t ≤ 1 + as.total Action.cutCount (newView n r) ∧
      (p < n → q+t ≤ as.total Action.cutCount (newView n r)) ∧
      (1-ε)*n.descFactorial k ≤ (p.descFactorial k : ℝ) ∧
      (1-ε)*n.descFactorial k ≤ (↑(branches m k ^ t * orders n m k d) : ℝ) ∧
      (1-ε)*n ≤ (↑((t+1)*m) : ℝ) := by
  have L := H.isLaw h.legal
  have hn : 0 < n := (J ⟨0,hk⟩).pos
  apply with_outcomes h H hn
  intro Ω inst g bs lift good order total built
  let f := fun w i => (g w (J i)).val
  have eq (w) : observe J (deck (g w)) = f w := funext (observe_deck _ _)
  have place (i : Fin k) (A : Multiset ℕ) (mem : ∀ w, f w i ∈ A) :
      (1-ε)*n ≤ (A.card : ℝ) :=
    tv.place L i A (lift (fun l => observe J l i ∉ A) (fun w miss => miss (by rw [eq]; exact mem w)))
  have moving (i : Fin k) (same : ∀ w, g w (J i) = g default (J i)) : False := by
    apply small.not_ge
    simpa using place i {f default i} (fun w => by simp [f,same w])
  have vis := visible_ends J moving good (List.finRange n) (fun w => by
    rw [order]; exact List.ext_getElem (by simp [deck]) (by simp [deck]))
  have fin : (Set.range f).Finite :=
    (((Set.range g).toFinite).image (fun σ i => (σ (J i)).val)).subset (by
      rintro _ ⟨w,rfl⟩; exact ⟨g w,Set.mem_range_self w,rfl⟩)
  obtain ⟨F,dist,low⟩ := tv.representatives L f fin (lift
    (fun l => observe J l ∉ Set.range f) (fun w miss => miss ⟨w,(eq w).symm⟩))
  have inside (w i) : f w i ∈ (pieces bs).sum w := by
    rw [total]; exact Multiset.mem_range.mpr (g w (J i)).isLt
  obtain ⟨p,q,t,cap,cost,extra,orig,count,A,lim,mem⟩ :=
    budget hm hd built total vis inside
      (fun w => Fin.val_injective.comp ((g w).injective.comp J.injective)) dist ⟨0,hk⟩
  exact ⟨p,q,t,cap,cost,extra,low.trans (by exact_mod_cast orig),
    low.trans (by exact_mod_cast count),(place _ A mem).trans (by exact_mod_cast lim)⟩

/-- Supply numeric witnesses for setup cuts a and additional joins b.
For the joins one may use either the allocation test or a marginal. -/
theorem Script.Plays.allocation_cuts_by (h : as.Plays m n r r') (H : Handled n r as T)
    (hm : 0 < m) (hk : 0 < k) {ε : ℝ} (tv : DrawsWithin T r' J ε)
    (small : 1 < (1-ε)*n) (a b d : ℕ) (hd : 0 < d)
    (cap : a*m < n)
    (setup : (↑(((a-1)*m).descFactorial k) : ℝ) < (1-ε)*n.descFactorial k)
    (joins : (↑(branches m k ^ (b-1) * orders n m k d) : ℝ) < (1-ε)*n.descFactorial k ∨
      (↑(b*m) : ℝ) < (1-ε)*n) :
    a+b ≤ as.total Action.cutCount (newView n r) := by
  obtain ⟨p,q,t,len,cost,extra,orig,count,reach⟩ := h.draw_budget H hm hk tv small hd
  have hq : a ≤ q := by
    by_contra! bad
    have le := len.trans (Nat.mul_le_mul_right m (show q ≤ a-1 by omega))
    exact setup.not_ge (orig.trans (by exact_mod_cast Nat.descFactorial_le k le))
  have ht : b ≤ t := by
    by_contra! bad
    rcases joins with j|j
    · have pos : 0 < branches m k :=
        lt_min (by positivity) (Nat.choose_pos (Nat.div_le_self _ _))
      have le := Nat.pow_le_pow_right pos (show t ≤ b-1 by omega)
      exact j.not_ge (count.trans (by exact_mod_cast Nat.mul_le_mul_right (orders n m k d) le))
    · exact j.not_ge (reach.trans (by exact_mod_cast Nat.mul_le_mul_right m bad))
  by_cases eq : a = q
  · subst q; have := extra (len.trans_lt cap); omega
  · omega


private lemma stock_one (s : ℕ) : stock 1 s = s.factorial := by
  induction s with
  | zero => rfl
  | succ s ih => rw [stock,ih,max_eq_right (by omega),Nat.factorial_succ,mul_comm]

/-- Full-deck specialization with rational witnesses for the catalogue. -/
theorem Script.Plays.allocation_cuts (h : as.Plays m n r r') (hm : 0 < m)
    {ε : ℚ} (tv : as.tv n r r' ≤ ε) (small : 1 < (1-ε)*n) (a b : ℕ) (cap : a*m < n)
    (joins : (↑(m.choose (m/2) ^ (b-1) * (m.factorial ^ (n/m) * (n%m).factorial)) : ℚ)
      < (1-ε)*n.factorial) :
    a+b ≤ as.total Action.cutCount (newView n r) := by
  have hn : 0 < n := by omega
  apply h.allocation_cuts_by (handled_expect r as) hm hn
    (h.drawsWithin (handled_expect r as) tv (Function.Embedding.refl _))
    (by exact_mod_cast small) a b 1 (by decide) cap
  · have less := (Nat.mul_le_mul_right m (Nat.sub_le a 1)).trans_lt cap
    rw [Nat.descFactorial_of_lt less, Nat.descFactorial_self]
    exact_mod_cast lt_of_le_of_lt (Nat.cast_nonneg _) joins
  · left
    simp only [orders,packed,stock_one,one_pow,one_mul,Nat.div_one,Nat.descFactorial_self]
    have le := Nat.mul_le_mul_right (m.factorial ^ (n/m) * (n%m).factorial)
      (Nat.pow_le_pow_left (min_le_right (2^n) (m.choose (m/2))) (b-1))
    exact_mod_cast (lt_of_le_of_lt (Nat.cast_le.mpr le) joins)

end Shufflemath.HumanTime
