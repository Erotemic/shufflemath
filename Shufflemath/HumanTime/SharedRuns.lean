module

public import Shufflemath.HumanTime.PacketRecurrence
public import Shufflemath.HumanTime.OrderedPacketMoment

@[expose] public section

/-!
# Paired runs with one common ordered packet

In a word of packet labels, the two copies must use identical positions
for every zero. They choose the positions for each one independently.
Only the stock of each label and the remaining common positions matter.
-/

namespace Shufflemath.HumanTime.PacketMoment

open Equiv Finset FiniteDeck

variable {α R : Type*} [LinearOrder α] [CommSemiring R]
  {u : α → Fin 2} {S T A B : Finset α} {p q : List α}
  {a : Fin 2} {k n : ℕ} {w : List (Fin 2)}

def visible (u : α → Fin 2) (i : α) := if u i = 0 then some i else none

noncomputable def paired (u : α → Fin 2) (S T : Finset α) (w : List (Fin 2)) (x y : R) :=
  ∑ p ∈ realize u S w, x ^ internal u p *
    ∑ q ∈ realize u T w, y ^ internal u q *
      if p.map (visible u) = q.map (visible u) then 1 else 0

lemma visible_run (ha : A ∈ powersetCard k (S.filter fun i => u i = a))
    (hp : p ∈ orders A) :
    p.map (visible u) = if a = 0 then p.map some else List.replicate k none := by
  obtain ⟨le,card⟩ := mem_powersetCard.mp ha
  have e : ∀ z ∈ p, u z = a := fun z hz =>
    (mem_filter.mp (le ((mem_orders.mp hp).2 ▸ List.mem_toFinset.mpr hz))).2
  split
  · rename_i h
    exact List.map_congr_left fun z hz => by simp [visible,e z hz,h]
  · rename_i h
    rw [← card,← length_order hp]
    exact List.map_eq_replicate_iff.mpr fun z hz => by simp [visible,e z hz,h]

lemma paired_run (u : α → Fin 2) (S T : Finset α) (hk : 0 < k)
    (hw : ∀ b ∈ w.head?, a ≠ b) (x y : R) :
    paired u S T (List.replicate k a ++ w) x y =
      runSum u S a k fun A p => x ^ falls p *
        runSum u T a k fun B q => y ^ falls q *
          if a = 0 ∧ p ≠ q then 0 else paired u (S \ A) (T \ B) w x y := by
  unfold paired
  rw [weighted_run u S hk hw]
  unfold runSum
  refine sum_congr rfl fun A ha => sum_congr rfl fun p hp => congrArg (_ * ·) ?_
  simp only [weighted_run u T hk hw,runSum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun B hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have len : (p.map (visible u)).length = (q.map (visible u)).length := by
    simp only [List.length_map,length_order hp,length_order hq,
      (mem_powersetCard.mp ha).2,(mem_powersetCard.mp hb).2]
  have common (r s : List α) :
      (p ++ r).map (visible u) = (q ++ s).map (visible u) ↔
      ¬(a = 0 ∧ p ≠ q) ∧ r.map (visible u) = s.map (visible u) := by
    have cut : ∀ l m : List (Option α), p.map (visible u) ++ l = q.map (visible u) ++ m ↔
        p.map (visible u) = q.map (visible u) ∧ l = m :=
      fun _ _ => ⟨fun e => List.append_inj e len, fun h => congrArg₂ (· ++ ·) h.1 h.2⟩
    rw [List.map_append,List.map_append,cut,visible_run ha hp,visible_run hb hq]
    by_cases h : a = 0 <;> simp [h,List.map_injective_iff.mpr (Option.some_injective α) |>.eq_iff]
  split
  · rename_i h
    simp only [common]
    simp [h.1,h.2]
  · rename_i h
    simp only [common,h,not_false_eq_true,true_and,mul_sum]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => mul_left_comm _ _ _

/-- All internal choices in one run, followed by a constant continuation. -/
lemma runSum_const (u : α → Fin 2) (S : Finset α) (a : Fin 2) (hk : 0 < k) (x z : R) :
    (runSum u S a k fun _ p => x ^ falls p * z) =
      (stock u S a).choose k * eulerEval k x * z := by
  unfold runSum
  simp only [← sum_mul]
  rw [sum_congr rfl (g := fun _ => eulerEval k x)
    (fun A h => orders_euler A (mem_powersetCard.mp h).2 hk x),
    sum_const,nsmul_eq_mul,card_powersetCard]
  rfl

lemma runSum_same (ha : A ∈ powersetCard k (T.filter fun i => u i = 0))
    (hp : p ∈ orders A) (y : R) (f : Finset α → R) :
    (runSum u T 0 k fun B q => y ^ falls q * if p ≠ q then 0 else f B) =
      y ^ falls p * f A := by
  unfold runSum
  rw [sum_eq_single_of_mem A ha, sum_eq_single_of_mem p hp]
  · simp
  · intro q _ h
    simp [Ne.symm h]
  · intro B _ ne
    refine sum_eq_zero fun q hq => ?_
    have diff : p ≠ q := by
      rintro rfl
      exact ne ((mem_orders.mp hq).2.symm.trans (mem_orders.mp hp).2)
    simp [diff]

/-- The zero-labelled positions are shared. All other positions
need only agree in number. -/
structure Compatible (u : α → Fin 2) (S T : Finset α) : Prop where
  common : (S.filter fun i => u i = 0) = T.filter fun i => u i = 0
  sizes : stock u S = stock u T

lemma Compatible.remove (h : Compatible u S T)
    (ha : A ∈ powersetCard k (S.filter fun i => u i = a))
    (hb : B ∈ powersetCard k (T.filter fun i => u i = a))
    (e : a = 0 → A = B) : Compatible u (S \ A) (T \ B) := by
  refine ⟨?_,by rw [stock_sdiff ha,stock_sdiff hb,h.sizes]⟩
  ext i
  have common := Finset.ext_iff.mp h.common i
  have left : i ∈ A → u i = a := fun hi => (mem_filter.mp ((mem_powersetCard.mp ha).1 hi)).2
  have right : i ∈ B → u i = a := fun hi => (mem_filter.mp ((mem_powersetCard.mp hb).1 hi)).2
  simp only [mem_filter,mem_sdiff] at common ⊢
  grind

/-- Run factor for two copies agreeing on the ordered zero packet. -/
def sharedFactor (x y : R) (a : Fin 2) (m k : ℕ) : R :=
  if a = 0 then m.choose k * eulerEval k (x*y)
  else (m.choose k : R)^2 * eulerEval k x * eulerEval k y

/-- For a shared run choose positions and descents just once. For a
hidden run there are two independent choices even at unequal stocks
of the two labels. -/
theorem shared_step (h : Compatible u S T) (hk : 0 < k)
    (hw : ∀ b ∈ w.head?, a ≠ b) (x y z : R)
    (tail : ∀ A ∈ powersetCard k (S.filter fun i => u i = a),
      ∀ B ∈ powersetCard k (T.filter fun i => u i = a), (a = 0 → A = B) →
        paired u (S \ A) (T \ B) w x y = z) :
    paired u S T (List.replicate k a ++ w) x y =
      sharedFactor x y a (stock u S a) k * z := by
  rw [paired_run u S T hk hw,sharedFactor]
  split
  · rename_i ha
    subst a
    rw [← runSum_const u S 0 hk (x*y) z]
    unfold runSum
    refine sum_congr rfl fun A hA => sum_congr rfl fun p hp => ?_
    have ht := hA
    rw [h.common] at ht
    simp only [true_and]
    refine Eq.trans (congrArg (x ^ falls p * ·)
      (runSum_same ht hp y (fun B => paired u (S \ A) (T \ B) w x y))) ?_
    rw [tail A hA A ht (fun _ => rfl),mul_pow,mul_assoc]
  · rename_i ha
    have inner (A : Finset α) (hA : A ∈ powersetCard k (S.filter fun i => u i = a)) :
        (runSum u T a k fun B q => y ^ falls q * paired u (S \ A) (T \ B) w x y) =
          (stock u T a).choose k * eulerEval k y * z := by
      rw [← runSum_const u T a hk y z]
      unfold runSum
      exact sum_congr rfl fun B hB => by simp only [tail A hA B hB (fun e => (ha e).elim)]
    simp only [ha,false_and,ite_false]
    have e := runSum_const u S a hk x ((stock u T a).choose k * eulerEval k y * z)
    refine Eq.trans ?_ (e.trans ?_)
    · unfold runSum
      exact sum_congr rfl fun A hA => sum_congr rfl fun p _ => congrArg (_ * ·) (inner A hA)
    · rw [h.sizes]
      ring

/-- No subset data survive in the evaluated polynomial. -/
theorem paired_eq {S T : Finset α} (h : Compatible u S T) (w : List (Fin 2))
    (hs : #S = w.length) (ht : #T = w.length) (x y : R) :
    paired u S T w x y = runWith (sharedFactor x y) (stock u S) w := by
  match w with
  | [] =>
    have es : S = ∅ := by simpa using hs
    have et : T = ∅ := by simpa using ht
    rw [es,et,runWith]
    simp [paired,realize,orders,internal,sum_filter]
  | b :: rest =>
    obtain ⟨k,tail,pos,dec,bound,short⟩ := exists_run b rest
    rw [dec,List.length_append,List.length_replicate] at hs ht
    rw [dec,runWith_step _ pos bound]
    apply shared_step h pos bound
    intro A ha B hb e
    have len {S A : Finset α} (hs : #S = k + tail.length)
        (ha : A ∈ powersetCard k (S.filter fun i => u i = b)) : #(S \ A) = tail.length := by
      obtain ⟨le,card⟩ := mem_powersetCard.mp ha
      rw [card_sdiff_of_subset (le.trans (filter_subset _ _)),card,hs,Nat.add_sub_cancel_left]
    rw [paired_eq (h.remove ha hb e) tail (len hs ha) (len ht hb),stock_sdiff ha]
termination_by w.length
decreasing_by exact short

/-- Sum over the two starting labels after fixing how many positions
remain in each packet. -/
def sharedBatch (x y : R) (c : Fin 2 → ℕ) (a : Fin 2) (n : ℕ) : R :=
  ∑ w ∈ starts a n, (x*y)^falls w * runWith (sharedFactor x y) c w

lemma sharedBatch_zero (x y : R) (c : Fin 2 → ℕ) (a : Fin 2) :
    sharedBatch x y c a 0 = 1 := by
  have e : starts a 0 = {[]} := by ext w; simp [mem_starts]; grind
  rw [sharedBatch,e,sum_singleton]
  simp [falls,TauCeti.descentSet_eq_empty_of_le_one,runWith]

lemma sharedBatch_step (x y : R) (c : Fin 2 → ℕ) (a : Fin 2) (hn : 0 < n) :
    sharedBatch x y c a n = ∑ k ∈ Icc 1 n, sharedFactor x y a (c a) k *
      (x*y)^(boundary a (n-k)) *
      sharedBatch x y (Function.update c a (c a - k)) (other a) (n-k) := by
  rw [sharedBatch,sum_starts hn]
  refine sum_congr rfl fun k hk => ?_
  have pos : 0 < k := (mem_Icc.mp hk).1
  rw [sharedBatch,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have ne : ∀ b ∈ w.head?, a ≠ b :=
    fun b hb => other_iff.mp ((mem_starts.mp hw).2 b hb)
  rw [falls_run pos hw,pow_add,runWith_step _ pos ne]
  ring

lemma paired_univ (u w : Fin n → Fin 2) (x y : R) :
    paired u univ univ (List.ofFn w) x y =
      ∑ p ∈ univ.filter (fun p : Perm (Fin n) => u ∘ p = w),
        x ^ internal u (List.ofFn p) *
        ∑ q ∈ univ.filter (fun q : Perm (Fin n) => u ∘ q = w),
          y ^ internal u (List.ofFn q) *
            if visible u ∘ p = visible u ∘ q then 1 else 0 := by
  have h : #(univ : Finset (Fin n)) = n := by simp
  have emb : ⇑(univ.orderEmbOfFin h) = id := by
    exact (orderEmbOfFin_unique h (fun _ => mem_univ _) strictMono_id).symm
  simp only [paired,realize,sum_filter,sum_orders _ h,emb,Function.id_comp,
    List.map_ofFn,List.ofFn_injective.eq_iff]

theorem shared_by_word (u : Fin n → Fin 2) (h : Monotone u) (x y : R) :
    (∑ pq ∈ matching (visible u), x ^ descentCount n pq.1 * y ^ descentCount n pq.2) =
      ∑ w : Fin n → Fin 2, (x*y) ^ #(TauCeti.descentSet w) *
        runWith (sharedFactor x y) (stock u univ) (List.ofFn w) := by
  rw [matching,sum_filter,Fintype.sum_prod_type]
  rw [← sum_fiberwise_of_maps_to (g := fun p : Perm (Fin n) => u ∘ p)
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun w _ => ?_
  rw [← paired_eq (show Compatible u univ univ from ⟨rfl,rfl⟩) _ (by simp) (by simp),
    paired_univ,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have ep := (mem_filter.mp hp).2
  rw [sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have iff : (∀ i, visible u (q i) = visible u (p i)) ↔ visible u ∘ p = visible u ∘ q :=
    ⟨fun e => funext fun i => (e i).symm, fun e i => (congrFun e i).symm⟩
  simp only [iff]
  by_cases e : visible u ∘ p = visible u ∘ q
  · have eq : u ∘ q = w := by
      rw [← ep]
      funext i
      have hi := congrFun e i
      simp only [Function.comp_apply,visible] at hi ⊢
      split_ifs at hi <;> simp at hi <;> omega
    rw [ite_eq_left e,ite_eq_left eq,ite_eq_left e,order_descents h,order_descents h,ep,eq,pow_add,pow_add,mul_pow]
    ring
  · simp [e]

end Shufflemath.HumanTime.PacketMoment
