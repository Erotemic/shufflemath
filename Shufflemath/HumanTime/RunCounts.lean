module

public import Shufflemath.HumanTime.PacketRuns

@[expose] public section

/-!
# Counting the internal orders of a packet run

Positions allocated to earlier runs need not form intervals. Arbitrary
finite sets of remaining positions support the same Eulerian calculation.
-/

namespace Shufflemath.HumanTime.PacketMoment

open Equiv FiniteDeck Finset

variable {α β R : Type*} [LinearOrder α] [LinearOrder β] [CommSemiring R]
  {S T : Finset α} {p q : List α} {u : α → β} {w : List β} {n : ℕ}

noncomputable def orders (S : Finset α) : Finset (List α) :=
  S.toList.permutations.toFinset

lemma mem_orders : p ∈ orders S ↔ p.Nodup ∧ p.toFinset = S := by
  rw [orders,List.mem_toFinset,List.mem_permutations]
  have nd := Finset.nodup_toList S
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr nd, (List.toFinset_eq_of_perm _ _ h).trans (toList_toFinset S)⟩
  · rintro ⟨h,e⟩
    exact List.perm_of_nodup_nodup_toFinset_eq h nd (by simpa)

lemma length_order (h : p ∈ orders S) : p.length = #S := by
  obtain ⟨hp,he⟩ := mem_orders.mp h
  rw [← he,List.toFinset_card_of_nodup hp]

lemma sum_orders (S : Finset α) (e : #S = n) (f : List α → R) :
    ∑ p ∈ orders S, f p =
      ∑ σ : Perm (Fin n), f (List.ofFn (S.orderEmbOfFin e ∘ σ)) := by
  let arrange (σ : Perm (Fin n)) := List.ofFn (S.orderEmbOfFin e ∘ σ)
  have inj : Function.Injective arrange := by
    intro a b h
    apply Equiv.ext
    intro i
    exact (S.orderEmbOfFin e).injective (congrFun (List.ofFn_injective h) i)
  have eq : univ.image arrange = orders S := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨σ,_,rfl⟩ := mem_image.mp hp
      refine mem_orders.mpr ⟨List.nodup_ofFn.mpr ((S.orderEmbOfFin e).injective.comp σ.injective),?_⟩
      ext x
      simp only [arrange,List.mem_toFinset,List.mem_ofFn,Function.comp_apply]
      rw [← mem_coe,← S.range_orderEmbOfFin e]
      change x ∈ Set.range (S.orderEmbOfFin e ∘ σ) ↔ _
      rw [σ.surjective.range_comp]
    · rw [card_image_of_injective _ inj,card_univ,Fintype.card_perm,Fintype.card_fin,
        orders,List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
        List.length_permutations,length_toList,e]
  rw [← eq,sum_image inj.injOn]

/-- Eulerian polynomial of a single nonempty run. -/
def eulerEval (n : ℕ) (x : R) : R :=
  ∑ d ∈ range n, ((eulerRow n).getD d 0 : R) * x^d

theorem orders_euler (S : Finset α) (e : #S = n) (hn : 0 < n) (x : R) :
    ∑ p ∈ orders S, x ^ falls p = eulerEval n x := by
  rw [sum_orders S e]
  simp only [falls,List.descentSet_get_ofFn,(S.orderEmbOfFin e).strictMono.descentSet_comp,
    Perm.card_descentSet,descentCount_eq_perm]
  exact sum_descents hn (fun d => x^d)


noncomputable def realize (u : α → β) (S : Finset α) (w : List β) : Finset (List α) :=
  (orders S).filter fun p => p.map u = w

noncomputable def weight (u : α → β) (S : Finset α) (w : List β) (x : R) : R :=
  ∑ p ∈ realize u S w, x ^ internal u p

theorem weight_univ (label w : Fin n → β) (x : R) :
    weight label univ (List.ofFn w) x = runs label w x := by
  have h : #(univ : Finset (Fin n)) = n := by simp
  have emb : ⇑(univ.orderEmbOfFin h) = id := by
    exact (orderEmbOfFin_unique h (fun _ => mem_univ _) strictMono_id).symm
  rw [weight,realize,sum_filter,sum_orders _ h,runs,sum_filter]
  simp only [emb,Function.id_comp,List.map_ofFn,List.ofFn_injective.eq_iff,funext_iff,
    Function.comp_apply]


variable {a : β}

lemma internal_append (hp : ∀ z ∈ p, u z = a) (hn : p ≠ [])
    (hq : ∀ z ∈ q.head?, a ≠ u z) :
    internal u (p ++ q) = falls p + internal u q := by
  have c : p.IsChain fun x y => same u x y := by
    apply List.Pairwise.isChain
    have h : ∀ x ∈ p, ∀ y ∈ p, same u x y = true :=
      fun x hx y hy => by simp [same,hp x hx,hp y hy]
    exact List.pairwise_of_forall_mem_list h
  unfold internal
  rw [List.splitBy_append, List.splitBy_of_isChain hn c]
  · simp [ranked_eq]
  · intro x hx y hy
    simp [same,hp x (List.mem_of_mem_getLast? hx),hq y hy]

lemma orders_append :
    p ++ q ∈ orders S ↔ p ∈ orders p.toFinset ∧ p.toFinset ⊆ S ∧
      q ∈ orders (S \ p.toFinset) := by
  simp only [mem_orders,List.nodup_append,List.toFinset_append,and_true]
  constructor
  · rintro ⟨⟨ha,hb,h⟩,rfl⟩
    refine ⟨ha,subset_union_left,hb,?_⟩
    ext x
    simp only [mem_sdiff,mem_union,List.mem_toFinset]
    grind
  · rintro ⟨ha,hs,hb,e⟩
    refine ⟨⟨ha,hb,?_⟩,by rw [e,union_sdiff_of_subset hs]⟩
    rintro x hx _ hy rfl
    have h := List.mem_toFinset.mpr hy
    rw [e] at h
    exact (mem_sdiff.mp h).2 (List.mem_toFinset.mpr hx)


private lemma take_run (h : p ∈ realize u S (List.replicate n a ++ w)) :
    (p.take n).toFinset ∈ powersetCard n (S.filter fun i => u i = a) ∧
    p.take n ∈ orders (p.take n).toFinset ∧
    p.drop n ∈ realize u (S \ (p.take n).toFinset) w := by
  obtain ⟨ord,e⟩ := mem_filter.mp h
  have top : (p.take n).map u = List.replicate n a := by
    rw [List.map_take,e,List.take_left' (List.length_replicate ..)]
  have len : (p.take n).length = n := by simpa using congrArg List.length top
  have cols := List.map_eq_replicate_iff.mp (top.trans (by rw [len]))
  have both : p.take n ++ p.drop n ∈ orders S := by simpa
  obtain ⟨first,le,last⟩ := orders_append.mp both
  refine ⟨mem_powersetCard.mpr ⟨fun x hx => mem_filter.mpr
    ⟨le hx,cols _ (List.mem_toFinset.mp hx)⟩,(length_order first).symm.trans len⟩,
    first,mem_filter.mpr ⟨last,?_⟩⟩
  rw [List.map_drop,e,List.drop_left' (List.length_replicate ..)]

private lemma put_run (ht : T ∈ powersetCard n (S.filter fun i => u i = a))
    (hp : p ∈ orders T) (hq : q ∈ realize u (S \ T) w) :
    p ++ q ∈ realize u S (List.replicate n a ++ w) ∧
    ((p ++ q).take n).toFinset = T := by
  obtain ⟨le,card⟩ := mem_powersetCard.mp ht
  have eq := (mem_orders.mp hp).2
  have len := (length_order hp).trans card
  have cp : ∀ z ∈ p, u z = a := fun z hz =>
    (mem_filter.mp (le (eq ▸ List.mem_toFinset.mpr hz))).2
  obtain ⟨last,e⟩ := mem_filter.mp hq
  refine ⟨mem_filter.mpr ⟨orders_append.mpr ?_,?_⟩,by rw [List.take_left' len,eq]⟩
  · rw [eq]
    exact ⟨hp,le.trans (filter_subset _ _),last⟩
  · rw [List.map_append,List.map_eq_replicate_iff.mpr cp,e,len]

/-- Sum over the possible first runs of the given length and label.
The continuation receives both the set of chosen positions and their order. -/
noncomputable def runSum (u : α → β) (S : Finset α) (a : β) (n : ℕ)
    (f : Finset α → List α → R) : R :=
  ∑ T ∈ powersetCard n (S.filter fun i => u i = a), ∑ p ∈ orders T, f T p

/-- Expose the first run without discarding information about its order.
This allows a second arrangement to depend on the positions in the first. -/
theorem weighted_run (u : α → β) (S : Finset α) (hn : 0 < n)
    (hw : ∀ b ∈ w.head?, a ≠ b) (x : R) (f : List α → R) :
    (∑ p ∈ realize u S (List.replicate n a ++ w), x ^ internal u p * f p) =
      runSum u S a n fun T p => x ^ falls p *
        ∑ q ∈ realize u (S \ T) w, x ^ internal u q * f (p ++ q) := by
  unfold runSum
  rw [← sum_fiberwise_of_maps_to (g := fun p => (p.take n).toFinset)
    (t := powersetCard n (S.filter fun i => u i = a)) (fun _ h => (take_run h).1)]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨le,card⟩ := mem_powersetCard.mp ht
  simp only [mul_sum]
  rw [← sum_product']
  symm
  refine sum_bij (fun pq _ => pq.1 ++ pq.2) ?_ ?_ ?_ ?_
  · intro pq h
    exact mem_filter.mpr (put_run ht (mem_product.mp h).1 (mem_product.mp h).2)
  · intro p hp q hq e
    exact Prod.ext_iff.mpr (List.append_inj e
      ((length_order (mem_product.mp hp).1).trans (length_order (mem_product.mp hq).1).symm))
  · intro p hp
    obtain ⟨h,rfl⟩ := mem_filter.mp hp
    exact ⟨(p.take n,p.drop n),mem_product.mpr (take_run h).2,List.take_append_drop ..⟩
  · rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    have cp : ∀ z ∈ p, u z = a := fun z hz =>
      (mem_filter.mp (le ((mem_orders.mp hp).2 ▸ List.mem_toFinset.mpr hz))).2
    have cq : ∀ z ∈ q.head?, a ≠ u z := by
      intro z hz
      apply hw
      rw [← (mem_filter.mp hq).2,List.head?_map]
      exact Option.mem_map.mpr ⟨z,hz,rfl⟩
    have len : p.length = n := (length_order hp).trans card
    have ne : p ≠ [] := by intro e; simp [e] at len; omega
    dsimp only
    rw [internal_append cp ne cq,pow_add,mul_assoc]

/-- Choose the positions of the first run, sum over their orders by
descents, and continue with all the other positions. The tail may be empty. -/
theorem first_run (u : α → β) (S : Finset α) (hn : 0 < n)
    (hw : ∀ b ∈ w.head?, a ≠ b) (x : R) :
    weight u S (List.replicate n a ++ w) x =
      ∑ T ∈ powersetCard n (S.filter fun i => u i = a),
        eulerEval n x * weight u (S \ T) w x := by
  have h := weighted_run u S hn hw x (fun _ => 1)
  simp only [mul_one,runSum,← sum_mul] at h
  unfold weight
  refine h.trans (sum_congr rfl fun T ht => ?_)
  rw [orders_euler T (mem_powersetCard.mp ht).2 hn]

/-- How many positions of each label remain. -/
def stock (u : α → β) (S : Finset α) (b : β) : ℕ := #(S.filter fun i => u i = b)

lemma stock_sdiff (h : T ∈ powersetCard n (S.filter fun i => u i = a)) :
    stock u (S \ T) = Function.update (stock u S) a (stock u S a - n) := by
  obtain ⟨le,e⟩ := mem_powersetCard.mp h
  funext b
  by_cases hba : b = a
  · subst b
    rw [Function.update_self,stock,stock,← e,← card_sdiff_of_subset le]
    congr 1
    ext
    simp [and_assoc,and_comm]
  · rw [Function.update_of_ne hba,stock,stock]
    congr 1
    ext x
    simp only [mem_filter,mem_sdiff]
    have : x ∈ T → u x = a := fun h => (mem_filter.mp (le h)).2
    grind

/-- Evaluate a packet word with a local factor depending on the label,
the available number of positions for it, and the length of its next run. -/
def runWith (f : β → ℕ → ℕ → R) (c : β → ℕ) (word : List β) : R :=
  match word with
  | [] => 1
  | b :: rest =>
    let k := (rest.takeWhile (· == b)).length + 1
    f b (c b) k * runWith f (Function.update c b (c b - k)) (rest.dropWhile (· == b))
termination_by word.length
decreasing_by exact Nat.lt_succ_of_le (List.dropWhile_sublist _).length_le

/-- One step in the count for a fixed word. No residual subset occurs on the right. -/
lemma runWith_step (c : β → ℕ) (hn : 0 < n) (hw : ∀ b ∈ w.head?, a ≠ b)
    (f : β → ℕ → ℕ → R) :
    runWith f c (List.replicate n a ++ w) =
      f a (c a) n * runWith f (Function.update c a (c a - n)) w := by
  obtain _ | n := n
  · omega
  have good : ∀ b ∈ List.replicate n a, (b == a) = true :=
    fun _ h => by simp [List.eq_of_mem_replicate h]
  rw [List.replicate_succ,List.cons_append,runWith,List.takeWhile_append_of_pos good,
    List.dropWhile_append_of_pos good]
  cases w with
  | nil => simp
  | cons b w =>
    have h : b ≠ a := (hw b (by simp)).symm
    simp [h]

/-- Read a packet word run by run. At each step one binomial coefficient
counts every choice of positions, including the case of insufficient stock. -/
def runEval (x : R) (c : β → ℕ) (word : List β) : R :=
  runWith (fun _ m k => (m.choose k : R) * eulerEval k x) c word

lemma runEval_step (c : β → ℕ) (hn : 0 < n) (hw : ∀ b ∈ w.head?, a ≠ b) (x : R) :
    runEval x c (List.replicate n a ++ w) =
      ((c a).choose n : R) * (eulerEval n x *
        runEval x (Function.update c a (c a - n)) w) := by
  unfold runEval
  rw [runWith_step _ hn hw,mul_assoc]

/-- Maximal constant prefix of a nonempty word. -/
lemma exists_run (b : β) (rest : List β) :
    ∃ k tail, 0 < k ∧ b :: rest = List.replicate k b ++ tail ∧
      (∀ a ∈ tail.head?, b ≠ a) ∧ tail.length < (b :: rest).length := by
  let k := (rest.takeWhile (· == b)).length + 1
  let tail := rest.dropWhile (· == b)
  have dec : b :: rest = List.replicate k b ++ tail := by
    have eq : rest.takeWhile (· == b) = List.replicate (k-1) b := by
      apply List.eq_replicate_of_mem
      intro a ha
      simpa using List.all_eq_true.mp (List.all_takeWhile (p := (· == b)) (l := rest)) a ha
    rw [show k = k - 1 + 1 by unfold k; omega,List.replicate_succ,← eq,List.cons_append]
    rw [List.takeWhile_append_dropWhile]
  have bound : ∀ a ∈ tail.head?, b ≠ a := by
    intro a ha
    have h := List.head?_dropWhile_not (· == b) rest
    change tail.head? = some a at ha
    change (match tail.head? with | some y => (y == b) = false | none => True) at h
    rw [ha] at h
    exact (show a ≠ b by simpa using h).symm
  have pos : 0 < k := Nat.succ_pos _
  exact ⟨k,tail,pos,dec,bound,Nat.lt_succ_of_le (List.dropWhile_sublist _).length_le⟩

/-- On words of the right length the recursion gives exactly the sum
over all orders. An impossible word contributes zero. -/
theorem weight_eq (u : α → β) (S : Finset α) (w : List β) (e : #S = w.length) (x : R) :
    weight u S w x = runEval x (stock u S) w := by
  match w with
  | [] =>
    have h : S = ∅ := by simpa using e
    rw [h,runEval,runWith]
    simp [weight,realize,orders,internal,sum_filter]
  | b :: rest =>
    obtain ⟨k,tail,pos,dec,bound,short⟩ := exists_run b rest
    rw [dec] at e ⊢
    rw [first_run u S pos bound,runEval_step _ pos bound]
    refine (sum_congr rfl (g := fun _ => eulerEval k x *
      runEval x (Function.update (stock u S) b (stock u S b - k)) tail) ?_).trans ?_
    · intro T ht
      obtain ⟨le,card⟩ := mem_powersetCard.mp ht
      have len : #(S \ T) = tail.length := by
        rw [card_sdiff_of_subset (le.trans (filter_subset _ _)),card,e,
          List.length_append,List.length_replicate]
        omega
      rw [weight_eq u (S \ T) tail len x,stock_sdiff ht]
    · rw [sum_const,nsmul_eq_mul,card_powersetCard]
      rfl
termination_by w.length
decreasing_by exact short

theorem runs_eq (label w : Fin n → β) (x : R) :
    runs label w x = runEval x (stock label univ) (List.ofFn w) := by
  rw [← weight_univ,weight_eq _ _ _ (by simp)]

end Shufflemath.HumanTime.PacketMoment
