module

public import Shufflemath.HumanTime.PacketPath

/-!
# From physical scripts to packet paths

Only a cut through a packet creates a split. A cut through a packet too big
to mix is deterministic and can be charged to the initial partition instead.
The same script acts on all members of the family.
-/

@[expose] public section

namespace Shufflemath.HumanTime.Packets

open Multiset

variable {Ω : Type*} [Inhabited Ω] {m : ℕ} {x y z : Bag Ω} {P Q R : Layout Ω} {s t u v : ℕ}

open Classical in
lemma Path.unused (h : Path m P Q s t) (big : m < size x) (hx : x ∈ P) :
    x ∈ Q ∧ Path m (P.erase x) (Q.erase x) s t := by
  induction h with
  | nil => exact ⟨hx,.nil _⟩
  | @split a b p q s t d g ih =>
    have ha : a ≠ x := fun e => big.not_ge (e ▸ d.left.le)
    have hb : b ≠ x := fun e => big.not_ge (e ▸ d.right.le)
    have hc : a+b ≠ x := fun e => big.not_ge (e ▸ d.room)
    have hp : x ∈ p := (mem_cons.mp hx).resolve_left (Ne.symm hc)
    obtain ⟨mem,rest⟩ := ih (by simp [hp])
    simp only [erase_cons_tail _ ha, erase_cons_tail _ hb] at rest
    rw [erase_cons_tail _ hc]
    exact ⟨mem,.split d rest⟩
  | @join a b p q s t d g ih =>
    have ha : a ≠ x := fun e => big.not_ge (e ▸ d.left.le)
    have hb : b ≠ x := fun e => big.not_ge (e ▸ d.right.le)
    have hc : a+b ≠ x := fun e => big.not_ge (e ▸ d.room)
    have hp : x ∈ p := (mem_cons.mp ((mem_cons.mp hx).resolve_left (Ne.symm ha))).resolve_left (Ne.symm hb)
    obtain ⟨mem,rest⟩ := ih (by simp [hp])
    rw [erase_cons_tail _ hc] at rest
    rw [erase_cons_tail _ ha, erase_cons_tail _ hb]
    exact ⟨mem,.join d rest⟩

def Constant (x : Bag Ω) : Prop := ∀ w, x w = x default

/-- The cost is one plus the number of cuts. -/
def Built (m k : ℕ) (P : Layout Ω) : Prop :=
  ∃ I s t, Path m I P s t ∧ card I + s ≤ k ∧ ∀ x ∈ I, Constant x

variable {k : ℕ}

lemma Built.step (h : Built m k P) (g : Path m P Q s t) : Built m (k+s) Q := by
  obtain ⟨I,u,v,a,le,c⟩ := h
  exact ⟨I,_,_,a.trans g,by omega,c⟩

lemma Built.more (h : Built m k P) : Built m (k+1) P := by
  obtain ⟨I,u,v,a,le,c⟩ := h
  exact ⟨I,_,_,a,by omega,c⟩

lemma Built.divide (h : Built m k ((x+y) ::ₘ P))
    (d : Divide m x y ∨ m < size (x+y) ∧ Constant x ∧ Constant y) :
    Built m (k+1) (x ::ₘ y ::ₘ P) := by
  classical
  rcases d with d | ⟨big,hx,hy⟩
  · exact h.step (.split d (.nil _))
  obtain ⟨I,s,t,path,cost,fixed⟩ := h
  obtain ⟨mem,rest⟩ := path.reverse.unused big (mem_cons_self _ _)
  rw [erase_cons_head] at rest
  have g := rest.reverse.frame (x ::ₘ y ::ₘ 0)
  simp only [add_cons,add_zero] at g
  refine ⟨_,_,_,g,?_,?_⟩
  · rw [card_cons, card_cons, card_erase_of_mem mem, Nat.pred_eq_sub_one]
    have : 0 < card I := Multiset.card_pos.mpr (fun z => by rw [z] at mem; simp at mem)
    omega
  · simp only [forall_mem_cons]
    exact ⟨hx,hy,fun a ha => fixed _ (mem_of_le (erase_le _ _) ha)⟩

/-- Join the packets of one hand, keeping the rest of the table intact. -/
lemma pool (small : FitsHand m P) (total : size P.sum ≤ m) (ne : P ≠ 0) (R : Layout Ω) :
    ∃ j, Path m (P + R) (P.sum ::ₘ R) 0 j := by
  induction P using Multiset.induction_on generalizing R with
  | empty => contradiction
  | @cons a p ih =>
    obtain ⟨ha,hp⟩ := fits_cons.mp small
    by_cases z : p = 0
    · subst p; exact ⟨0,by simp; exact .nil _⟩
    rw [sum_cons] at total ⊢
    have sub : size p.sum ≤ m := by rw [size_add] at total; omega
    obtain ⟨j,path⟩ := ih hp sub z (a ::ₘ R)
    rw [add_cons, cons_swap] at path
    rw [cons_add]
    have sp : Small m p.sum := by
      refine ⟨?_,sub,?_⟩
      · obtain ⟨b,hb⟩ := exists_mem_of_ne_zero z
        obtain ⟨t,rfl⟩ := exists_cons_of_mem hb
        rw [sum_cons, size_add]
        exact Nat.add_pos_left (hp _ (mem_cons_self _ _)).pos _
      · intro w
        clear path total ih sub z small ne
        induction p using Multiset.induction_on with
        | empty => rfl
        | cons b p g =>
          obtain ⟨hb,hp⟩ := fits_cons.mp hp
          simp [hb.fixed,g hp]
    exact ⟨_,path.trans (.join ⟨ha,sp,total⟩ (.nil _))⟩

abbrev Strip (Ω : Type*) := Ω → List ℕ

def bag (b : Strip Ω) : Bag Ω := fun w => b w

def Good (m : ℕ) (b : Strip Ω) : Prop :=
  0 < (b default).length ∧ (∀ w, (b w).length = (b default).length) ∧
    (m < (b default).length → ∀ w, b w = b default)

def read (bs : List (Strip Ω)) (w : Ω) : List ℕ := bs.flatMap (· w)
def pieces (bs : List (Strip Ω)) : Layout Ω := (bs.map bag : List (Bag Ω))

omit [Inhabited Ω] in section
@[simp] lemma pieces_nil : pieces ([] : List (Strip Ω)) = 0 := rfl
@[simp] lemma pieces_cons (b : Strip Ω) (bs : List (Strip Ω)) :
    pieces (b :: bs) = bag b ::ₘ pieces bs := rfl
@[simp] lemma pieces_append (bs cs : List (Strip Ω)) : pieces (bs ++ cs) = pieces bs + pieces cs := by
  simp [pieces]
@[simp] lemma read_nil (w : Ω) : read [] w = [] := rfl
@[simp] lemma read_cons (b : Strip Ω) (bs : List (Strip Ω)) (w : Ω) :
    read (b :: bs) w = b w ++ read bs w := by simp [read]
@[simp] lemma read_append (bs cs : List (Strip Ω)) (w : Ω) :
    read (bs ++ cs) w = read bs w ++ read cs w := by simp [read]

lemma read_sum (bs : List (Strip Ω)) (w : Ω) : (pieces bs).sum w = (read bs w : Multiset ℕ) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih,bag]

end

lemma read_len (bs : List (Strip Ω)) (w : Ω) (ok : ∀ b ∈ bs, Good m b) :
    (read bs w).length = (read bs default).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih (fun a h => ok a (by simp [h])),(ok b (by simp)).2.1 w]

lemma split_strip {b : Strip Ω} (ok : Good m b) {k : ℕ} (pos : 0 < k) (lt : k < (b default).length) :
    let x := fun w => (b w).take k
    let y := fun w => (b w).drop k
    Good m x ∧ Good m y ∧ bag b = bag x + bag y ∧
      (Divide m (bag x) (bag y) ∨ m < size (bag x + bag y) ∧ Constant (bag x) ∧ Constant (bag y)) := by
  intro x y
  have lx (w : Ω) : (x w).length = k := by simp [x,ok.2.1 w,lt.le]
  have ly (w : Ω) : (y w).length = (b default).length - k := by simp [y,ok.2.1 w]
  have eq : bag b = bag x + bag y := by funext w; simp [bag,x,y]
  have len : size (bag b) = (b default).length := rfl
  refine ⟨⟨by rwa [lx],fun w => by rw [lx,lx],fun h w => ?_⟩,
    ⟨by rw [ly]; omega,fun w => by rw [ly,ly],fun h w => ?_⟩,eq,?_⟩
  · rw [lx] at h; unfold x; rw [ok.2.2 (by omega) w]
  · rw [ly] at h; unfold y; rw [ok.2.2 (by omega) w]
  by_cases h : (b default).length ≤ m
  · left
    refine ⟨⟨?_,?_,fun w => (lx w).trans (lx default).symm⟩,⟨?_,?_,fun w => (ly w).trans (ly default).symm⟩,by rwa [← eq,len]⟩ <;>
      simp only [size,bag,coe_card,lx,ly] <;> omega
  · right
    have f := ok.2.2 (by omega)
    exact ⟨by rw [← eq,len]; omega,fun w => by simp [bag,x,f w], fun w => by simp [bag,y,f w]⟩

lemma cut {bs : List (Strip Ω)} (ok : ∀ b ∈ bs, Good m b) (k : ℕ) (hk : k ≤ (read bs default).length) :
    ∃ l r : List (Strip Ω), (∀ b ∈ l, Good m b) ∧ (∀ b ∈ r, Good m b) ∧
      (∀ w, read bs w = read l w ++ read r w) ∧ (read l default).length = k ∧
      ∀ P j, Built m j (pieces bs + P) → Built m (j+1) (pieces l + pieces r + P) := by
  induction bs generalizing k with
  | nil =>
    simp at hk
    exact ⟨[],[],by simp,by simp,by simp,by simp [hk],fun _ _ h => by simpa using h.more⟩
  | cons b bs ih =>
    obtain ⟨hb,hbs⟩ := List.forall_mem_cons.mp ok
    rw [read_cons,List.length_append] at hk
    by_cases z : k = 0
    · exact ⟨[],b :: bs,by simp,ok,by simp,by simp [z],fun _ _ h => by simpa using h.more⟩
    by_cases split : k < (b default).length
    · obtain ⟨hx,hy,eq,d⟩ := split_strip hb (Nat.pos_of_ne_zero z) split
      refine ⟨[_],_ :: bs,by simpa using hx,List.forall_mem_cons.mpr ⟨hy,hbs⟩,?_,?_,?_⟩
      · intro w; simp [← List.append_assoc]
      · simp [split.le]
      · intro P j h
        rw [pieces_cons,eq,cons_add] at h
        simpa using (show Built m (j+1) (_ ::ₘ _ ::ₘ _) from (cons_swap _ _ _ ▸ h.divide d))
    · obtain ⟨l,r,hl,hr,e,len,f⟩ := ih hbs (k - (b default).length) (by omega)
      refine ⟨b :: l,r,List.forall_mem_cons.mpr ⟨hb,hl⟩,hr,fun w => by simp [e w],
        by rw [read_cons,List.length_append,len]; omega,?_⟩
      intro P j h
      simpa using f (bag b ::ₘ P) j (by simpa using h)

lemma fits_pieces {bs : List (Strip Ω)} (ok : ∀ b ∈ bs, Good m b)
    (bound : (read bs default).length ≤ m) : FitsHand m (pieces bs) := by
  induction bs with
  | nil => simp [FitsHand]
  | cons b bs ih =>
    obtain ⟨h,hs⟩ := List.forall_mem_cons.mp ok
    rw [read_cons,List.length_append] at bound
    rw [pieces_cons,fits_cons]
    exact And.intro ⟨h.1, show (b default).length ≤ m by omega,h.2.1⟩ (ih hs (by omega))

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n : ℕ} {D : ι → List (Option ℕ)}
  {S S' : Ω → ι → List ℕ}

def Table (m k : ℕ) (S : Ω → ι → List ℕ) : Prop :=
  ∃ F : ι → List (Strip Ω), (∀ i b, b ∈ F i → Good m b) ∧
    (∀ i w, read (F i) w = S w i) ∧ Built m k (∑ i, pieces (F i))

open Finset in
omit [Inhabited Ω] in
lemma pair_sum {i j : ι} (h : i ≠ j) (F : ι → List (Strip Ω)) :
    ∑ x, pieces (F x) = pieces (F i) + pieces (F j) +
      ∑ x ∈ (univ.erase i).erase j, pieces (F x) := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (show j ∈ univ.erase i by simp [h.symm]), add_assoc]

open Function Finset in
lemma Table.action (h : Table m k S) {a : Action ι} (legal : a.Legal m D)
    (fits : ∀ w, Fits n (S w) D) (move : ∀ w, a.Moved (S w) (S' w)) :
    Table m (k + a.cutCount D) S' := by
  obtain ⟨F,ok,eq,init⟩ := h
  have len (i) (w) : (read (F i) w).length = (D i).length := by rw [eq,(fits w).length]
  cases a with
  | riffle i =>
    let b := fun w => S' w i
    have perm (w) : (b w).Perm (read (F i) w) := by
      obtain ⟨l,p,e⟩ := move w
      simpa [b,e,eq] using p
    have bl (w) : (b w).length = (D i).length := (perm w).length_eq.trans (len i w)
    have gb : Good m b := ⟨by rw [bl]; have := legal.1; omega,fun w => by rw [bl,bl],
      fun g => False.elim (by rw [bl] at g; exact g.not_ge legal.2)⟩
    refine ⟨update F i [b],?_,?_,?_⟩
    · intro j; by_cases e : j = i
      · subst j; simpa using gb
      · rw [update_of_ne e]; exact ok j
    · intro j w; by_cases e : j = i
      · subst j; simp [b]
      · obtain ⟨l,_,e'⟩ := move w
        simp [e',update_of_ne e,eq]
    · have same : bag b = (pieces (F i)).sum := by
        funext w; rw [read_sum]; exact coe_eq_coe.mpr (perm w)
      have small := fits_pieces (ok i) (by rw [len]; exact legal.2)
      have tot : size (pieces (F i)).sum = (D i).length := by rw [size,read_sum,coe_card,len]
      have ne : pieces (F i) ≠ 0 := by
        intro z; rw [z,sum_zero,size_zero] at tot; have := legal.1; omega
      rw [← add_sum_erase _ _ (mem_univ i)] at init ⊢
      obtain ⟨j,path⟩ := pool small (tot.trans_le legal.2) ne
        (∑ x ∈ univ.erase i, pieces (F x))
      have tail : ∑ x ∈ univ.erase i, pieces (update F i [b] x) = ∑ x ∈ univ.erase i, pieces (F x) :=
        sum_congr rfl fun x hx => by rw [update_of_ne (mem_erase.mp hx).1]
      rw [tail,update_self,pieces_cons,pieces_nil,Multiset.cons_add,zero_add,same]
      exact init.step path

  | cut i j a =>
    obtain ⟨ij,empty,_,lt⟩ := legal
    obtain ⟨l,r,gl,gr,e,sl,f⟩ := Packets.cut (ok i) a (by rw [len]; exact lt.le)
    have empty' : F j = [] := by
      have z := len j default
      rw [empty] at z
      cases hF : F j with
      | nil => rfl
      | cons b bs =>
        have := (ok j b (by simp [hF])).1
        rw [hF,read_cons,List.length_append,List.length_nil] at z; omega
    refine ⟨update (update F j r) i l,?_,?_,?_⟩
    · intro x
      by_cases xi : x = i
      · subst x; rwa [update_self]
      rw [update_of_ne xi]
      by_cases xj : x = j
      · subst x; rwa [update_self]
      rw [update_of_ne xj]; exact ok x
    · intro x w
      have value : S w i = read l w ++ read r w := (eq i w).symm.trans (e w)
      have len' : (read l w).length = a := (read_len l w gl).trans sl
      rw [show S' w = doCut i j a (S w) from move w]
      by_cases xi : x = i
      · subst x; rw [doCut_left,update_self,value,← len',List.take_left]
      by_cases xj : x = j
      · subst x; rw [doCut_right ij,update_of_ne xi,update_self,value,← len',List.drop_left]
      rw [doCut_other xi xj,update_of_ne xi,update_of_ne xj,eq]
    · rw [pair_sum ij] at init ⊢
      rw [empty',pieces_nil,add_zero] at init
      rw [update_self,update_of_ne ij.symm,update_self]
      have tail : ∑ x ∈ (univ.erase i).erase j, pieces (update (update F j r) i l x) =
          ∑ x ∈ (univ.erase i).erase j, pieces (F x) := by
        refine sum_congr rfl fun x hx => ?_
        rw [update_of_ne (mem_erase.mp (mem_erase.mp hx).2).1,update_of_ne (mem_erase.mp hx).1]
      rw [tail]
      exact f _ _ init
  | stack i j =>
    have ij := legal.1
    refine ⟨doStack i j F,?_,?_,?_⟩
    · intro x b
      by_cases xi : x = i
      · subst x; rw [doStack_left ij,List.mem_append]
        exact fun h => h.elim (ok i b) (ok j b)
      by_cases xj : x = j
      · subst x; simp
      rw [doStack_other xi xj]; exact ok x b
    · intro x w
      rw [show S' w = doStack i j (S w) from move w]
      by_cases xi : x = i
      · subst x; simp [doStack_left ij,eq]
      by_cases xj : x = j
      · subst x; simp
      rw [doStack_other xi xj,doStack_other xi xj,eq]
    · rw [pair_sum ij] at init ⊢
      rw [doStack_left ij,doStack_right,pieces_append,pieces_nil,add_zero]
      have tail : ∑ x ∈ (univ.erase i).erase j, pieces (doStack i j F x) =
          ∑ x ∈ (univ.erase i).erase j, pieces (F x) :=
        sum_congr rfl fun x hx => by
          rw [doStack_other (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1]
      rw [tail]; exact init

variable {r r' : ι} {as : Script ι} {T : ((ι → List ℕ) → ℝ) → ℝ}

open Function Finset in
/-- One description for the entire support, including all choices made at
earlier shuffles. A separate decomposition for each outcome would be useless. -/
theorem support (H : Handled n r as T) (legal : as.Legal m (newView n r)) (hn : 0 < n) :
    ∃ E : (ι → List ℕ) → Prop, Sure T E ∧
      ∀ {Ω : Type*} [Inhabited Ω] (S : Ω → ι → List ℕ), (∀ w, E (S w)) →
        Table m (1 + as.total Action.cutCount (newView n r)) S := by
  induction H with
  | new =>
    refine ⟨(· = newDeck n r), ?_, ?_⟩
    · simp [Sure,Never]
    intro Ω inst S e
    let b : Strip Ω := fun _ => List.range n
    refine ⟨onePile r [b], ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = r
      · subst i
        have gb : Good m b := ⟨by simpa [b],fun _ => rfl,fun _ _ => rfl⟩
        simpa [onePile] using gb
      · simp [onePile,h]
    · intro i w
      by_cases h : i = r <;> simp [e w,newDeck,onePile,h,b]
    · rw [sum_eq_single r (fun x _ h => by simp [onePile,h]) (by simp)]
      simp only [onePile,update_self,pieces_cons,pieces_nil]
      exact ⟨_,0,0,.nil _,by simp [Script.total],by simp [Constant,bag,b]⟩
  | @step as T H a X ih =>
    rw [Script.legal_snoc] at legal
    obtain ⟨E,sure,all⟩ := ih legal.1
    refine ⟨fun S' => ∃ S, Fits n S (as.view (newView n r)) ∧ E S ∧ a.Moved S S',
      sure.by (H.isLaw legal.1) X (fun S S' f e h => ⟨S,f,e,h⟩),?_⟩
    intro Ω inst S' h
    choose S fits e mv using h
    rw [Script.total_snoc,← add_assoc]
    exact (all S e).action legal.2 fits mv

open Finset in
theorem terminal (h : as.Plays m n r r') (H : Handled n r as T) (hn : 0 < n) :
    ∃ E : (ι → List ℕ) → Prop, Sure T E ∧
      ∀ {Ω : Type*} [Inhabited Ω] (S : Ω → ι → List ℕ), (∀ w, E (S w)) →
        ∃ bs, (∀ b ∈ bs, Good m b) ∧ (∀ w, read bs w = S w r') ∧
          Built m (1 + as.total Action.cutCount (newView n r)) (pieces bs) := by
  obtain ⟨E,e,g⟩ := support H h.legal hn
  refine ⟨fun S => E S ∧ Fits n S (as.view (newView n r)),
    e.and (Sure.of (H.isLaw h.legal) (fun _ f => f)) (H.isLaw h.legal),?_⟩
  intro Ω inst S a
  obtain ⟨F,good,readF,init⟩ := g S (fun w => (a w).1)
  refine ⟨F r',good _,readF _,?_⟩
  rw [sum_eq_single r' _ (by simp)] at init
  · exact init
  intro i _ ne
  have z := (readF i default).trans ((a default).2.empty (h.ends i ne))
  cases hF : F i with
  | nil => rfl
  | cons b bs =>
    have pos := (good i b (by simp [hF])).1
    have l := congrArg List.length z
    rw [hF,read_cons,List.length_append,List.length_nil] at l
    omega

end Shufflemath.HumanTime.Packets
