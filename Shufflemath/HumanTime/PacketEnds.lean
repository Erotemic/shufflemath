module

public import Shufflemath.HumanTime.PacketScript
public import Shufflemath.HumanTime.ShortPaths

@[expose] public section

/-! A packet can be specified by the original names of the cards or by
their final places. Interchanging these two descriptions transposes
the count tests. No stochastic assumption on a reversed script is needed. -/

namespace Shufflemath.HumanTime.Packets

open Multiset Equiv

set_option linter.unusedSectionVars false

variable {Ω : Type*} [Inhabited Ω] {n m s t : ℕ} {P Q : Layout Ω} {x y : Bag Ω}
  {f g : Ω → Perm (Fin n)}

def marked (f : Ω → Perm (Fin n)) (A : Finset (Fin n)) : Bag Ω :=
  fun w => A.val.map fun i => (f w i).val

@[simp] lemma size_marked (f : Ω → Perm (Fin n)) (A : Finset (Fin n)) :
    size (marked f A) = A.card := by simp [size,marked]

lemma simple_marked (f : Ω → Perm (Fin n)) (A : Finset (Fin n)) : Simple (marked f A) :=
  fun w => A.nodup.map (Fin.val_injective.comp (f w).injective)

/-- A description by a fixed multiset of labels is closed under joining. -/
def Named (f : Ω → Perm (Fin n)) (x : Bag Ω) : Prop :=
  ∃ l : Multiset (Fin n), ∀ w, x w = l.map fun i => (f w i).val

lemma Named.add (a : Named f x) (b : Named f y) : Named f (x+y) := by
  obtain ⟨l,h⟩ := a
  obtain ⟨r,k⟩ := b
  exact ⟨l+r, fun w => by simp [h w,k w]⟩

lemma Named.set (a : Named f x) (simple : Simple x) : ∃ A, x = marked f A := by
  obtain ⟨l,h⟩ := a
  have nd := simple default
  rw [h] at nd
  exact ⟨⟨l,Multiset.Nodup.of_map _ nd⟩, funext h⟩

lemma marked_sub {A B : Finset (Fin n)} (h : A ⊆ B) : marked f A ≤ marked f B :=
  fun _ => Multiset.map_le_map (Finset.val_le_iff.mpr h)

def count (f g : Ω → Perm (Fin n)) (A B : Finset (Fin n)) (w : Ω) :=
  hits (marked f A) (marked g B) w

lemma count_swap (A B : Finset (Fin n)) (w : Ω) : count f g A B w = count g f B A w :=
  hits_symm (simple_marked _ _) (simple_marked _ _) w

open Finset in
/-- Three tests which a well-shuffled deck must pass at these sizes. -/
structure Spread (m : ℕ) (f g : Ω → Perm (Fin n)) : Prop where
  missing : ∀ A B, (#A = 1 ∧ #B ≤ m ∨ #A ≤ m ∧ #B = 1) → ∃ w, count f g A B w < 1
  quota : ∀ A B, #A ≤ m → #B ≤ m → ∃ w, 2 * count f g A B w + 1 < m
  width : ∀ A B, #A ≤ m → #B ≤ m →
    (m ≤ #A + 1 ∧ n ≤ 3 * #B ∨ m ≤ #B + 1 ∧ n ≤ 3 * #A) →
    ∃ w w', count f g A B w + 2 < count f g A B w'

lemma Spread.swap (h : Spread m f g) : Spread m g f where
  missing A B small := by
    obtain ⟨w,e⟩ := h.missing B A (by tauto)
    exact ⟨w,by rwa [count_swap]⟩
  quota A B ha hb := by
    obtain ⟨w,e⟩ := h.quota B A hb ha
    exact ⟨w,by rwa [count_swap]⟩
  width A B ha hb big := by
    obtain ⟨w,v,e⟩ := h.width B A hb ha (by tauto)
    exact ⟨w,v,by rwa [count_swap _ _ w,count_swap _ _ v]⟩

lemma Spread.no_fixed (h : Spread m f g) (hm : 0 < m) (i j : Fin n)
    (same : ∀ w, f w i = g w j) : False := by
  obtain ⟨w,lt⟩ := h.missing {i} {j} (.inl (by simp; exact hm))
  simp [count,hits,marked,same] at lt

lemma Spread.wide (h : Spread m f g) (p : Full m P) (q : Full m Q) (sizeP : size P.sum = n)
    (a : ∀ x ∈ P, Named f x) (b : ∀ y ∈ Q, Named g y) : Wide m P Q where
  escape := by
    intro R t x y l hx hy le
    have r := p.next l
    have small := r.small x hx
    have yb := (q.small y hy).le
    obtain ⟨A,rfl⟩ := (l.joins a (fun _ _ => Named.add) x hx).set (simple_of_le (below hx) r.simple)
    obtain ⟨B,rfl⟩ := (b y hy).set (simple_of_le (below hy) q.simple)
    rw [size_marked] at yb
    obtain ⟨i,hi⟩ := Finset.card_pos.mp ((size_marked f A) ▸ small.pos)
    have sub : marked f {i} ≤ marked g B := (marked_sub (Finset.singleton_subset_iff.mpr hi)).trans le
    obtain ⟨w,c⟩ := h.missing {i} B (.inl ⟨by simp,yb⟩)
    rw [count_swap,count,hits_full sub] at c
    simp [marked] at c
  varies := by
    intro R t x y l hx hy big large
    have r := p.next l
    have xb := (r.small x hx).le
    have yb := (q.small y hy).le
    obtain ⟨A,rfl⟩ := (l.joins a (fun _ _ => Named.add) x hx).set (simple_of_le (below hx) r.simple)
    obtain ⟨B,rfl⟩ := (b y hy).set (simple_of_le (below hy) q.simple)
    simp only [size_marked,sizeP] at xb yb big large
    exact h.width A B xb yb (.inl ⟨big,large⟩)
  bypass := by
    intro x y z hx hy sm zx zy
    have xb := (p.small x hx).le
    have yb := (q.small y hy).le
    obtain ⟨A,rfl⟩ := (a x hx).set (simple_of_le (below hx) p.simple)
    obtain ⟨B,rfl⟩ := (b y hy).set (simple_of_le (below hy) q.simple)
    simp only [size_marked] at xb yb
    obtain ⟨w,c⟩ := h.quota A B xb yb
    have le := hits_mono (marked f A) zy w
    rw [hits_full zx,sm.fixed] at le
    unfold count at c
    omega

/-- Original names on the identity deck. -/
def names (Ω : Type*) (n : ℕ) : Ω → Perm (Fin n) := fun _ => 1

lemma Constant.named (a : Constant x) (le : x default ≤ Multiset.range n) (hn : 0 < n) :
    Named (names Ω n) x := by
  let : NeZero n := ⟨hn.ne'⟩
  refine ⟨(x default).map (Fin.ofNat n),fun w => ?_⟩
  rw [a w, map_map]
  refine (map_id _).symm.trans (Multiset.map_congr rfl fun k hk => ?_)
  exact (Nat.mod_eq_of_lt (Multiset.mem_range.mp (mem_of_le le hk))).symm

/-- The visible strips have fixed position sets. An oversize strip would
even have its first card fixed, contradicting the singleton test. -/
lemma ends_of_moving (moving : ∀ i j, (∀ w, i = g w j) → False)
    {bs : List (Strip Ω)} (good : ∀ b ∈ bs, Good m b) (idx : List (Fin n))
    (order : ∀ w, read bs w = idx.map fun i => (g w i).val) :
    FitsHand m (pieces bs) ∧ ∀ y ∈ pieces bs, Named g y := by
  induction bs generalizing idx with
  | nil => simp [FitsHand]
  | cons b bs ih =>
    obtain ⟨pos,len,constant⟩ := good b (by simp)
    let k := (b default).length
    have part (w : Ω) : b w = (idx.take k).map fun i => (g w i).val := by
      rw [List.map_take,←order,read_cons,show k = (b w).length from (len w).symm,List.take_left]
    obtain ⟨sm,labels⟩ := ih (fun a ha => good a (by simp [ha])) (idx.drop k) (fun w => by
      rw [List.map_drop,←order,read_cons,show k = (b w).length from (len w).symm,List.drop_left])
    have le : k ≤ m := by
      by_contra! big
      cases e : idx.take k with
      | nil => rw [part default,e] at pos; simp at pos
      | cons i l =>
        apply moving (g default i) i
        intro w
        have eq := constant big w
        rw [part w,part default,e,List.map_cons,List.map_cons] at eq
        exact Fin.ext (List.cons.inj eq).1.symm
    rw [pieces_cons,fits_cons,forall_mem_cons]
    exact ⟨⟨⟨pos,le,len⟩,sm⟩,⟨↑(idx.take k),fun w => by simp [bag,part w]⟩,labels⟩

theorem Spread.cost (h : Spread m (names Ω n) g) (hm : 0 < m) (big : 2*m ≤ n+1)
    (lt : m < n) {bs : List (Strip Ω)} (good : ∀ b ∈ bs, Good m b)
    (order : ∀ w, read bs w = deck (g w))
    (total : ∀ w, (pieces bs).sum w = Multiset.range n)
    {k : ℕ} (built : Built m k (pieces bs)) : 6 ≤ k := by
  obtain ⟨small,fin⟩ := ends_of_moving (g := g) (h.no_fixed hm) good (List.finRange n) (fun w => by
    rw [order]; exact List.ext_getElem (by simp [deck]) (by simp [deck]))
  have sz : size (pieces bs).sum = n := by simp [size,total]
  have q : Full m (pieces bs) :=
    ⟨small,fun w => by rw [total]; exact Multiset.nodup_range _,
      by rwa [sz],by rwa [sz]⟩
  obtain ⟨I,s,t,path,cost,fixed⟩ := built
  have p := q.next path.reverse
  have initial (x) (hx : x ∈ I) : Named (names Ω n) x :=
    (fixed _ hx).named (by rw [← total default,← path.total]; exact below hx default) (by omega)
  exact le_trans ((h.wide p q (path.total ▸ sz) initial fin).five
    (h.swap.wide q p sz fin initial) p path) cost

universe u

/-- Reason simultaneously about all outcomes in a set of probability one.
The final packets come with the deck order, their joint contents and a
path budget. Any event excluded by this family is null for the actual law. -/
theorem with_outcomes {ι : Type u} [DecidableEq ι] [Fintype ι] {as : Script ι} {r r' : ι}
    {T : ((ι → List ℕ) → ℝ) → ℝ} (h : as.Plays m n r r') (H : Handled n r as T)
    (hn : 0 < n) {goal : Prop}
    (prove : ∀ {Ω : Type u} [Inhabited Ω] (g : Ω → Perm (Fin n)) (bs : List (Strip Ω)),
      (∀ (P : List ℕ → Prop), (∀ w, ¬ P (deck (g w))) → Never T fun S => P (S r')) →
      (∀ b ∈ bs, Good m b) → (∀ w, read bs w = deck (g w)) →
      (∀ w, (pieces bs).sum w = Multiset.range n) →
      Built m (1 + as.total Action.cutCount (newView n r)) (pieces bs) → goal) : goal := by
  obtain ⟨E,sure,all⟩ := Packets.terminal h H hn
  have L := H.isLaw h.legal
  let Ω := {S : ι → List ℕ // E S ∧ Fits n S (as.view (newView n r))}
  obtain ⟨start,fit,e⟩ := sure.exists L
  let _ : Inhabited Ω := ⟨⟨start,e,fit⟩⟩
  choose g eq using fun w : Ω => w.property.2.deck h.ends
  have order (w : Ω) : w.val r' = deck (g w) := by rw [eq w, onePile_same]
  obtain ⟨bs,good,readS,built⟩ := all (fun w : Ω => w.val) (fun w => w.property.1)
  have total (w : Ω) : (pieces bs).sum w = Multiset.range n := by
    rw [read_sum,readS,← w.property.2.cards,eq w,onePile_same]
    exact (sum_onePile r' (deck (g w)) (fun l : List ℕ => (l : Multiset ℕ)) rfl).symm
  refine prove g bs ?_ good (fun w => (readS w).trans (order w)) total built
  intro P hp
  exact Never.mono L sure fun S fits bad inside =>
    hp ⟨S,inside,fits⟩ (by rw [← order]; exact bad)

end Shufflemath.HumanTime.Packets
