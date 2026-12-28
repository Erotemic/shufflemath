module

public import Shufflemath.HumanTime.PacketCounts

@[expose] public section

namespace Shufflemath.HumanTime.Packets

open Multiset

variable {Ω : Type*} [Inhabited Ω] {m : ℕ} {x y z : Bag Ω} {P Q R : Layout Ω} {s t u v : ℕ}

set_option linter.unusedSectionVars false

/-- Tests on the two ends of a path. The left packet can be a union of
initial packets. Each test concerns the support alone. -/
structure Wide (m : ℕ) (P Q : Layout Ω) : Prop where
  escape : ∀ {R t x y}, Path m P R 0 t → x ∈ R → y ∈ Q → ¬ x ≤ y
  varies : ∀ {R t x y}, Path m P R 0 t → x ∈ R → y ∈ Q →
    m ≤ size x + 1 → size P.sum ≤ 3 * size y →
    ∃ w w', hits x y w + 2 < hits x y w'
  bypass : ∀ {x y z}, x ∈ P → y ∈ Q → Small m z → z ≤ x → z ≤ y → 2 * size z + 1 < m

/-- Two full hands. -/
structure Full (m : ℕ) (P : Layout Ω) : Prop where
  small : FitsHand m P
  simple : Simple P.sum
  big : 2*m ≤ size P.sum + 1
  tooBig : m < size P.sum

lemma Full.next (f : Full m P) (g : Path m P Q s t) : Full m Q :=
  ⟨g.fits f.small, g.total ▸ f.simple, by rw [← g.total]; exact f.big,
    by rw [← g.total]; exact f.tooBig⟩

lemma Full.two (f : Full m P) : 2 ≤ card P := by
  have h := f.tooBig.trans_le (size_sum_le f.small)
  by_contra! c
  exact h.not_ge (by simpa using Nat.mul_le_mul_right m (show card P ≤ 1 by omega))

lemma Full.large (f : Full m P) (few : card P ≤ 3) :
    ∃ y ∈ P, size P.sum ≤ 3 * size y := by
  by_contra! bad
  let k := (size P.sum - 1) / 3
  have bound : FitsHand k P := fun z hz =>
    { f.small z hz with le := by have := bad z hz; unfold k; omega }
  have c := (size_sum_le bound).trans (Nat.mul_le_mul_right k few)
  have := f.tooBig
  unfold k at c; omega

lemma Full.half (f : Full m (x ::ₘ y ::ₘ 0)) : m ≤ size x + 1 := by
  have big := f.big
  simp only [sum_cons,sum_zero,add_zero,size_add] at big
  have := (f.small y (by simp)).le
  omega

lemma Wide.at_least_two (w : Wide m P Q) (p : Full m P) (g : Path m P Q s t) : 2 ≤ s := by
  by_contra! bad
  interval_cases s
  · obtain ⟨x,hx⟩ := exists_mem_of_ne_zero (show P ≠ 0 by have := p.two; rintro rfl; simp at this)
    obtain ⟨y,hy,le⟩ := g.preserves hx
    exact w.escape (.nil _) hx hy le
  obtain ⟨a,b,R,u,v,d,l,r,-⟩ := g.first
  have hr := (p.next l).two
  rw [card_cons] at hr
  obtain ⟨x,hx⟩ := exists_mem_of_ne_zero (show R ≠ 0 by rintro rfl; simp at hr)
  obtain ⟨y,hy,le⟩ := r.preserves (mem_cons_of_mem (mem_cons_of_mem hx))
  exact w.escape l (mem_cons_of_mem hx) hy le

lemma Wide.no_two (w : Wide m P Q) (p : Full m P) (g : Path m P Q 2 t)
    (few : card Q ≤ 3) : False := by
  obtain ⟨a,b,R,u,v,d,l,r,-⟩ := g.first
  have f := p.next l
  have clean := f.simple
  have big := f.big
  rw [sum_cons] at clean big
  obtain ⟨sub,small⟩ := two_splits d (fits_cons.mp f.small).2 r clean big
    (fun z hz => .inr fun y hy => w.escape l (mem_cons_of_mem hz) hy)
  rw [size_add (a+b)] at big
  obtain ⟨y,hy,ly⟩ := (p.next g).large few
  rw [← g.total] at ly
  obtain ⟨i,j,diff⟩ := w.varies l (mem_cons_self _ _) hy (by omega) ly
  have := small y hy j i
  omega

/-- Nested marks of almost half the deck differ in at most one card. -/
lemma nested {a b : Bag Ω} (sa : Simple a) (sb : Simple b) (ha : Small m a)
    (hb : Small m b) (la : m ≤ size a + 1) (lb : m ≤ size b + 1)
    (close : a ≤ b ∨ b ≤ a) (sy : Simple y) (i j : Ω)
    (le : hits b y i ≤ hits b y j + 1) : hits a y i ≤ hits a y j + 2 := by
  rw [hits_symm sa sy,hits_symm sa sy]
  have h {c d : Bag Ω} (l : c ≤ d) (w : Ω) :
      hits y d w + card (c w) ≤ hits y c w + card (d w) := by
    obtain ⟨e,r⟩ := exists_add_of_le l
    rw [r,hits_add,Pi.add_apply,card_add]
    have := hits_le y e w
    omega
  rw [hits_symm sb sy,hits_symm sb sy] at le
  have := ha.le
  have := hb.le
  rcases close with l|l
  · have := hits_mono y l i
    have z := h l j
    rw [ha.fixed,hb.fixed] at z
    omega
  · have := hits_mono y l j
    have z := h l i
    rw [ha.fixed,hb.fixed] at z
    omega

/-- If the path returns to two packets after a single split and join,
both packets are nested with original packets. -/
lemma intermediate {a b c d e r : Bag Ω}
    (eq : a ::ₘ b ::ₘ r ::ₘ 0 = c ::ₘ d ::ₘ e ::ₘ 0) (v : x ∈ (c+d) ::ₘ e ::ₘ 0) :
    ∃ z ∈ (a+b) ::ₘ r ::ₘ (0 : Layout Ω), z ≤ x ∨ x ≤ z := by
  have mem : e ∈ a ::ₘ b ::ₘ r ::ₘ (0 : Layout Ω) := by rw [eq]; simp
  have sum := congrArg Multiset.sum eq
  simp only [sum_cons,sum_zero,add_zero,← add_assoc] at sum
  have sub : e ≤ a+b ∨ e ≤ r := by
    simp at mem
    rcases mem with h|h|h
    · exact .inl (h ▸ left_le)
    · exact .inl (h ▸ right_le)
    · exact .inr h.le
  simp at v
  rcases v with rfl|rfl
  · rcases sub with l|l
    · refine ⟨r,by simp,.inl (le_of_add_le_add_right (show r+e ≤ (c+d)+e from ?_))⟩
      rw [← sum,add_comm r]; exact add_le_add l le_rfl
    · refine ⟨a+b,by simp,.inl (le_of_add_le_add_right (show a+b+e ≤ (c+d)+e from ?_))⟩
      rw [← sum]; exact add_le_add le_rfl l
  · exact sub.elim (fun l => ⟨a+b,by simp,.inr l⟩) (fun l => ⟨r,by simp,.inr l⟩)

lemma Full.half_of_mem (f : Full m P) (c : card P = 2) (mem : x ∈ P) : m ≤ size x + 1 := by
  obtain ⟨R,rfl⟩ := exists_cons_of_mem mem
  rw [card_cons] at c
  obtain ⟨y,rfl⟩ := card_eq_one.mp (by omega : card R = 1)
  exact f.half

lemma no_join_first {a b : Bag Ω} (f : Full m (a ::ₘ b ::ₘ P))
    (two : card (a ::ₘ b ::ₘ P) = 2) (d : Divide m a b) : False := by
  have h := (f.next (.join d (.nil _))).two
  simp only [card_cons] at two h
  omega

lemma near_return (p : Full m P) (two : card P = 2) (h : Path m P R 1 1)
    (mem : x ∈ R) : ∃ y ∈ P, y ≤ x ∨ x ≤ y := by
  cases h with
  | join d _ => exact (no_join_first p two d).elim
  | @split a b S _ _ _ d g =>
    obtain ⟨r,rfl⟩ := card_eq_one.mp (by rw [card_cons] at two; omega : card S = 1)
    obtain ⟨c,e,T,u,v,j,l,s,eq⟩ := g.reverse.first
    obtain rfl : u = 0 := by omega
    obtain rfl : v = 0 := by omega
    have id {U V : Layout Ω} (k : Path m U V 0 0) : U = V := by cases k; rfl
    have r' := id l
    have a' := id s
    obtain ⟨z,rfl⟩ := card_eq_one.mp (by have := congrArg card a'; simp at this; omega : card T = 1)
    rw [r'] at mem
    exact intermediate a'.symm mem

lemma Wide.no_return (w : Wide m P Q) (p : Full m P) (two : card P = 2)
    (l : Path m P R 1 1) (r : Path m R Q 2 2) : False := by
  have f := p.next l
  have two' : card R = 2 := by have := l.length; omega
  have q := f.next r
  obtain ⟨a,b,S,u,v,d,before,after,eq⟩ := r.first
  have cs := before.length
  rw [card_cons] at cs
  have cn := (f.next before).two
  rw [card_cons] at cn
  have u0 : u = 0 := by omega
  subst u
  have e : R = (a+b) ::ₘ S := by cases before; rfl
  subst R
  obtain ⟨z,rfl⟩ := card_eq_one.mp (by omega : card S = 1)
  have clean := f.simple
  have big := f.big
  rw [sum_cons] at clean big
  obtain ⟨_,small⟩ := two_splits d (fits_cons.mp f.small).2 after clean big
    (fun y hy => .inl (by rw [mem_singleton.mp hy,sum_singleton]))
  obtain ⟨x,hx,close⟩ := near_return p two l (mem_cons_self _ _)
  obtain ⟨y,hy,ly⟩ := q.large (by have := r.length; omega)
  rw [← r.total,← l.total] at ly
  obtain ⟨i,j,diff⟩ := w.varies (.nil _) hx hy (p.half_of_mem two hx) ly
  exact diff.not_ge (nested (simple_of_le (below hx) p.simple)
    (simple_of_le left_le clean) (p.small _ hx) d.parent (p.half_of_mem two hx)
    f.half close (simple_of_le (below hy) q.simple) j i (small y hy j i))

def Pure (P : Layout Ω) (y : Bag Ω) := ∃ x ∈ P, y ≤ x

lemma Path.pure (h : Path m P Q s 0) {y : Bag Ω} (hy : y ∈ Q) : Pure P y :=
  h.reverse.preserves hy

lemma stable_pure (f : Full m P) (two : card P = 2) (hx : x ∈ P) (sm : Small m y)
    (pure : Pure P y) : Stable x y := by
  obtain ⟨R,rfl⟩ := exists_cons_of_mem hx
  obtain ⟨z,rfl⟩ := card_eq_one.mp (by rw [card_cons] at two; omega : card R = 1)
  obtain ⟨v,hv,le⟩ := pure
  rcases mem_cons.mp hv with rfl|mem
  · exact stable_left sm le
  rw [mem_singleton.mp mem] at le
  have h := f.simple
  rw [sum_cons,sum_singleton] at h
  have t := simple_of_le (add_le_add le_rfl le) h
  intro i j
  rw [hits_empty t,hits_empty t]

lemma Wide.unstable (w : Wide m P Q) (p : Full m P) (two : card P = 2)
    (few : card Q ≤ 3) (h : Path m P R s t) (g : Path m R Q 0 u)
    (st : ∀ x ∈ P, ∀ y ∈ R, Stable x y) : False := by
  obtain ⟨x,hx⟩ := exists_mem_of_ne_zero (show P ≠ 0 by rintro rfl; simp at two)
  obtain ⟨y,hy,ly⟩ := ((p.next h).next g).large few
  rw [← g.total,← h.total] at ly
  obtain ⟨i,j,diff⟩ := w.varies (.nil _) hx hy (p.half_of_mem two hx) ly
  rw [g.joins (st x hx) (fun _ _ => Stable.add) y hy i j] at diff
  omega

/-- In SSJSJJ, if the last split reopens the middle join, two untouched
packets pass around it. At least one has half a hand, rounded up when m is
even. Otherwise every intersection of the two ends has fixed size. -/
lemma Wide.middle {a b : Bag Ω} {S : Layout Ω} (w : Wide m P Q) (p : Full m P) (two : card P = 2)
    (few : card Q ≤ 3) (first : Path m P R 2 0)
    (mid : Path m R ((a+b) ::ₘ S) 0 1) (d : Divide m a b)
    (last : Path m (a ::ₘ b ::ₘ S) Q 0 2) : False := by
  obtain ⟨c,e,T,i,j,join,pre,post,eq⟩ := mid.reverse.first
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  have id {U V : Layout Ω} (k : Path m U V 0 0) : U = V := by cases k; rfl
  have e₁ := id pre
  have e₂ := id post
  subst R
  have f := p.next first
  have midF := f.next mid
  rcases cons_eq_cons.mp e₁ with ⟨_,eq⟩ | ⟨_,W,es,et⟩
  · subst T
    have cs : card S = 2 := by
      have := first.length; simp only [card_cons] at this; omega
    have big := midF.big
    rw [sum_cons,size_add] at big
    have room := d.room
    have hs := (fits_cons.mp midF.small).2
    obtain ⟨z,hz,large⟩ := exists_large hs (k := (m-2)/2) (by
      rw [cs]
      have := d.left.pos; have := d.right.pos
      rw [size_add] at room big
      omega)
    obtain ⟨x,hx,le⟩ := first.pure (mem_cons_of_mem (mem_cons_of_mem hz))
    obtain ⟨y,hy,le'⟩ := last.preserves (mem_cons_of_mem (mem_cons_of_mem hz))
    have := w.bypass hx hy (hs z hz) le le'
    omega
  · have pure : Pure P (a+b) := first.pure (by simp [et])
    obtain ⟨z,hz,le⟩ := pure
    apply w.unstable p two few ((first.trans mid).trans (.split d (.nil _))) last
    intro x hx
    rw [forall_mem_cons,forall_mem_cons]
    refine ⟨stable_pure p two hx d.left ⟨z,hz,left_le.trans le⟩,
      stable_pure p two hx d.right ⟨z,hz,right_le.trans le⟩,?_⟩
    intro v hv
    apply mid.joins (f := Stable x) (fun y hy => stable_pure p two hx (f.small y hy) (first.pure hy))
      (fun _ _ => Stable.add) v (mem_cons_of_mem hv)

/-- Three splits and three joins, starting and ending with two packets. -/
theorem Wide.no_three (w : Wide m P Q) (back : Wide m Q P)
    (p : Full m P) (two : card P = 2) (g : Path m P Q 3 3) : False := by
  have tq : card Q = 2 := by have := g.length; omega
  have few : card Q ≤ 3 := by omega
  obtain ⟨a,b,R,i,j,d,l,r,eq⟩ := g.first
  have i0 : i = 0 := by have := l.length; have := (p.next l).two; omega
  subst i
  have j3 : j = 3 := by omega
  subst j
  have h := l.trans (.split d (.nil _))
  obtain ⟨c,e,T,i,j,d',l',r',eq'⟩ := r.first
  have left := h.trans l'
  have hi : i ≤ 1 := by have := left.length; have := (p.next left).two; omega
  interval_cases i
  · have j3 : j = 3 := by omega
    subst j
    have fst := left.trans (.split d' (.nil _))
    obtain ⟨a',b',V,k,u,f,before,last,eq''⟩ := r'.first
    have lu := (fst.trans before).length
    have cu := (p.next (fst.trans before)).two
    have hk : k ≤ 2 := by omega
    interval_cases k
    · have through := (fst.trans before).trans (.split f (.nil _))
      apply w.unstable p two few through last
      exact fun x hx y hy => stable_pure p two hx ((p.next through).small y hy) (through.pure hy)
    · have u2 : u = 2 := by omega
      subst u
      exact w.middle p two few fst before f last
    · have u1 : u = 1 := by omega
      subst u
      exact back.no_return (p.next g) tq (Path.split f last).reverse (fst.trans before).reverse
  · have j2 : j = 2 := by omega
    subst j
    exact w.no_return p two left (.split d' r')

/-- Any packet path passing the three support tests costs at least five cuts. -/
theorem Wide.five (w : Wide m P Q) (back : Wide m Q P)
    (p : Full m P) (g : Path m P Q s t) : 6 ≤ card P + s := by
  have a := w.at_least_two p g
  have b := back.at_least_two (p.next g) g.reverse
  have c := g.length
  have d := p.two
  have e := (p.next g).two
  by_contra! small
  by_cases x : s = 2
  · subst s; exact w.no_two p g (by omega)
  by_cases y : t = 2
  · subst t; exact back.no_two (p.next g) g.reverse (by omega)
  have s3 : s = 3 := by omega
  have t3 : t = 3 := by omega
  subst s t
  exact w.no_three back p (by omega) g

end Shufflemath.HumanTime.Packets
