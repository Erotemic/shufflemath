module

public import Shufflemath.HumanTime.LowerBound

@[expose] public section

/-!
# The pairs of a pile survive a riffle by independent fair coins

Gap `j` of the riffled pile holds two former neighbours of one packet iff letters `j` and `j + 1`
of the word agree.  `coin_survive`: give each gap `g` of the old pile a weight `a g`; the product of
the weights of the surviving gaps has mean `∏ (1 + a g) / 2`, as if each gap tossed its own coin.
-/

namespace Shufflemath.HumanTime

open Finset

/-- Letters `j` and `j + 1` agree. -/
def Same (w : List Bool) (j : ℕ) : Prop := w[j]? = w[j + 1]?

instance (w : List Bool) (j : ℕ) : Decidable (Same w j) := inferInstanceAs (Decidable (_ = _))

/-- Words with two equal letters at `h` are the doubled words. -/
lemma coin_same {m h : ℕ} (hh : h < m) (F : List Bool → ℝ) :
    coin (m + 1) (fun w => if Same w h then F w else 0) = coin m (fun w => F (dup h w)) / 2 := by
  induction h generalizing m F with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [coin, dup, Same, List.take_succ_cons, List.take_zero, List.drop_zero,
      List.singleton_append, List.getElem?_cons_zero, List.getElem?_cons_succ, zero_add]
    simp [coin_const]
    ring
  | succ h ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have p := fun b : Bool => ih (m := m) (by omega) fun w => F (b :: w)
    refine (congrArg₂ (fun x y : ℝ => (x + y) / 2) (p false) (p true)).trans ?_
    simp only [coin, dup, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    ring

lemma src_eq {w : List Bool} {j : ℕ} (hj : j < w.length) :
    src w j = if w[j] then w.count false + (w.take j).count true else (w.take j).count false := by
  have h := split_word hj
  have e : w[j]?.getD false = w[j] := by simp [List.getElem?_eq_getElem hj]
  rw [src, source, e]
  rw [e] at h
  rw [← h]

lemma count_take_lt {w : List Bool} {i j : ℕ} (hij : i < j) (hj : j ≤ w.length) (b : Bool)
    (hb : w[i]'(by omega) = b) : (w.take i).count b < (w.take j).count b := by
  have h : w.take (i + 1) <+: w.take j := (List.take_prefix_take_left (by omega))
  have e : (w.take (i + 1)).count b = (w.take i).count b + 1 := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega : i < w.length), hb]
    simp
  have := h.sublist.count_le b
  omega

lemma count_take_le {w : List Bool} {i j : ℕ} (hij : i ≤ j) (b : Bool) :
    (w.take i).count b ≤ (w.take j).count b :=
  (List.take_prefix_take_left hij).sublist.count_le b

lemma count_take_succ {w : List Bool} {j : ℕ} (hj : j < w.length) (b : Bool) :
    (w.take (j + 1)).count b = (w.take j).count b + if w[j] = b then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.count_append]
  by_cases h : w[j] = b <;> simp [h]

lemma src_lt {m : ℕ} {w : List Bool} (hw : w.length = m) {j : ℕ} (hj : j < m) : src w j < m := by
  subst hw
  have c := count_false_add_true w
  rw [src_eq hj]
  split
  · have := count_take_lt hj le_rfl true (by assumption)
    rw [List.take_length] at this; omega
  · have := count_take_lt hj le_rfl false (Bool.eq_false_iff.mpr (by assumption))
    rw [List.take_length] at this; omega

lemma src_inj {w : List Bool} {i j : ℕ} (hi : i < w.length) (hj : j < w.length)
    (h : src w i = src w j) : i = j := by
  wlog hij : i < j generalizing i j
  · by_contra hne
    exact hne (this hj hi h.symm (by omega)).symm
  rw [src_eq hi, src_eq hj] at h
  have tf := fun k (hk : k < w.length) (hb : w[k] = false) => count_take_lt hk le_rfl false hb
  simp only [List.take_length] at tf
  split at h <;> split at h
  · have := count_take_lt hij hj.le true (by assumption); omega
  · have := tf j hj (Bool.eq_false_iff.mpr (by assumption)); omega
  · have := tf i hi (Bool.eq_false_iff.mpr (by assumption)); omega
  · have := count_take_lt hij hj.le false (Bool.eq_false_iff.mpr (by assumption)); omega

lemma length_dup {w : List Bool} {h : ℕ} (hh : h < w.length) : (dup h w).length = w.length + 1 := by
  simp [dup]; omega

/-- Letters of a doubled word. -/
lemma dup_getElem? {w : List Bool} {h : ℕ} (hh : h < w.length) (j : ℕ) :
    (dup h w)[j]? = if j ≤ h then w[j]? else w[j - 1]? := by
  have e : (w.take (h + 1)).length = h + 1 := by simp; omega
  rw [dup]
  split
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
  · rw [List.getElem?_append_right (by omega), e, List.getElem?_drop]
    congr 1; omega

lemma count_take_dup {w : List Bool} {h : ℕ} (hh : h < w.length) (b : Bool) (j : ℕ) :
    ((dup h w).take j).count b = if j ≤ h + 1 then (w.take j).count b
      else (w.take (j - 1)).count b + if w[h] = b then 1 else 0 := by
  have e : (w.take (h + 1)).length = h + 1 := by simp; omega
  rw [dup, List.take_append, e]
  split
  · rw [List.take_take, Nat.min_eq_left (by omega), Nat.sub_eq_zero_of_le (by omega)]; simp
  · rw [List.take_of_length_le (by omega), List.count_append, List.take_add_one,
      List.getElem?_eq_getElem hh, List.count_append]
    have : w.take (j - 1) = w.take h ++ (w.drop h).take (j - (h + 1)) := by
      rw [show j - 1 = h + (j - (h + 1)) by omega, List.take_add]
    rw [this, List.count_append]
    by_cases hb : w[h] = b <;> simp [hb] ; omega

/-- Doubling the letter of card `q` puts the other cards where they were, around `q`. -/
lemma src_dup {w : List Bool} {h j : ℕ} (hh : h < w.length) (hj : j < w.length) :
    src (dup h w) (if j < h then j else j + 1) =
      if src w j < src w h then src w j else src w j + 1 := by
  have hl := length_dup hh
  have hJ : (if j < h then j else j + 1) < (dup h w).length := by split <;> omega
  have letter : (dup h w)[if j < h then j else j + 1] = w[j] := by
    have := dup_getElem? hh (if j < h then j else j + 1)
    rw [List.getElem?_eq_getElem hJ] at this
    have e : (if (if j < h then j else j + 1) ≤ h then w[if j < h then j else j + 1]?
        else w[(if j < h then j else j + 1) - 1]?) = w[j]? := by
      by_cases c : j < h
      · simp [c, c.le]
      · simp [c, show ¬ j + 1 ≤ h by omega]
    rw [e, List.getElem?_eq_getElem hj] at this
    exact Option.some.inj this
  have total : (dup h w).count false = w.count false + if w[h] = false then 1 else 0 := by
    have := count_take_dup hh false (w.length + 1)
    rw [← hl, List.take_length, hl] at this
    rw [this]
    rw [ite_eq_right (by omega)]; simp
  rw [src_eq hJ, letter, src_eq hj, src_eq hh, total]
  simp only [count_take_dup hh]
  have c := count_false_add_true w
  have lt := fun {i k : ℕ} (hik : i < k) (hk : k ≤ w.length) => count_take_lt hik hk (w[i]'(by omega)) rfl
  have le := fun {i k : ℕ} (hik : i ≤ k) => count_take_le (w := w) hik false
  have le' := fun {i k : ℕ} (hik : i ≤ k) => count_take_le (w := w) hik true
  have top := lt hj le_rfl
  have top' := lt hh le_rfl
  rw [List.take_length] at top top'
  rcases lt_trichotomy j h with hjh | rfl | hjh
  · have a := lt hjh hh.le
    have b := le hjh.le
    have b' := le' hjh.le
    cases hwj : w[j] <;> cases hwh : w[h] <;> simp only [hwj, hwh] at * <;>
      simp [hjh, show j ≤ h + 1 by omega] <;>
      (try split_ifs) <;> omega
  · have a := count_take_succ hj w[j]
    cases hwj : w[j] <;> simp only [hwj] at * <;> simp at a ⊢ <;> omega
  · have a := lt hjh hj.le
    have b := le hjh.le
    have b' := le' hjh.le
    cases hwj : w[j] <;> cases hwh : w[h] <;> simp only [hwj, hwh] at * <;>
      simp [show ¬ j < h by omega, show ¬ j ≤ h by omega] <;>
      (try split_ifs) <;> omega

/-- The weight of gap `j` after the word `w`: that of the old gap if it survived, else 1. -/
def survivor (w : List Bool) (a : ℕ → ℝ) (j : ℕ) : ℝ := if Same w j then a (src w j) else 1

lemma val_succAbove {m : ℕ} (h : Fin (m + 1)) (j : Fin m) :
    (h.succAbove j : ℕ) = if (j : ℕ) < h then (j : ℕ) else j + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split <;> simp

lemma survivor_dup {m : ℕ} {w : List Bool} (hw : w.length = m + 1) (a : ℕ → ℝ) (h : Fin (m + 1))
    (j : Fin m) : survivor (dup h w) a (h.succAbove j) =
      survivor w (fun g => a (if g < src w h then g else g + 1)) j := by
  have hh : (h : ℕ) < w.length := by omega
  have hj : (j : ℕ) < w.length := by omega
  have same : Same (dup h w) (h.succAbove j) ↔ Same w j := by
    rw [val_succAbove, Same, Same, dup_getElem? hh, dup_getElem? hh]
    by_cases c : (j : ℕ) < h
    · simp [c, c.le, Nat.succ_le_iff.mpr c]
    · simp [c, show ¬ (j : ℕ) + 1 ≤ h by omega, show ¬ (j : ℕ) + 1 + 1 ≤ h by omega]
  simp only [survivor, same]
  rw [val_succAbove, src_dup hh hj]

lemma src_dup_self {w : List Bool} {h : ℕ} (hh : h < w.length) : src (dup h w) h = src w h := by
  have hl := length_dup hh
  have e : (dup h w)[h]'(by omega) = w[h] := by
    have := dup_getElem? hh h
    rw [List.getElem?_eq_getElem (by omega), ite_eq_left le_rfl, List.getElem?_eq_getElem hh] at this
    exact Option.some.inj this
  have total : (dup h w).count false = w.count false + if w[h] = false then 1 else 0 := by
    have := count_take_dup hh false (w.length + 1)
    rw [← hl, List.take_length, hl] at this
    rw [this, ite_eq_right (by omega)]; simp
  rw [src_eq (by omega), src_eq hh, e, total, count_take_dup hh, count_take_dup hh]
  cases w[h] <;> simp

lemma src_succ {w : List Bool} {j : ℕ} (hj : j + 1 < w.length) (h : Same w j) :
    src w (j + 1) = src w j + 1 := by
  have e : w[j + 1] = w[j] := by
    rw [Same, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)] at h
    exact (Option.some.inj h).symm
  rw [src_eq hj, src_eq (by omega), e, count_take_succ (by omega), count_take_succ (by omega)]
  cases w[j] <;> simp [add_assoc]

/-- **Independent fair coins.** -/
theorem coin_survive (m : ℕ) (a : ℕ → ℝ) :
    coin (m + 1) (fun w => ∏ j : Fin m, survivor w a j) = ∏ g : Fin m, (1 + a g) / 2 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, #{g : Fin m | a g ≠ 1} ≤ k := ⟨_, le_rfl⟩
  induction k generalizing m a with
  | zero =>
    have one : ∀ g : Fin m, a g = 1 := by simpa [filter_eq_empty_iff] using hk
    have : coin (m + 1) (fun w => ∏ j : Fin m, survivor w a j) = coin (m + 1) fun _ => 1 :=
      coin_congr fun w hw => prod_eq_one fun j _ => by
        rw [survivor]; split
        · rename_i same
          have := src_lt hw (j := j + 1) (by omega)
          rw [src_succ (by omega) same] at this
          exact one ⟨src w j, by omega⟩
        · rfl
    rw [this, coin_const]
    exact (prod_eq_one fun g _ => by rw [one]; norm_num).symm
  | succ k ih =>
    by_cases all : ∀ g : Fin m, a g = 1
    · exact ih m a (by simp [all])
    push Not at all
    obtain ⟨q, hq⟩ := all
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := q.isLt; omega⟩
    set a₀ : ℕ → ℝ := Function.update a q 1
    set b : ℕ → ℝ := fun g => a (if g < q then g else g + 1)
    have skip : ∀ g : Fin m, a (q.succAbove g) = b g := fun g => by rw [val_succAbove]
    have skip₀ : ∀ g : Fin m, a₀ (q.succAbove g) = b g := fun g => by
      rw [← skip]
      exact Function.update_of_ne (fun e => Fin.succAbove_ne q g (Fin.ext e)) _ _
    have small : #{g : Fin m | b g ≠ 1} ≤ k ∧ #{g : Fin (m + 1) | a₀ g ≠ 1} ≤ k := by
      have lt : #(({g : Fin (m + 1) | a g ≠ 1} : Finset _).erase q) ≤ k := by
        rw [card_erase_of_mem (by simpa using hq)]; omega
      refine ⟨(card_le_card_of_injOn q.succAbove (fun g hg => ?_)
        (Fin.succAbove_right_injective.injOn)).trans lt, (card_le_card fun g hg => ?_).trans lt⟩
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
        simpa [skip, Fin.succAbove_ne] using hg
      · simp only [mem_filter, mem_univ, true_and] at hg
        have hgq : g ≠ q := fun e => hg (by simp [a₀, e])
        have : a₀ g = a g := Function.update_of_ne (fun e => hgq (Fin.ext e)) _ _
        simpa [hgq, ← this] using hg
    -- split off the words in which gap `q` survives, at `h`
    have split : ∀ w : List Bool, w.length = m + 1 + 1 → ∏ j : Fin (m + 1), survivor w a j =
        ∏ j : Fin (m + 1), survivor w a₀ j + (a q - 1) * ∑ h : Fin (m + 1), if Same w h then
          (if src w h = q then ∏ j : Fin m, survivor w a (h.succAbove j) else 0) else 0 := by
      intro w hw
      have other : ∀ j : Fin (m + 1), src w j ≠ q → survivor w a j = survivor w a₀ j := fun j hj => by
        simp only [survivor, a₀, Function.update_of_ne hj]
      by_cases ex : ∃ h : Fin (m + 1), src w h = q
      · obtain ⟨h, hh⟩ := ex
        have ne : ∀ j : Fin (m + 1), j ≠ h → src w j ≠ q := fun j hj e =>
          hj (Fin.ext (src_inj (by omega) (by omega) (e.trans hh.symm)))
        rw [Finset.sum_eq_single h (fun j _ hj => by simp [ne j hj]) (by simp),
          Fin.prod_univ_succAbove _ h, Fin.prod_univ_succAbove (fun j => survivor w a₀ j) h,
          prod_congr rfl fun j _ => (other _ (ne _ (Fin.succAbove_ne h j))).symm]
        by_cases same : Same w h
        · simp [survivor, same, hh, a₀]; ring
        · simp [survivor, same]
      · push Not at ex
        rw [prod_congr rfl fun j _ => other j (ex j)]
        simp [ex]
    have hit : ∀ w : List Bool, w.length = m + 1 →
        ∑ h : Fin (m + 1), (if src w h = q then ∏ j : Fin m, survivor w b j else 0) =
          ∏ j : Fin m, survivor w b j := by
      intro w hw
      have := sum_src hw fun g => if g = q then ∏ j : Fin m, survivor w b j else 0
      rw [Finset.sum_range, Finset.sum_range] at this
      rw [this]
      simp [← Fin.ext_iff]
    rw [coin_congr split, coin_add, coin_mul, coin_sum, ih _ _ small.2]
    have each : ∀ h : Fin (m + 1), coin (m + 1 + 1) (fun w => if Same w h then
        (if src w h = q then ∏ j : Fin m, survivor w a (h.succAbove j) else 0) else 0) =
          coin (m + 1) (fun w => if src w h = q then ∏ j : Fin m, survivor w b j else 0) / 2 := by
      intro h
      rw [coin_same h.isLt fun w =>
        if src w h = q then ∏ j : Fin m, survivor w a (h.succAbove j) else 0]
      congr 1
      refine coin_congr fun w hw => ?_
      rw [src_dup_self (by omega)]
      split
      · rename_i e
        refine prod_congr rfl fun j _ => ?_
        rw [survivor_dup hw, e]
      · rfl
    rw [sum_congr rfl fun h _ => each h, ← Finset.sum_div, ← coin_sum, coin_congr hit, ih _ _ small.1,
      Fin.prod_univ_succAbove _ q, Fin.prod_univ_succAbove _ q]
    simp only [skip, skip₀]
    simp [a₀]
    ring

end Shufflemath.HumanTime
