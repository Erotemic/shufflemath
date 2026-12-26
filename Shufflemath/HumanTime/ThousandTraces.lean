module

public import Shufflemath.HumanTime.ThousandTable

@[expose] public section

/-!
# 1000 cards in twenty piles: the traces of two routes in turn
-/

namespace Shufflemath.HumanTime.Thousand

open FiniteDeck Finset Polynomial PilePlans

/-- The first and the last pile of a card determine the one in between. -/
lemma grid (i j m : Fin 20) : table 0 i m ≠ 0 → table 1 j m ≠ 0 → m = Fin.ofNat 20 (5 * (i / 5) + j % 5) := by
  revert i j m; decide +kernel

/-- Bases for the numbers that hold the polynomials: of a pile, of a group of either route, of all piles. -/
def w₁ : ℕ := 2 ^ 1381
def wIn : ℕ := 2 ^ 7000
def wOut : ℕ := 2 ^ 5600
def w₃ : ℕ := 2 ^ 28000

/-- Eight exponentials `(c, a)`: the sum of `c (a / D) ^ r / E` is at least the weight `((50 - r)! / 50!) ^ 2`. -/
def nodes : List (ℕ × ℕ) := [
    (29514236298883289476327420024094835430725754155861332794722721022790633236486869372488888334959340979951620235948349789660334193276638681396, 108),
    (18032282932334694689623636969469523133873261760194992868399465923619237802983469560668584743571581483963210938436452136674141512361576535749, 160),
    (87678666247738485108357589179498452640220539855555581285591731606318609389521852291557512662645619758562478344693005021420739566303520656, 279),
    (27685065721655442846701821331004148233648346937991729430355676331639320878638243476499014404735061322776331732095441925483596775, 717),
    (170788731919929285357541873592413051109835481883662719040236456793184750216403731769165828298086902631313513759, 2266),
    (1228687729171717875813570961040039789355325601803474836398845765843826158237366755, 11055),
    (3019006849605098528718830528953744571376257538071511, 47163),
    (25026, 426514)]

abbrev E : ℕ := 2 ^ 464
abbrev D : ℕ := 320000

abbrev c (l : Fin nodes.length) : ℕ := nodes[l].1
abbrev a (l : Fin nodes.length) : ℕ := nodes[l].2

lemma row : ∀ r ≤ 50, E * D ^ r * (50 - r).factorial ^ 2 ≤ (∑ l, c l * a l ^ r) * Nat.factorial 50 ^ 2 := by
  decide +kernel

/-- Between the piles of a group, and between groups. -/
def tableIn (_ _ : Fin 5) : ℕ := 10
def tableOut (h h' : Fin 4) : ℕ := if (h + h' : ℕ) % 2 = 0 then 13 else 12

def groupsIn : Fin 4 × Fin 5 ≃ Fin 20 := finProdFinEquiv
def groupsOut : Fin 5 × Fin 4 ≃ Fin 20 := (Equiv.prodComm _ _).trans finProdFinEquiv

noncomputable def leaveIn : ℕ[X] := (cell 13 * cell 12) ^ 2
noncomputable def leaveOut : ℕ[X] := cell 10 ^ 5

lemma prod_values {ι M : Type*} [Fintype ι] [CommMonoid M] (V : Finset ℕ) (F : ℕ → M) (g : ι → ℕ) (h : ∀ i, g i ∈ V) :
    ∏ i, F (g i) = ∏ v ∈ V, F v ^ #(univ.filter fun i => g i = v) := by
  rw [← prod_fiberwise_of_maps_to (t := V) fun i _ => h i]
  exact prod_congr rfl fun v _ => prod_eq_pow_card fun i hi => by rw [(mem_filter.mp hi).2]

lemma cell_zero : cell 0 = 1 := by simp [cell]

lemma leave_in (m : Fin 20) : ∏ j : Fin 20, cell (table 1 j m) = leaveIn := by
  have n : ∀ m : Fin 20, (∀ j : Fin 20, table 1 j m ∈ ({0, 12, 13} : Finset ℕ)) ∧
      #(univ.filter fun j : Fin 20 => table 1 j m = 12) = 2 ∧ #(univ.filter fun j : Fin 20 => table 1 j m = 13) = 2 := by
    decide +kernel
  rw [prod_values _ cell _ (n m).1, prod_insert (by decide), prod_insert (by decide), prod_singleton, (n m).2.1, (n m).2.2,
    cell_zero, one_pow, one_mul, leaveIn, mul_pow, mul_comm]

lemma leave_out (m : Fin 20) : ∏ j : Fin 20, cell (table 0 j m) = leaveOut := by
  have n : ∀ m : Fin 20, (∀ j : Fin 20, table 0 j m ∈ ({0, 10} : Finset ℕ)) ∧
      #(univ.filter fun j : Fin 20 => table 0 j m = 10) = 5 := by
    decide +kernel
  rw [prod_values _ cell _ (n m).1, prod_insert (by decide), prod_singleton, (n m).2, cell_zero, one_pow, one_mul, leaveOut]

noncomputable def polyIn : ℕ[X] := blockPoly 50 tableIn (fun _ => leaveIn) c a
noncomputable def polyOut : ℕ[X] := blockPoly 50 tableOut (fun _ => leaveOut) c a

def listIn : List ℕ := midList 50 w₁ ((cellVal 13 w₁ * cellVal 12 w₁) ^ 2)
def listOut : List ℕ := midList 50 w₁ (cellVal 10 w₁ ^ 5)

/-- The values of `polyIn` and `polyOut`. -/
def valIn (x : ℕ) : ℕ :=
  multi (fun P _ => BlockTable.force (midVal w₁ x listIn P) fun v => v ^ 5)
    (nodes.map fun v => (v.1, cellAtVal 10 v.2 w₁, 1)) 5 1 1

def valOut (x : ℕ) : ℕ :=
  multi (multi (fun P Q => BlockTable.force (midVal w₁ x listOut P * midVal w₁ x listOut Q) fun v => v ^ 2)
    (nodes.map fun v => (v.1, cellAtVal 12 v.2 w₁, cellAtVal 13 v.2 w₁)) 2)
    (nodes.map fun v => (v.1, cellAtVal 13 v.2 w₁, cellAtVal 12 v.2 w₁)) 2 1 1

lemma values_nodes (g : ℕ → ℕ × ℕ) :
    valuesOf (nodes.map fun v => (v.1, g v.2)) = ∑ l, MonoidAlgebra.single (g (a l)) (c l) := by
  rw [valuesOf, List.map_map, ← Fin.sum_univ_fun_getElem]; rfl

lemma multi_nodes (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ × ℕ) (n : ℕ) : multi f (nodes.map fun v => (v.1, g v.2)) n 1 1 =
    ∑ l : Fin n → Fin nodes.length, (∏ h, c (l h)) * f (∏ h, g (a (l h))).1 (∏ h, g (a (l h))).2 := by
  rw [multi_eq, values_nodes, show (MonoidAlgebra.single ((1 : ℕ), (1 : ℕ)) 1 : Values) = 1 from rfl, one_mul,
    sum_functions (fun v => f v.1 v.2) c fun _ l => g (a l), prod_const, card_univ, Fintype.card_fin]

lemma eval_in (x : ℕ) : polyIn.eval x = valIn x := by
  rw [polyIn, block_eval (w := w₁) (β := 2 ^ 276) (by decide +kernel) (by decide +kernel)
    (fun _ => by rw [leaveIn, eval_pow, eval_mul, cell_eval, cell_eval]; decide +kernel)]
  have big : leaveIn.eval w₁ = (cellVal 13 w₁ * cellVal 12 w₁) ^ 2 := by
    rw [leaveIn, eval_pow, eval_mul, cell_eval, cell_eval]
  have list : midList 50 w₁ (leaveIn.eval w₁) = listIn := by rw [big]; rfl
  rw [valIn, multi_nodes _ fun a => (cellAtVal 10 a w₁, 1)]
  refine sum_congr rfl fun l _ => congrArg _ ?_
  rw [BlockTable.force_eq, Prod.fst_prod]
  simp only [list, tableIn]
  generalize midVal w₁ x listIn = F
  rw [prod_const, card_univ, Fintype.card_fin]

lemma alternate {M : Type*} [CommMonoid M] {P Q : M} {f : Fin 4 → M} (h : ∀ i, f i = if (i : ℕ) % 2 = 0 then P else Q) :
    ∏ i, f i = P ^ 2 * Q ^ 2 := by
  have e : ∀ P Q : M, P * Q * P * Q = P ^ 2 * Q ^ 2 := fun P Q => by
    rw [sq, sq, mul_assoc, mul_mul_mul_comm]
  rw [Fin.prod_univ_four, h, h, h, h]
  exact e P Q

lemma eval_out (x : ℕ) : polyOut.eval x = valOut x := by
  rw [polyOut, block_eval (w := w₁) (β := 2 ^ 276) (by decide +kernel) (by decide +kernel)
    (fun _ => by rw [leaveOut, eval_pow, cell_eval]; decide +kernel)]
  have big : leaveOut.eval w₁ = cellVal 10 w₁ ^ 5 := by rw [leaveOut, eval_pow, cell_eval]
  have list : midList 50 w₁ (leaveOut.eval w₁) = listOut := by rw [big]; rfl
  simp only [list]
  obtain ⟨v, hv⟩ : ∃ v : Fin 4 → Fin nodes.length → ℕ × ℕ, ∀ h l, v h l = if (h : ℕ) % 2 = 0
      then (cellAtVal 13 (a l) w₁, cellAtVal 12 (a l) w₁) else (cellAtVal 12 (a l) w₁, cellAtVal 13 (a l) w₁) :=
    ⟨_, fun _ _ => rfl⟩
  have split : ∏ h, ∑ l, (MonoidAlgebra.single (v h l) (c l) : Values) =
      valuesOf (nodes.map fun v => (v.1, cellAtVal 13 v.2 w₁, cellAtVal 12 v.2 w₁)) ^ 2 *
        valuesOf (nodes.map fun v => (v.1, cellAtVal 12 v.2 w₁, cellAtVal 13 v.2 w₁)) ^ 2 := by
    rw [values_nodes fun a => (cellAtVal 13 a w₁, cellAtVal 12 a w₁), values_nodes fun a => (cellAtVal 12 a w₁, cellAtVal 13 a w₁)]
    refine alternate fun h => ?_
    simp only [hv]; split_ifs <;> rfl
  rw [valOut, multi_two, ← split, ← sum_functions]
  refine sum_congr rfl fun l _ => congrArg _ ?_
  have col : ∀ m : Fin 4, ∏ h, cellAtVal (tableOut h m) (a (l h)) w₁ =
      if (m : ℕ) % 2 = 0 then (∏ h, v h (l h)).1 else (∏ h, v h (l h)).2 := fun m => by
    split_ifs with e
    · rw [Prod.fst_prod]
      refine prod_congr rfl fun h _ => ?_
      by_cases o : (h : ℕ) % 2 = 0 <;> simp [hv, tableOut, o, Nat.add_mod, e]
    · rw [Prod.snd_prod]
      refine prod_congr rfl fun h _ => ?_
      have e : (m : ℕ) % 2 = 1 := by omega
      by_cases o : (h : ℕ) % 2 = 0
      · simp [hv, tableOut, o, Nat.add_mod, e]
      · have o' : (h : ℕ) % 2 = 1 := by omega
        simp [hv, tableOut, o', Nat.add_mod, e]
  simp only [col, BlockTable.force_eq]
  generalize midVal w₁ x listOut = F
  generalize ∏ h, v h (l h) = y
  rw [alternate (P := F y.1) (Q := F y.2) fun m => by split_ifs <;> rfl, mul_pow]

lemma small_in : polyIn.eval 1 < wIn := by rw [eval_in]; decide +kernel
lemma small_out : polyOut.eval 1 < wOut := by rw [eval_out]; decide +kernel

/-- The polynomials of all piles, as numbers. -/
def allIn : ℕ := BlockTable.force (repack wIn w₃ 250 (valIn wIn)) fun v => v ^ 4
def allOut : ℕ := BlockTable.force (repack wOut w₃ 200 (valOut wOut)) fun v => v ^ 5

lemma degree_in : polyIn.natDegree ≤ 250 := blockPoly_degree
lemma degree_out : polyOut.natDegree ≤ 200 := blockPoly_degree

lemma coeff_in (J : ℕ) : (polyIn ^ 4).coeff J = digit w₃ allIn J := by
  rw [coeff_eq (w := w₃), eval_pow, repack_eq small_in degree_in, eval_in, allIn, BlockTable.force_eq]
  rw [eval_pow]
  exact (Nat.pow_lt_pow_left small_in (by norm_num)).trans_eq (by decide +kernel)

lemma coeff_out (J : ℕ) : (polyOut ^ 5).coeff J = digit w₃ allOut J := by
  rw [coeff_eq (w := w₃), eval_pow, repack_eq small_out degree_out, eval_out, allOut, BlockTable.force_eq]
  rw [eval_pow]
  exact (Nat.pow_lt_pow_left small_out (by norm_num)).trans_eq (by decide +kernel)

/-- Digits, for the kernel. -/
def traces_check : Bool :=
  BlockTable.force allIn fun X => BlockTable.force allOut fun Y => traces.all fun t =>
    Nat.ble (t.1.factorial * (X >>> (28000 * t.1) % w₃ + Y >>> (28000 * t.1) % w₃) * 10 ^ t.2.2.2)
      (2 * (E ^ 20 * D ^ t.1 * (Nat.factorial 50 ^ 2) ^ 20) * (t.2.2.1 + 10 ^ t.2.2.2))

lemma traces_ok : traces_check = true := by decide +kernel

lemma halves {S : Finset (Fin 1000)} {T T' : Fin 20 → Fin 20 → ℕ} {G H : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    (φ : G × H ≃ Fin 20) {t : H → H → ℕ} {Q : ℕ[X]} (col : ∀ m, ∑ i, T i m = 50)
    (hT : ∀ g h g' h', T (φ (g, h)) (φ (g', h')) = if g = g' then t h h' else 0) (hQ : ∀ m, ∏ j, cell (T' j m) = Q) :
    halfTrace S (fun _ : Fin 20 => 50) T T' ≤ ((#S).factorial * (blockPoly 50 t (fun _ => Q) c a ^ Fintype.card G).coeff #S : ℕ) /
      (E ^ 20 * D ^ #S * (Nat.factorial 50 ^ 2) ^ 20 : ℕ) := by
  have b := side_le_coeff (X := S) (n := fun _ => 50) (c := c) (a := a) T' col (E := E) (D := D) (by positivity) (by norm_num) fun _ => row
  rwa [paths_group φ hT fun g h => hQ _, prod_const, card_univ, Fintype.card_fin, Fintype.card_coe] at b

lemma half (S : Finset (Fin 1000)) (hS : #S ∈ traces.map (·.1)) :
    (halfTrace S (sizes 20 fun _ => 50) (fun i j : Fin 20 => table 0 i j) (fun i j : Fin 20 => table 1 i j) +
      halfTrace S (sizes 20 fun _ => 50) (fun i j : Fin 20 => table 1 i j) (fun i j : Fin 20 => table 0 i j)) / 2 - 1 ≤
        (trOf traces #S : ℚ) := by
  have h₁ := halves (S := S) (T := fun i j => table 0 i j) (T' := fun i j => table 1 i j) groupsIn (t := tableIn)
    (by decide +kernel) (by decide +kernel) leave_in
  have h₂ := halves (S := S) (T := fun i j => table 1 i j) (T' := fun i j => table 0 i j) groupsOut (t := tableOut)
    (by decide +kernel) (by decide +kernel) leave_out
  rw [Fintype.card_fin] at h₁ h₂
  have ok := traces_ok
  rw [traces_check, BlockTable.force_eq, BlockTable.force_eq, List.all_eq_true] at ok
  obtain ⟨t, ht, tS⟩ := List.mem_map.mp hS
  have same : ∀ t ∈ traces, trOf traces t.1 = scaled t.2.2 := by decide +kernel
  have num := Nat.le_of_ble_eq_true (ok t ht)
  have w : ∀ X J, X >>> (28000 * J) % w₃ = digit w₃ X J := fun X J => by
    rw [digit, Nat.shiftRight_eq_div_pow, pow_mul]; rfl
  rw [← tS, same t ht]
  rw [w, w, ← coeff_in, ← coeff_out, tS] at num
  have num := (Nat.cast_le (α := ℝ)).mpr num
  have sum := add_le_add h₁ h₂
  rw [← add_div] at sum
  change halfTrace S (sizes 20 fun _ => 50) _ _ + halfTrace S (sizes 20 fun _ => 50) _ _ ≤ (((#S).factorial * (polyIn ^ 4).coeff #S : ℕ) + ((#S).factorial * (polyOut ^ 5).coeff #S : ℕ) : ℝ) / _ at sum
  have d0 : (0 : ℝ) < (E ^ 20 * D ^ #S * (Nat.factorial 50 ^ 2) ^ 20 : ℕ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos (by norm_num) _)) (by positivity)
  generalize (E ^ 20 * D ^ #S * (Nat.factorial 50 ^ 2) ^ 20 : ℕ) = d at sum d0 num
  have p0 : (0 : ℝ) < 10 ^ t.2.2.2 := by positivity
  have : (((#S).factorial * (polyIn ^ 4).coeff #S : ℕ) + ((#S).factorial * (polyOut ^ 5).coeff #S : ℕ) : ℝ) / d ≤
      2 * ((t.2.2.1 : ℝ) / 10 ^ t.2.2.2 + 1) := by
    rw [div_le_iff₀ d0, div_add_one p0.ne', mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ p0]
    push_cast at num ⊢
    linarith
  rw [scaled]; push_cast
  linarith

end Shufflemath.HumanTime.Thousand
