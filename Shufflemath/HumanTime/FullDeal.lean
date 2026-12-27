module

public import Shufflemath.HumanTime.PilePlans
public import Shufflemath.HumanTime.EvenRate

@[expose] public section

/-!
# A full deal between twenty piles

Each source keeps two cards. It sends three to its five closest neighbours
on either side and two to each remaining pile. Cut the packets in cyclic
order and collect them in cyclic order, starting with the packet that stays.
-/

namespace Shufflemath.HumanTime.FullDeal

open PilePlans

def table (i j : ℕ) : ℕ := if i = j then 2 else mixBlock 20 2 10 i j

/-- First place of packet number e in a pile, counting from zero. -/
def offset (e : ℕ) : ℕ :=
  if e = 0 then 0 else if e ≤ 5 then 2 + 3 * (e - 1)
  else if e ≤ 14 then 17 + 2 * (e - 6) else 35 + 3 * (e - 15)

/-- Place of origin in the whole deck after the deal. -/
def source (x : ℕ) : ℕ :=
  let d := x % 50
  let e := if d < 2 then 0 else if d < 17 then 1 + (d - 2) / 3
    else if d < 35 then 6 + (d - 17) / 2 else 15 + (d - 35) / 3
  (x / 50 + e) % 20 * 50 + offset ((20 - e) % 20) + (d - offset e)

set_option maxHeartbeats 4000000 in
lemma fits : PilePlans.Fits 1000 20 (fun _ => 50) (· / 50) table source 2 where
  size := by decide +kernel
  two := by decide +kernel
  place := by decide +kernel
  pl_lt := by decide +kernel
  holds := by decide +kernel
  still := by decide +kernel
  start_eq := by decide +kernel
  route_eq := by decide +kernel
  finish_eq := by decide +kernel
  lt := by decide +kernel
  twice := by decide +kernel
  pairs := by decide +kernel
  symm := by decide +kernel
  row := by decide +kernel
  v0 := by norm_num
  var := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma goes : Goes 1000 50 20 (fun _ => 50) table Action.tallyOf
    (0, 19, 0, 0) (0, 380, 380, 379) (0, 0, 19, 0) where
  small := by decide +kernel
  start_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  route_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  finish_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  one := by decide +kernel

end Shufflemath.HumanTime.FullDeal
