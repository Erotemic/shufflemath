module

public import Shufflemath.FiniteDeck.CostCertificate
public import Shufflemath.FiniteDeck.Histograms

@[expose] public section

namespace Shufflemath.LiteratureSeeds
open scoped BigOperators

-- Executable arithmetic candidate, NOT yet connected to the semantic GSR law.
-- Prove E.1/E.2 then normalization and the Worpitzky triangular system.
-- Do not define these executable counts using Fintype.card (Deck n).

def eulerianPrefix (n : Nat) : Nat → List Nat
  | 0 => []
  | t+1 =>
    let prev := eulerianPrefix n t
    prev ++ [(t+1)^n - ∑ j ∈ Finset.range t,
      prev.getD j 0 * Nat.choose (n+t-j) n]

-- For n=0 there is one empty permutation, with zero descents.
def eulerianCounts (n : Nat) : List Nat := eulerianPrefix n (max 1 n)

def countDesc (n d : Nat) : Nat := (eulerianCounts n).getD d 0

def labelFiberNum (n a d : Nat) : Nat := Nat.choose (a+n-1-d) n

def absDiff (x y : Nat) : Nat := max x y - min x y

def localTVNum (n a : Nat) : Nat :=
  let es := eulerianCounts n
  ∑ d ∈ Finset.range (max 1 n),
    es.getD d 0 * absDiff (n.factorial * labelFiberNum n a d) (a^n)

def localTVDen (n a : Nat) : Nat := 2 * n.factorial * a^n

def productTVNum (m n a b : Nat) : Nat :=
  let left := eulerianCounts m
  let right := eulerianCounts n
  ∑ d ∈ Finset.range (max 1 m), ∑ e ∈ Finset.range (max 1 n),
    left.getD d 0 * right.getD e 0 *
      absDiff (m.factorial * n.factorial * labelFiberNum m a d * labelFiberNum n b e)
        (a^m * b^n)

def productTVDen (m n a b : Nat) : Nat := 2 * m.factorial * n.factorial * a^m * b^n

/- Proof obligations (in this order):
1. eulerianPrefix length=t by induction; getD of old entries unchanged by append.
2. semantic counts Esem(n,d) satisfy triangular system, with t<n and n>0.
3. induction t<=n gives eulerianPrefix getD=Esem for d<t. At the new entry,
   use the triangular identity to justify the Nat subtraction (no saturation).
4. n=0 singleton separate. a>0,b>0 for denominator positivity.
5. grouping by desc using finite observation and exact law gives
     (localTVNum n a : Rat) / localTVDen n a = Dist.tv localLaw uniform.
   Two independent piles analogously via product masses. Use integer absDiff
   equality and clear positive common denominators. Check sum notation and
   exact import names against the pin before moving to canonical modules.
6. Monotonicity in riffle counts via semantic convolution + contraction,
   then use closed scalar computation for 99/50/49 witnesses and bounded
   search. Do not evaluate any distribution on permutations in native_decide.
-/
end Shufflemath.LiteratureSeeds
