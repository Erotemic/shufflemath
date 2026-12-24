# Swap routes: one cheap route instead of a full one

**Author:** Claude Opus 5.6, 2026-12-24. **Status:** paper proof + Python
(`plancherel.py`, `two_sided.py`), brute-force checks, no Lean, no independent review.
Builds on [the sharper chain](2026-12-24-sharper-chain.md) and
[the two-sided residual](2026-12-24-two-sided-residual.md).

A plan is now a word. `F` is a full route (p^2 cells). A digit g is a route that only
exchanges cards inside groups of g neighbouring piles, about p g cells. At N=1000 a full
route costs 1920 s and `4` costs 320 s.

## Why it works

After three full routes one mode dominates: "these two cards share a pile". Killing it does
not need a full route. In the sum over irreducibles

    chi2(word) = sum_lam d_lam || product of A_lam over the word ||_HS^2

every swap round is a contraction, so

- **degrees 1 and 2** are computed exactly for the word itself, swaps included;
- **degrees >= 3** are bounded as if the swaps were absent.

## What else had to improve (N=1000)

1. **Middle degrees, k near N/2.** `h_k <= (T_J - 1) / C(J,k)` needed J <= N-k. For larger J
   the multiplicity of S^lam on J marked cards counts the standard fillings of
   lam/(N-J). Interleaving a filling of mu with the J-k new cells of row 1 is legal if mu's
   first row never overtakes row 1. It is hardest if mu fills its first row, of length at
   most b = min(k, N-k), first. By reflection at least
   `C(J-k+b, b) - C(J-k+b, b-(N-J)-1)` interleavings survive.
2. **Two-class table.** With 50 cards in 20 piles the cells are 2 and 3. Put 3 where the
   half of the row matches the parity of the column. Then two routes make a single card
   exactly uniform, and h_k is exact for k <= 7 (`h_exact`).
3. **Degrees 3 to 5 over several routes.** A deal between class tables depends only on
   which marked cards share a pile and on the pile classes, so the chain on k cards lives on
   (set partition, classes): 94 patterns for k = 4, 454 for k = 5. How many piles have
   each pair of row and column class enters the count (corrected the same day). `class_traces` gives
   the exact h_k of F^r. For blocks F^r1, F^r2, ... between swaps, degree k adds at most
   C(N,k) times the product of the block values, since
   `sum f^mu prod H <= prod sum f^mu H`. One-route values overstate this badly: the largest
   part of A_lam is nilpotent.

## First-order cancellation next to a swap

The first-order part of an error cancels when two ideal phases lie on one side, if

- the nearer route deals equal slices within groups of piles (full constant table, or a swap
  with equal cells; equal nonzero cells alone are not enough), and
- the farther route is a constant full table.

After the error: exchanging slices x and y of the bad pile flips the sign, and exchanging
the names of piles x, y leaves every other card alone, because both receive equal slices
from the same piles. The next route treats x and y alike. Before the error: the slices at
a junction come from two piles whose contents are exchangeable, because the farther route
filled them alike, and both hand equal slices to the same piles. Checked on 16 cards.

## Result

| Instance | word | U before | U now |
|---|---|---|---|
| N=1000, 1/100 | FFF | 12391 | **9592** |
| N=1000, 1/1000 | F4FF | 13441 | **11841** |
| N=500, 1/1000 | 2FFF | 3688 | **3477** |

At N=503 and N=200 the search still prefers full routes only. Tried and not useful: a second
swap (it adds a riffle phase), and words with two full routes (degrees >= 3 are too large).
