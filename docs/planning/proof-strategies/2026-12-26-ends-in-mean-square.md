# Two swaps: the first and the last phase in mean square

Status: **Lean** (`TwoSwaps.lean`, `two_swaps_near`; for 51 to 100 cards `half_deck_tenth` and `half_deck_third` in `HalfDeck.lean`). Nobody outside has reviewed it.

Riffle both piles `a` times, exchange, `b` times, exchange, `c` times. The earlier proof added the distance of every phase from a perfect mix, so every phase had to be
nearly perfect alone. Here only the middle one has to be. That gives 7, 11, 7 riffles for each half instead of 11, 9, 9 (100 cards, within 1/10).

1. **Middle phase.** Replace it by a perfect mix of both piles. The original argument uses the sum of the two local distances as an upper bound t.
2. **End.** Of any statistic of the deck, the perfect mix, the exchange and `c` riffles leave at most the share `l + ν` of the mean square:
   - `l` bounds the squared eigenvalues of "mix, exchange, mix" (`swap_small`). Statistics of one or two cards lose nearly everything in an exchange of half a pile
     (`clean_shrinks`). A statistic of `j >= 3` cards comes in at least `C(N, j) / (j + 1)` copies, so the trace leaves little for each.
   - `ν` is what `c` riffles keep of a statistic of one pile (`riffle_fifty`). A pile of fewer cards is a pile of 50 seen through some of its cards (`push_smaller`),
     so one number serves all sizes.
3. **Front.** Behind the first phase and its exchange, a statistic that does not see the order inside the piles is at most `√(X - 1)` times its root mean square. The exchange
   alone gives `N! · (its cells)! / (piles)!²`, about 6.3 at 100 cards. The riffles before it add little (`ahead_sq`): averaged over the order inside the parts that are
   exchanged, the first-order error of a riffle telescopes, and only the first and the last card of the pile count.
4. So the distance is at most `t + √((X - 1)(l + ν)) / 2`.

| 100 cards | `t` | end term | sum |
|---|---|---|---|
| 7, 11, 7 | 0.0406 | 0.0592 | 0.0998 |
| 7, 9, 6 | 0.1614 | 0.1621 | 0.3235 |

## One fewer middle riffle

**Lean, 2026-12-27.** For both 99 and 100, start with 50 in A.
At each swap, make the top 25 of each pile the new A, keeping A's
packet first. The symmetric batches above can be shortened while
keeping all five cuts. Here are the targets, using the
same \(l=471/10^6\) for both sizes.

| Cards | First A/B | Middle A/B | Last A/B | Passes | Target |
|---|---:|---:|---:|---:|---:|
| 99 or 100 | 7/7 | 9/8 | 6/6 | 43 | 1/3 |
| 99 or 100 | 7/7 | 11/10 | 7/7 | 49 | 1/10 |

The [five-pass start](2026-12-27-packet-moments.md) now saves another three passes per deck.
The staggered scripts above are still checked by [sharp_swaps_work](../../../Shufflemath/HumanTime/AnswerTwoPiles.lean).
[SharpSwaps.near](../../../Shufflemath/HumanTime/SharpSwaps.lean) combines the
following improvements. The kernel compares rational numbers after
squaring the nonnegative error budget that remains after the middle.

**Middle.** Let \(D,E\) be the two GSR densities against the uniform
orders of their respective piles. Independence gives the exact local TV
\(\mathbb E|DE-1|/2\), with expectation under the uniform product.
[JointRiffles](../../../Shufflemath/HumanTime/JointRiffles.lean) computes
this by two Eulerian sums. For any test whose values lie in a unit
interval, subtract the midpoint before bounding the error. This holds
at each incoming order. For 50 and 50 with 11 and 10 passes the result
is less than 0.045. Adding the separate distances costs more than 0.060.

**Front.** On a pile of \(s\) cards let \(q\) send each name to its
position, \(t\) be the cut and \(A=2^r\). Write the GSR density as
\(1+\beta K(q)+R(q)\), where \(\beta=s/(2A)\) and \(K\) counts
ascents minus descents. Averaging within each of the two packets
turns \(K\) into
\[
 f(q) = 1_{\{q(0)<t\}}-1_{\{q(s-1)<t\}} .
\]
The variance of this averaged density is at most
\(\mathbb E(\beta f+R)^2\) by Jensen, since averaging again fixes \(f\).
Reverse the names by \(J(i)=s-1-i\). The order \(qJ\) is uniform
when \(q\) is uniform, and \(f(qJ)=-f(q)\). Consequently
\[
 2\mathbb E[f(q)R(q)] = \mathbb E[f(q)(R(q)-R(qJ))]
 \le \mathbb E|R(q)-R(qJ)|.
\]
Reversal replaces \(d\) descents by \(s-1-d\). This leaves only Eulerian
sums and the known \(\mathbb E f^2=2t(s-t)/(s(s-1))\). The new bound
on the second moment is
\[
 1+\beta^2\mathbb E f^2 + \mathbb E R^2 +
 \beta\mathbb E|R(q)-R(qJ)|.
\]
[ReversedEnds](../../../Shufflemath/HumanTime/ReversedEnds.lean)
proves this for every cut and pass count with \(s\ge2\).
For a 25/25 cut after seven passes it is below 1.307. Multiply the two
bounds and the old exchange factor to get \(X\). The last phase
estimate is unchanged.

The shorter scripts disprove minimality of the earlier 44- and
50-pass routines among two-swap routines allowing unequal batches.
The minimum pass count is open. In particular the
[paper certificate by degree](2026-12-26-two-full-piles.md)
already gives a 48-pass candidate for the stricter target.

**Limits.** The end term does not fall below 1/50 with any number of riffles, because `l` stays, so at 1/100 the planner still uses the older plans (76 riffles). The
[certificate by degree](2026-12-26-two-full-piles.md), not in Lean, says that 7, 11 and 7 are even within 1/100: it does not lose the square root of `X`.

**Swaps that are off by a few cards** (floating point only, 100 cards, 7, 11, 7): 24 instead of 25 cards gives 0.13, 23 gives 0.21, 22 gives 0.35. Only `l` grows.

The same for every deck of 51 to 100 cards, 7, 11, 7, worst case (floating point only): split off by up to 2 cards and swaps by up to 1 gives 0.161; swaps off by 2 give 0.34,
at 54 cards. This is for packets that are equal both ways and in both swaps, which only needs a larger `g` in `Swap` (now 1). Real miscounts also change the sizes of the piles and
differ between the swaps. For that `three_phases` needs one exchange for each swap, `swap_small` an exchange between piles of different sizes before and after, and
`riffle_fifty` a pile of a few cards more than 50.

## Miscounts that differ everywhere (floating point only)

`dev/human_shuffle_planner/uneven_swaps.py` lets the split and all four packets be off, each on its own, so the piles change size too. Over all decks of 51 to 100 cards, 7, 11, 7 gives
at most 0.160 if everything is off by at most 1 card, and at most 0.327 (54 cards) if by at most 2. So "within 1/3 if you are off by up to two cards everywhere" should be provable.
It takes three numbers for an exchange with table `a, b; c, d` (rows: piles before, columns: piles after): one card `(ad - bc)^2 / (product of the four pile sizes)`, two cards similar,
and from three cards on `(focus - 1) / dim`. The script takes the dimension `C(N, j) - C(N, j - 1)` of the two-row shapes; Lean has `C(N, j) / (j + 1)`.

**In Lean** (`Uneven.lean`, `UnevenNumbers.lean`): what one uneven exchange leaves, for any table (`exchange_small`). With `u`, `w` the piles before and behind the exchange `κ`,
`passOver u w κ` is "mix, exchange, mix, less the mean". There and back it is symmetric and treats all cards alike, whatever `κ` is. Its eigenvalues are at most the product of what both ways
leave of a clean statistic of one or two cards (`passOver_few`), and for more cards the copies share the trace `crowd - 1` (`passOver_low`), with
`crowd = N! (cells)! / ((piles before)! (piles behind)!)`. For the worst table above (54 cards; 17 stay and 10 come, 12 go and 15 stay) the kernel confirms `l = 0.0346`, no worse than the script.

**The steps, all done.**
1. *Done, in Lean:* `three_phases` takes one exchange for each swap, and the piles may change their sizes.
2. *Done, in Lean:* `HumanTime/Trade.lean`. `trade` is the exchange with cuts after `a` and `c` cards, `miscounted` the routine with every count free, and
   `miscounted_near` its distance. First instance: `miscounted_54`, 54 cards, the worst case found with counts off by up to 2, within 1/3.
3. *Done, in Lean:* `riffle_54`, for every pile of up to 54 cards. (This list said 51 and 52; with every count off by 2, a pile of a deck of 99 can
   reach 54.) `NormOk.riffle` is the same for any pile size, from numbers.
4. *Done, in Lean:* `HumanTime/Miscounts.lean` and `Miscounted.lean`. The worst second exchange keeps `e` too many and gets `e` too few (`corner`), whatever
   the middle pile, so each first exchange is compared with that one. For two piles all depends on `Δ = |T₀₀ T₁₁ - T₀₁ T₁₀|`: statistics of one card
   keep `Δ ^ 2 / (product of the four pile sizes)`, and the checks are about whole numbers. `miscounted_third`: off by up to 2, within 1/3.
   `miscounted_sixth`: off by up to 1, within 1/6.
