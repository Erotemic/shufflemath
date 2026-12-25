# Spreading the cards takes (N/M) log2(N/M) stacks

**Author:** Claude Opus 5.6, 2026-12-24. **Status:** proved in Lean for every legal script
(`Shufflemath/HumanTime/Mixing.lean`, `Script.Plays.mixing`), and for any way
of mixing the pile in hand (`mixing_by`): the argument only uses that a pile keeps its cards. Python: `bounds.min_cuts`.

Follow single cards only. Give every position a label: its own at the start, and one
common new label for a whole pile each time that pile is riffled. Let `P_l(c)` be the
expected number of times card c sits on label l, and

    Phi = sum over labels l and cards c of P_l(c) log2( |l| / P_l(c) ).

This is the entropy of single-card positions after averaging over equal labels.

- **Cuts, stacks and moves** do not change Phi: labels travel with their positions.
- **A riffle** of s <= M cards takes positions out of old labels and pools them. Taking out
  cannot raise Phi (log-sum inequality). Pooling parts of sizes m_1, m_2, ... raises it by
  at most `sum m_i log2(s/m_i)`, the entropy of the label counts.
- **Only stacks make labels change** along a pile. If the pile has j places where the label
  changes, it holds at most j + 1 labels, so the gain is at most `s log2(j+1) <= M j`, and
  the riffle uses up all j places. Cards never riffled before count as one stretch; they
  add at most log2 M each, once.

So `Phi + M (places) + log2 M (cards never riffled)` starts at `N log2 M` and rises by at
most M per stack.

**At the end** every card has been riffled, no label holds more than M cards, so at least
N/M - 1 places are left, and Phi is at least the entropy of the positions. TV <= eps lets no
set of cards be more than eps too likely at a position, which costs at most
`(1 + N eps) log2(1 + N eps)` in total. With S stacks:

    M S >= N log2(N/M) + N - M - (1 + N eps) log2(1 + N eps).

Cuts and stacks are equal in number, since a plan starts and ends with one pile.

| N, cap | N/M piles need | now, 1/1000 | now, 1/100 |
|---|---|---|---|
| 99 and 100, 50 | 1 | 3 | 3 |
| 200, 50 | 3 | 11 | 11 |
| 500, 50 | 9 | 43 | 42 |
| 1000, 50 | 19 | 106 | 105 |
| 503, 47 | 10 | 47 | 46 |

**Is it tight?** Pairwise half-and-half exchanges (a butterfly) with perfect riffles would
meet the leading term. The planner's plans use a full p x p table per route, 90 cuts each
at N=500. So sparse routes are the natural place to look for a better U.
