# Review of `3024afa` .. `9c64660` (2026-12-25)

**NOT COMPLETE** (see [`docs/GOAL.md`](../../GOAL.md)). By Claude Opus 5.6. The commits are four notes: tasks B, C, D, F were read and called
blocked or too large, E was not tried. No code, no theorem, no interval moved. By working rule 2 that is not progress. Some of
the blockers are real, two are not, and two tasks were too large as I had written them. They are split below.

## 1. The degree-2 link is not missing: 83 s and 103 s are within reach

The note said nothing links the two-card kernel to the degree-2 sectors of the regular representation. The link is Young's rule, and item 3 of the
same note already uses it.

- Functions of an ordered pair of places contain V_(s-1,1) twice, V_(s-2,2) once (in the even ones) and V_(s-2,1,1) once (in the odd ones).
- A law mu acts on every copy of V_lambda by the **same** matrix lambda(mu), up to a change of orthonormal basis. So the norm of mu on V_lambda inside
  L2(S_s) is its norm on the copy inside the pair functions, at most the HS norm there. Dimensions of the two spaces do not matter.
- With K1, K+, K- the r-pass kernels on places, unordered pairs, and odd functions of pairs, and h = |K1|^2 - 1:

      |lambda(E_r)|_HS^2 = h                     for (s-1,1)
                         = |K+|^2 - 1 - h        for (s-2,2)
                         = |K-|^2 - h            for (s-2,1,1).

Checked on the whole group for s = 5, r = 2: 0.0102233887 and 0.0808868408 both ways.

So nu(r)^2 may be the largest of those three, of rest / (s (s-1) (s-5) / 6) with rest = chi2 minus the shares of degree 1 and 2, and of the bound for
the conjugates, s^2 (s-1)^2 2^(-r(s-5)) (fix two cards instead of one in the argument for `operator_error`; about 1e-75 here, recheck it).
For s = 50:

| r | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|
| nu, new | 4.6063e-2 | 2.3014e-2 | 1.1505e-2 | 5.7522e-3 | 2.8761e-3 | 1.4380e-3 |
| `operator_error` | 9.1914e-2 | 2.7076e-2 | 1.1976e-2 | 5.8117e-3 | 2.8844e-3 | 1.4395e-3 |

Put into `Resting.error`, this gives TV <= 8.55e-3 for passes 6, 11, 6 (83 s) and 9.69e-4 for 6, 8, 8, 6 (103 s). 27 passes as 6, 8, 7, 6 still fail (1.31e-3).

**Speed.** One product of the 1225 x 1225 kernels takes about 220 s in plain Python and well under a second with numpy; `math.sumprod` is slower, not
faster. So keep the few squared norms |K+|^2, |K-|^2 for s = 50, r = 6 to 11 as constants (rounded up), as `FEW_CUTS` does, with the numpy script that makes
them and a test that recomputes them for small s. Other s keep `operator_error`.

## 2. The clumpy note: right numbers, wrong conclusions

I recomputed n = 5 and 6. The pass counts are one too high (the unshuffled deck was counted as a pass). The decay rates and the fact that TV / stay^m grows are right. Corrections:

- "At stay = 9/10 TV stays above 0.5 for 40 passes" is false: at n = 5 it is 0.42 after 20 and 0.23 after 40. It falls by a factor 0.971 a pass, so it does reach 1/100, after 132 passes.
- "The slowdown is a property of stay, not of deck size": three sizes cannot show that. The rates at 3/5 and 7/10 rise with n (1.56, 1.58, 1.60).
- The union bound is not refuted at stay = 1/3. There `stay` is not the survival of the worst pair: two places apart it is
  stay^2 + (1-stay)^2 = 5/9. At 3/5 the growth of TV / stay^m does refute it.
- "Neither is known" should be "I did not find one". The script was left in `/tmp`; evidence for a claim belongs in the repo.

A structure worth using: for stay >= 1/2 each letter is, with chance 2 - 2 stay, a fresh fair coin, and otherwise a copy of the one before. So a clumpy pass is a GSR
pass of a deck in which random neighbours are glued. And for small decks no bound is needed: the exact law is a proof.

## 3. The other blockers

- **B, five cuts:** agreed. It rests on a search of 90 billion scripts, and is a bad next task.
  **Four cuts at N = 100, eps = 1/100 is a different, smaller problem** and should not have been put with it. `four_cuts_by` gives TV >= 1/n and needs eps < 1/n. The search finds 2/n
  for three cuts. Look at which constructors of `Stage₄` cost only 1/n: `lacks` and `hole` name a single card. Where the card comes from a
  colour class of two or more cards that misses the place or pile, the loss is at least 2/n.
- **D:** fair, but it only restates the known lead. No attempt was made.
- **F:** agreed, too large as I wrote it. Since task A the target is the certificate by degree, not `two_sided.py`, and its first half needs no representation theory.
- **E** was called open and left. It is the one that decides X <= 2.

## 4. Working habits

1. A blocker needs evidence like any other claim: a counterexample, or the exact goal that failed in Lean or Python. "Nobody has proved" is not evidence. Test
   it on the smallest case first; the link in section 1 takes a minute on five cards.
2. Reading a task and writing why it is hard is not an attempt. Make one before moving on.
3. All four commits carry the author date 00:00:00 -0800, while they were made between 06:31 and 08:14 local time. Leave the date to git.
