# Surviving pairs: a lower bound for the passes

**Author:** Claude Opus 5.6, 2026-12-24. **Status:** Lean, `Script.Plays.survivors` in `Shufflemath/HumanTime/Marks.lean`, with the
tail E (N - m)+ <= E 2^N / 2^(m + 1) instead of the exact one. That costs at most one pass in the headline rows. The Python bound uses the exact tail.
Code: `bounds.surviving_pairs`, `bounds.pass_gaps_needed`. Tests: `tests/test_surviving_pairs.py`.
It replaces the potential of [2026-12-23](2026-12-23-charged-cuts-and-damped-residual.md) section 1, which it never fell below in about 500 comparisons.

**Setting.** A plan on n cards with c cuts, stacks, and GSR passes on s_1, s_2, ... cards. TV <= eps at the end. Prices do not matter.
A pair x, x + 1 of the new deck is *alive* while no cut has gone between them and in every pass they were
two neighbours that got the same coin. An alive pair is adjacent and in order. Let R be the number of passes on a pair's pile while alive.

**1. Fair coins.** Read a pass as a word w of s coins, one for each place of the result. The pair of places j, j + 1 of the result holds
two former neighbours of one packet iff w_j = w_{j+1}. *Each set of gaps of the pile survives for exactly two words.* Proof: the gaps that
do not survive cut the pile into k blocks. The upper packet is the first blocks, the lower packet the others, and the
word takes blocks from the two packets in turn. So for even k both have k/2 blocks and either may start; for odd k the
one that starts has one more. Two words each time. Hence, given all that came before, the alive pairs of the pile survive by
independent fair coins. The r-th coin of each pair is therefore an array of independent fair coins, and

    #(alive at the end, R >= r)  <=  N_r,   N_r ~ Binomial(n - 1, 2^-r),   for every plan.

**2. No place collects survivors.** For each j, P(w_j = w_{j+1}) = 1/2, so the matrix 2 P(gap i survives and moves to place j) has all row and column
sums 1. Follow each pair with this matrix, that is, as if it always survived. Then the n - 1 pairs are one unit of mass each, every
gap of the layout holds at most one unit, a cut destroys at most one unit, and stacks and moves none. With Q_k the mass that
reaches the end after k passes:

    sum Q_k >= n - 1 - c,     sum k Q_k <= sum (s_i - 1) =: G,     E #(alive at the end, R = k) = 2^-k Q_k.

**3. The end.** Let W be the number of x directly followed by x + 1 in the final deck. min(W, m) is between 0 and m, so for each r and m

    sum_{k >= r} 2^-k Q_k  <=  E min(W, m) + E (N_r - m)+  <=  E_uniform min(W, m) + m eps + E (N_r - m)+.

Let b_r be the least right side over m. For 2^r of the order of n it is about 1 or less. The old bound had 1 + n eps for all r: it allowed
that with probability eps nearly all pairs survive. Fact 1 excludes that.

**4. Duality.** For any mu and nondecreasing weights L_r >= 0 with L_r >= 2^r (mu - r): k + 2^-k L_k >= mu for each k, so

    G >= sum k Q_k >= mu (n - 1 - c) - sum_r (L_r - L_{r-1}) b_r.

The code takes the least such L for mu in steps of 1/8.

**Limits.** Only separation counts here, so one hand gets log2 n passes instead of the true 1.5 log2 n. The missing part is the order of
cards from different packets, and a single swap of two halves can cancel its first-order part. Also, a plan with W close to its uniform mean may have
survivors and a matching lack of other neighbours. If that could be excluded, b_r would drop to about eps, which would add up to log2(1/eps) passes per card.

## In closed form

The weights l_q above add up to 2^(nu+1), and sum l_q / 2^q = nu + 2 + nu(nu+1)/4. Take m_q = 2 ceil((n-1)/2^q). Then
(1 + 2^-q)^(n-1) <= 4^((n-1)/2^q) makes every tail at most 1/2, and nu + 1 = L = floor(log2(n-1)) gives

    gaps + (L+1) cuts >= (n-1) (L - 1/2 - eps (L^2 + 3L + 8)/2)

for every n >= 3, cap and eps. Lean: `Script.Plays.gaps_ge` in `Shufflemath/HumanTime/AnySize.lean`.
