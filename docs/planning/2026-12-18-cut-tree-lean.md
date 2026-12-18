# Cut-tree lemma arithmetic core formalized in Lean: `g(m) = ceil(m/cap) - 1` (2026-12-18)

Lean increment for the planner's forcing-theorem track (step 2 of
`docs/planning/2026-12-17-joint-resource-bound-probe.md`): the arithmetic core
of the cut-tree lemma, the 9-cut / 18 s handling term that gates the candidate
joint bound `T >= 246 s`. New module `Shufflemath/HumanTimeCutTree.lean`
(registered in the `Shufflemath.lean` aggregator); quiet build, aggregator
builds, `./dev/verify_next_phase.sh` exit 0 (453 Python tests OK).

## What is now proved

Write `chunkCount cap m = (m + cap - 1) / cap` (ceiling division) and
`g cap m = chunkCount cap m - 1`. The module proves, for `1 <= cap`:

1. **Covering property.** `m <= chunkCount cap m * cap` (`chunkCount_mul_ge`),
   via `Nat.mod_add_div` and `Nat.mod_lt`; plus `chunkCount_pos` (`1 <= m`
   gives `1 <= chunkCount`) and `chunkCount_le_cap` (`m <= cap` gives
   `chunkCount = 1`, the base equation's closed form).

2. **Superadditivity (the ceiling inequality).**
   `chunkCount cap (a+b) <= chunkCount cap a + chunkCount cap b`
   (`chunkCount_add_le`), from the covering property and
   `Nat.add_mul`/`Nat.add_le_add_right`.

3. **Chunk-step identity.** For `cap < m`:
   `chunkCount cap m = chunkCount cap (m - cap) + 1` (`chunkCount_sub`) —
   cutting off a full chunk.

4. **Split minimum.** For `cap < m`, the minimum over proper splits
   `1 <= k < m` of `(g k) + (g (m-k))` equals `chunkCount cap m - 2`
   (`split_min_sub_eq`): superadditivity bounds every split from below
   (`Finset.le_min'`), and `k = cap` attains the bound — a full chunk plus
   the remainder (`Finset.min'_le` with the identity in (3), `g cap = 0`).

5. **The closed form solves the cut DP.** `cover_dp_solves`: `g = chunkCount
   cap · - 1` satisfies the base equation `g m = 0` for `m <= cap` and the
   recursion `g m = 1 + min_{1<=k<m} (g k + g (m-k))` for `m > cap`.

6. **Uniqueness (the cut-tree lemma, DP form).** `cover_dp_unique`: any
   `g : ℕ → ℕ` satisfying those two DP equations equals
   `chunkCount cap m - 1 = ceil(m/cap) - 1` (strong induction on `m`; below
   cap the base equation pins `g`, above cap the recursion's split minimum is
   pinned from below by superadditivity and attained at `k = cap`). This is
   the Lean content of the induction claimed in the 2026-12-17 note; the
   relaxed-BFS check there (all `n <= 12, cap <= 5`, with and without
   zero-cost stacks — 34/34 cases) remains the empirical verification of the
   DP itself.

7. **The 9-cut term.** `forced_cuts_500_cap_50 : chunkCount 50 500 - 1 = 9`
   (`norm_num`): covering the single 500-pile at cap 50 forces 9 cuts = 18 s
   at the reference cut cost — the handling term of the candidate
   `T >= 228 + 18 = 246 s`.

## What is still paper-stage

The DP is the *arithmetic* core only. The grammar-level reduction that turns
it into a physical handling lower bound — only `cut` splits a pile, `stack`
only merges, a route requires all input piles `<= cap`, so the first cut of
an over-cap pile splits it into two independently-evolving piles and
`g(m) = 1 + min_k (g k + g (m-k))` — is still a paper theorem
(`docs/planning/2026-12-17-joint-resource-bound-probe.md` §forced splitting).
The **stack-monotonicity step** ("stacks never help") is the flagged Lean
target. And the connectivity upgrade of the forcing theorem still needs the
confinement theorem (pulled-back active sets -> component cap), whose Lean
formalization needs the position-map machinery.

## Consequences for the certified bounds

None yet — the certified interval is unchanged: **[228, 230496] s proven,
121476 s conjectural** at (N=500, eps=1/1000, reference profile). The
candidate `T >= 246 s` stays a candidate: certifying it needs the
grammar-level cut-tree step (stack monotonicity) plus the confinement
theorem, on top of this module and `HumanTimeForcing.lean`, which together
now discharge the analytic core and the DP/closed form.

## API notes recorded for future modules

- **omega drops hypotheses containing `%` with non-constant modulus.** The
  `Nat.mod_add_div` equation `(m+cap-1) % cap + cap * ((m+cap-1)/cap) = m+cap-1`
  is unusable by omega as stated (the modulus `cap` is a variable atom). Fix:
  `set r := (m + cap - 1) % cap` to make the remainder an opaque atom, then
  the equation is linear in atoms `r`, `m`, `cap`, and the product.
- **omega/linarith do not identify `a * b` with `b * a` as atoms.** Bridge
  orientations explicitly (`Nat.mul_comm`) or generalize the product:
  `suffices hgen : ∀ X : ℕ, r + X = m + cap - 1 → m ≤ X` leaves omega only
  variables.
- **linarith chokes on nested Nat truncated subtraction** (`cap - 1` inside
  `a + b + cap - 1`). Restructure subtraction-free
  (`Nat.add_le_add_right`) plus an omega-proved reassociation
  `a + b + cap - 1 = a + b + (cap - 1)`.
- **`rw` chains auto-close via `rfl`**: a trailing `omega` after a rewrite
  chain that ends in a numeral identity (`1 + 0 = 1`) gets "No goals to be
  solved"; but `x + 0 = x` for a *variable* `x` is not rfl-closed
  (`Nat.add_zero` is not definitional), so the trailing omega there is needed.
- **`push_neg` is deprecated** in this toolchain; `replace hk : cap < k := by
  omega` handles `¬(k ≤ cap)` directly (omega negates linear constraints).
- Confirmed again: `Nat.add_div_of_dvd_right` takes dvd on the LEFT summand;
  `Nat.mul_div_cancel_left` has the divisor on the left;
  `Nat.add_mul : (n + m) * k = n * k + m * k`; `Nat.dvd_mul_left a b : a ∣ b * a`.

## Next steps

1. **Lean:** the grammar-level cut-tree step (stack monotonicity: cuts form a
   splitting tree; stacks never help) and the confinement theorem
   (pulled-back active sets -> component cap). Together with
   `HumanTimeForcing.lean` and this module they certify the candidate 246 s.
2. **Handling integer program** (merge pricing) at (N=500, p=10, cap 50);
   small-case validation first. True H likely 50-70 s => T ~280-300 s.
3. **TV-decay rate lower bound** per action — still the open mechanism for
   the conjectural gap.
4. Queued: bivariate power-sum two-card evaluator (K2 at a = 65536), then the
   §D2 pair-survival DP at (n=500, p=10, r=16).