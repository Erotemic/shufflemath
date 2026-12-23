# Hint guide: simpler proofs, faster builds, faster planner

**Date:** 2026-12-23. **Author:** Claude Opus 5.6. Companion to the
[2026-12-23 review](../reviews/2026-12-23-progress-review.md), which lists where
the proofs could be more elegant. This file has measurements and working code.

Timings are single runs on the 30-core VM, with other jobs running, so read them
as sizes, not benchmarks. "Tried" means I ran it in a scratch copy and nothing
in the repository was changed.

## 1. Quick wins, in order

| Change | Before | After | Status |
|---|---|---|---|
| `blSpectralRadius_commander_pin` by `decide +kernel` | file 150-190 s | file 8-11 s | tried, compiles, standard axioms only |
| `dev4_law11` by `decide +kernel` | file 38-41 s | file 17 s | tried, compiles |
| Integer sweep for `fixed_exchange_tv`, cache `single_tv` | two-pile search, N=99: 23.4 s | 0.6 s | tried, same plan returned |
| Give the legacy routing search the best known cost | N=500 plan: 84 s, about 94% in that search | not measured end to end | filter tried: 1848 candidates to 183 in 0.14 s |
| Run test files in parallel | 818 s summed | 210 s with 4 workers | tried, all 53 files pass |

### 1.1 Two Lean one-liners

    theorem blSpectralRadius_commander_pin : ... = 1 / 98 := by
      decide +kernel

This replaces the 49-way `interval_cases` plus `norm_num`, and the
`maxHeartbeats 8000000`. It needs no `native_decide`.

Plain `decide` evaluates the proposition in the elaborator and again in the
kernel. `decide +kernel` does it once. Try it for any closed computation on
`Nat`, `Int` or `Rat` that takes more than a second. It is not magic:

- `ToySchedule.lean` (74-102 s) did **not** get faster. Its cost is about 25
  `show` steps that unfold `transferSlotNat` at 2 to 7 s each. Prove one lemma
  that gives the value of `transferSlotNat` for a general position, then
  `rw`/`simp only` with it.
- The `exchangeChainTV` pins in `TwoPileExchange.lean` did not finish in 200 s
  with `decide +kernel`, so keep `native_decide` there. They cost about 21 s of
  that file's 26 s. Move them to a leaf file (`TwoPileExchangePins.lean`) so
  that editing the general theory does not re-run them.

Next slowest files: `Optimizer` 34 s, `MultiPileExchange` 31 s, `BLRefinement`
25 s, `BernoulliLaplace` 24 s, `HumanTimeDyadic` 23 s. Most others take 5-10 s,
of which about 1.5-3 s is imports. `lake env lean -Dprofiler=true
-Dprofiler.threshold=300 File.lean` names the slow step.

### 1.2 Exchange chain in integers

`fixed_exchange_tv(n,m,k,t)` restarts from t = 0 for every t and normalises a
`Fraction` at every addition. Keep integer numerators over one denominator and
return all t at once. It agreed exactly with the old function on 7 parameter
sets for t = 1..8 (6.25 s to 0.02 s):

    def chain(n,m,k,tmax):
        """[q_0, ..., q_tmax]: exact exchange TVs in one integer sweep."""
        l=n-m; lo=max(0,m-l); D=comb(m,k)*comb(l,k); C=comb(n,m)
        tgt=[comb(m,x)*comb(l,m-x) for x in range(m+1)]
        P=[None]*(m+1)
        for x in range(lo,m+1):
            A=[comb(x,a)*comb(m-x,k-a) for a in range(k+1)]; B=[comb(m-x,b)*comb(l-m+x,k-b) for b in range(k+1)]
            r={}
            for a,ca in enumerate(A):
                if ca:
                    for b,cb in enumerate(B):
                        if cb: r[x-a+b]=r.get(x-a+b,0)+ca*cb
            P[x]=r
        row=[0]*(m+1); row[m]=1; den=1; out=[]
        for t in range(tmax+1):
            out.append(Fraction(sum(abs(row[x]*C-tgt[x]*den) for x in range(m+1)),2*den*C))
            new=[0]*(m+1)
            for x,p in enumerate(row):
                if p:
                    for y,w in P[x].items(): new[y]+=p*w
            row=new; den*=D
        return out

Also put `@lru_cache(None)` on `single_tv`. The N=99 search calls it 10581
times on a small set of arguments. Keep the old function as the test oracle.

The rule behind both: inside a loop use integers over a common denominator, and
build one `Fraction` at the end.

### 1.3 Stop searching for plans that cannot win

At N=500 the planner spends almost all its time in `plan_deterministic_routing`,
whose best plan costs 230496 s. The Plancherel plan costs 5041 s and is found in
about 8 s. So:

1. Run the cheap, strong families first.
2. Pass the best cost so far as `cutoff` to `plan_deterministic_routing`.
3. For each (table, r), the cutoff allows at most
   `tmax = cutoff // (2*route_floor + riffle time per macro)` macros. If
   `macro_tv_bound(n, q_alpha, tmax) > eps`, skip it. That is one small power
   instead of a doubling and bisection search over huge ones.

`min_macros` alone took 64 of 126 profiled seconds, all in `Fraction.__pow__`.
Where it is still needed, guess t with `math.log1p`, then confirm t and t-1 with
exact arithmetic. The final check stays exact, so soundness is unchanged.

Test: the returned plan must be identical with and without the cutoff.

### 1.4 The gate

`verify_next_phase.sh` runs 53 test files one after another. Run one process per
file, for example with `xargs -P 8`, and fail if any fails. Keep every test. The
floor is the longest file, so split those next:

| Test | Seconds | Note |
|---|---|---|
| `test_overlap_tv_measurement...two_macros_saturating` | 112 | one brute-force case |
| `test_labeled_spectrum...k6 p2_s8_full` | 97 | old eigenvalue route |
| `test_deterministic99_planner...plan_law_fixtures` | 68 | five independent fixtures |
| `test_recommend_cli...all_examples` | 55 | full planner runs; 1.2 and 1.3 should help |
| `test_shape_chain_int_ladder` (two tests) | 91 | old eigenvalue route |

The eigenvalue-route files support no current bound. If they still dominate once
parallel, ask the operator about an opt-in flag like `--pair`. Do not delete them.

## 2. Start-independence, once, for every protocol

This compiles against the current library (standard axioms only). It covers any
number of piles and any list of position actions, and does the job of the
membership-level argument in `TwoPileIdealLeg.lean` (`membershipPermEquiv`
equivariance, transitivity, unrolling, marginal constancy). It uses your
`map_dist_join` and `deckRelabelEquiv`, which should move to a base file.

```lean
variable {α : Type*}

/-- `K` commutes with the relabelling `f`. -/
def KernelEquivariant (f : α → α) (K : FiniteKernel α α) : Prop :=
  ∀ x, K (f x) = (K x).map f

theorem KernelEquivariant.apply_map {f : α → α} {K : FiniteKernel α α}
    (h : KernelEquivariant f K) (μ : Dist α) :
    FiniteKernel.apply (μ.map f) K = (FiniteKernel.apply μ K).map f := by
  show ((μ.map f).map K).join = ((μ.map K).join).map f
  rw [map_dist_join, Convexity.StdSimplex.map_map, Convexity.StdSimplex.map_map]
  congr 2
  funext x
  exact h x

theorem KernelEquivariant.comp {f : α → α} {K L : FiniteKernel α α}
    (hK : KernelEquivariant f K) (hL : KernelEquivariant f L) :
    KernelEquivariant f (FiniteKernel.comp K L) := by
  intro x
  show FiniteKernel.apply (K (f x)) L = (FiniteKernel.apply (K x) L).map f
  rw [hK x, hL.apply_map]

theorem kernelEquivariant_identity (f : α → α) :
    KernelEquivariant f (FiniteKernel.identity : FiniteKernel α α) := by
  intro x
  show Dist.pointMass (f x) = (Dist.pointMass x).map f
  simp [Dist.pointMass]

theorem kernelEquivariant_compList {f : α → α} (Ks : List (FiniteKernel α α))
    (h : ∀ K ∈ Ks, KernelEquivariant f K) : KernelEquivariant f (compList Ks) := by
  induction Ks with
  | nil => rw [compList_nil]; exact kernelEquivariant_identity f
  | cons K Ks ih =>
    rw [compList_cons]
    exact (h K (by simp)).comp (ih fun L hL => h L (by simp [hL]))

theorem permutationActionKernel_equivariant {N : Nat} (noise : Dist (Deck N)) (g : Deck N) :
    KernelEquivariant (fun d : Deck N => d.trans g) (permutationActionKernel noise) := by
  intro d
  unfold permutationActionKernel
  rw [Convexity.StdSimplex.map_map]
  rfl

/-- Start-independence for every deck kernel that commutes with relabelling. -/
theorem tv_uniform_start_independent {N : Nat} (K : FiniteKernel (Deck N) (Deck N))
    (hK : ∀ g : Deck N, KernelEquivariant (fun d : Deck N => d.trans g) K) (d₁ d₂ : Deck N) :
    Dist.tv (K d₁) (GSR.uniformDist (Deck N)) = Dist.tv (K d₂) (GSR.uniformDist (Deck N)) := by
  classical
  have hd : d₂ = d₁.trans (d₁.symm.trans d₂) := by
    rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  have hu : (GSR.uniformDist (Deck N)).map (deckRelabelEquiv (d₁.symm.trans d₂)) =
      GSR.uniformDist (Deck N) :=
    GSR.map_bijective_uniformDist (deckRelabelEquiv (d₁.symm.trans d₂))
  have hk : K d₂ = (K d₁).map (deckRelabelEquiv (d₁.symm.trans d₂)) := by
    conv_lhs => rw [hd]
    exact hK _ d₁
  rw [hk]
  conv_rhs => rw [← hu]
  exact (Dist.tv_map_eq_injective _ _ _ (deckRelabelEquiv (d₁.symm.trans d₂)).injective).symm
```

To use it, show each step is a `permutationActionKernel` (or equivariant), apply
`kernelEquivariant_compList`, then `tv_uniform_start_independent`. The ideal
reset still needs its own equivariance lemma if it is not already stated as a
position action.

Do not rewrite finished two-pile proofs just for style. Use this for the p-pile
theorem, and retire the special version when nothing imports it.

## 3. Proof habits that would have saved work this week

- **Ask what property the proof uses.** The descent used "each step has a small
  error and the ideal tail contracts"; that is `weightedTelescope`. Search the
  library for the property, not for the protocol's name.
- **Prove equalities of kernels, not of masses.** The proofs that open with
  `StdSimplex.ext; Finsupp.ext; intro T` then expand sums are the long ones.
  Working with `map`, `join`, `comp` keeps them to a few rewrites, as above.
- **Uniform law under a bijection.** To push a uniform law through a map, build
  the `Equiv` and use `GSR.map_bijective_uniformDist`; for an injection use
  `GSR.map_injective_uniform_mass`. In `fixedPair_forget_pushforward`, the
  `Equiv` between pairs of k-subsets and reachable piles (S \ T, T \ S) would
  replace most of its 219 lines.
- **Name repeated side conditions once.** The proofs that a two-pile partition
  has card m and N - m are pasted inline many times there. Make them lemmas, or
  carry one `ExchangeAdmissible`.
- **Keep numbers out of theory files.** Theory in one file, pinned scalars in a
  leaf file that nothing else imports.
- **Narrow imports in new files.** Import what is used rather than
  `Mathlib.Tactic` by default, and check that it actually helps before changing
  old files.
