# Closure bridge checks (ba7ae4a)

Run from repository root:

```
python dev/inkling-hints/2026-11-29-closure/check_closure_bridges.py
```

Standard library only. Exact finite tests: conditional ordered transfers, heterogeneous 12-card action sequence, uniform transposition observation square, arbitrary three-pile fixed-pair swap square, feasible histogram margins and stationary mass. Includes counterexamples to unconditional lumpability of ordered draws and to automatic within-pile uniformity after a conditional ordered transfer. These checks are independent examples, not Lean proofs. The 12-card case composes actual position permutations, not an exhaustive 12! search. No Deck 99 enumeration. Keep the earlier independent boundary/optimizer checks as separate regressions.

See `docs/planning/proof-strategies/2026-11-29-current-closure-after-ba7ae4a.md` §§3–5 for formalization instructions. Verify and integrate the actual canonical Lean constructions before marking any matrix row complete.
