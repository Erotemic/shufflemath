# Capstone support after 431c46b

Read `docs/planning/proof-strategies/2026-11-30-capstone-after-431c46b.md` first.
The earlier boundary-block proof has landed. This supplement gives an exact
mass-preserving tie-rank equivalence, a direct card-owner proof, a generic
fiber-reset construction, and the physical capstone and mixing square recipes.

Run `python dev/inkling-hints/2026-11-30-capstone/check_capstone_bridges.py`.
The script independently checks the constructions on small decks using exact
rational arithmetic, arbitrary three-pile partitions, and nonidentity starts.
It is a regression check, not a replacement for Lean proofs. No production
source or goal harness state is modified by this package.
