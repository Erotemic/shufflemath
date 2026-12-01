# December 1 correction and closure hints

The operator wants run-to-done work without routine scope/proof questions.
The current pause is a conflation of full rank TV and projected prefix TV.
Read the standing policy and the recovery guide before doing more proof work.
This package also includes the previous November 30 capstone guide and checker
because the supplied December 1 snapshot did not contain them.

At the repository root:

```
python dev/inkling-hints/2026-12-01-recovery/install_policy.py
python dev/inkling-hints/2026-12-01-recovery/check_recovery.py
python dev/inkling-hints/2026-11-30-capstone/check_capstone_bridges.py
```

The installer only adds two references under the Active roadmap heading in
AGENTS.md. It is idempotent and fails if a safe insertion is not available.
No production Lean code or harness state is changed. The proof sketches are
not compiler-verified. The exact tests are independent finite checks, not
formal proof substitutes. Reconcile everything against live HEAD.
