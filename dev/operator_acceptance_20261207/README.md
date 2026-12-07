# Operator-owned December 7 continuation gate

Run `python3 dev/operator_acceptance_20261207/check_remaining.py` from the
repository root, or `bash dev/operator_acceptance_20261207/run.sh` for the
combined regression/build/import gate. The Python file is immutable operator
evidence; preserve the preceding two acceptance packs as well. The baseline
was independently executed at 7e0467602c71 (10 methods; 32 failing assertions
and 9 errors counting subtests). It is deliberately red. The literal-deck
oracle uses no production transition or TV formula. The intended supported
one-exchange bound was independently checked against every enumerated row.

The guide includes additional required semantic results not reducible to
these checks. `dev/qwen-hints/2026-12-07/ProjectionDraft.lean` contains proposed
proofs; `ConsumerDraft.lean` contains the intended typed consumers and is
expected not to compile until the production results are exported. Neither
Lean draft has been compiled by the operator. Adapt only elaboration details
and use canonical imports; audit actual proposition types. Preserve the fixed
reference meanings in the drafts. Do not claim completion solely because this
new Python gate, the old gates, or an audit transcript is green.
