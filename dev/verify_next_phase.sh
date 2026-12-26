#!/usr/bin/env bash
# Everything: the library behind the results, the frozen earlier library, the planner's catalogue and the Python tests.
# The finite 2,401-pair native certificate is optional; pass --pair to check it.
set -euo pipefail

cd "$(dirname "$0")/.."
lake exe cache get
lake build Shufflemath Earlier

if [[ "${1:-}" == "--pair" ]]; then
  lake build Earlier.BernoulliLaplace
  lake env lean dev/BernoulliLaplacePairOptimality.lean
elif [[ "${1:-}" != "" ]]; then
  echo "Usage: $0 [--pair]" >&2
  exit 2
fi

# The planner's proved plans must be the ones in Lean.
lake env lean --run dev/human_shuffle_planner/export_catalogue.lean | diff -q - experiments/human_shuffle/catalogue.tsv || {
  echo "verify_next_phase: catalogue.tsv is not what Lean writes; see export_catalogue.lean" >&2; exit 1; }

# Run the test files in parallel: one process per file (guide 3 §1.4: the
# 53 files take 818 s summed sequentially; parallel, wall time is the
# slowest single file).  Fail if any file fails.  Keep every test.
# PYTHONPATH must carry the repo root: `python3 tests/foo.py` puts tests/
# (not the repo root) on sys.path, and a few test files import experiments.*
# relying on the cwd being importable (as `python3 -m unittest discover`
# from the repo root makes it).  Most files self-insert the repo root; these
# do not.
VERIFY_TEST_LOGDIR=$(mktemp -d)
export VERIFY_TEST_LOGDIR
export PYTHONPATH="$(pwd)${PYTHONPATH:+:$PYTHONPATH}"
run_one_test_file() {
  local f="$1"
  local name log
  name=$(basename "$f" .py)
  log="$VERIFY_TEST_LOGDIR/$name.log"
  if python3 "$f" >"$log" 2>&1; then
    echo "ok   $f  [$(tail -n 1 "$log")]"
  else
    echo "FAIL $f"
    cat "$log"
    return 1
  fi
}
export -f run_one_test_file
if ! find tests -maxdepth 1 -name 'test_*.py' | sort |
     xargs -P 8 -n 1 -I{} bash -c 'run_one_test_file "$@"' _ {}; then
  echo "verify_next_phase: parallel test run FAILED (see output above)" >&2
  rm -rf "$VERIFY_TEST_LOGDIR"
  exit 1
fi
rm -rf "$VERIFY_TEST_LOGDIR"
echo "All test files passed (parallel, one process per file)."
