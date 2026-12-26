#!/usr/bin/env bash
# Targeted verification of the next-phase source overlay.
# The finite 2,401-pair native certificate is optional; pass --pair to check it.
set -euo pipefail

cd "$(dirname "$0")/.."
lake exe cache get
lake build Shufflemath \
  Shufflemath.FiberLifting \
  Shufflemath.KernelReset \
  Shufflemath.BernoulliLaplaceSemantic \
  Shufflemath.GSR \
  Shufflemath.ProtocolCertificate \
  Shufflemath.OracleRefinement \
  Shufflemath.PhysicalRefinement \
  Shufflemath.CommanderPermutation \
  Shufflemath.CommanderFiberWitness \
  Shufflemath.CommanderFiberCount \
  Shufflemath.CommanderFiberMembership \
  Shufflemath.CommanderMembershipKernels \
  Shufflemath.CommanderPhysicalExchange \
  Shufflemath.FiberDisintegration \
  Shufflemath.PhysicalExchangeReduction \
  Shufflemath.CommanderFullDeckDisintegration \
  Shufflemath.ExchangeOverlap \
  Shufflemath.FinsetCombinatorics \
  Shufflemath.CommanderMembershipOrbits \
  Shufflemath.CommanderMembershipExchange \
  Shufflemath.CommanderA3Count \
  Shufflemath.CommanderA3Kernel \
  Shufflemath.CommanderA3UniformPushforward \
  Shufflemath.CommanderA3ExchangePushforward \
  Shufflemath.CommanderA3Mass \
  Shufflemath.CommanderA3KernelLaw \
  Shufflemath.CommanderA3ExchangeCard \
  Shufflemath.CommanderCostedCertificate \
  Shufflemath.TelescopeF5 \
  Shufflemath.CommanderMarkedRightCount \
  Shufflemath.CommanderLocalGSR \
  Shufflemath.CommanderDeckGSR \
  Shufflemath.Gate6BadLabels \
  Shufflemath.Gate6F \
  Shufflemath.Gate6Crux \
  Shufflemath.GSRDeckRound \
  Shufflemath.GSRGate6Telescope \
  Shufflemath.GSRSegMembership \
  Shufflemath.GSRSegFiber \
  Shufflemath.GSRSegHeadline \
  Shufflemath.FiniteDeck.Gate6TieRank \
  Shufflemath.FiniteDeck.RelabelInvariance \
  Shufflemath.FiniteDeck.A3KernelLaw \
  Shufflemath.FiniteDeck.BLDisintegration \
  Shufflemath.FiniteDeck.PositionAction \
  Shufflemath.FiniteDeck.ActionConvolution \
  Shufflemath.FiniteDeck.Piles \
  Shufflemath.FiniteDeck.Histograms \
  Shufflemath.FiniteDeck.HistogramFiber \
  Shufflemath.FiniteDeck.HistogramKernel \
  Shufflemath.FiniteDeck.PileEquiv \
  Shufflemath.FiniteDeck.MultiPileFiber \
  Shufflemath.FiniteDeck.MultiPileOrbit \
  Shufflemath.FiniteDeck.MultiPileExchange \
  Shufflemath.FiniteDeck.A1Witness \
  Shufflemath.K1Wall \
  Shufflemath.Gate6K1Capstone \
  Shufflemath.Gate6K1Bridges \
  Shufflemath.FiniteDeck.Partition \
  Shufflemath.FiniteDeck.Gate6ThreeRound \
  Shufflemath.FiniteDeck.Gate6Deterministic \
  Shufflemath.FiniteDeck.Gate6Row \
  Shufflemath.FiniteDeck.Gate6Corrected \
  Shufflemath.FiniteDeck.ChangingPiles \
  Shufflemath.FiniteDeck.DealDraw \
  Shufflemath.FiniteDeck.DealBatch \
  Shufflemath.FiniteDeck.TwoPositionLaw \
  Shufflemath.FiniteDeck.UniformTransport \
  Shufflemath.FiniteDeck.TransferSlot \
  Shufflemath.FiniteDeck.TransferBridge \
  Shufflemath.FiniteDeck.TransferUniformLaw \
  Shufflemath.FiniteDeck.HandSecrecy \
  Shufflemath.FiniteDeck.JointHand \
  Shufflemath.IndexedRun \
  Shufflemath.IndexedRunPerturbation \
  Shufflemath.FiniteDeck.IndexedTransfer \
  Shufflemath.FiniteDeck.PositionTupleLaw \
  Shufflemath.FiniteDeck.TerminalReset \
  Shufflemath.FiniteDeck.TerminalResetLower \
  Shufflemath.FiniteDeck.GeneralSchedule \
  Shufflemath.FiniteDeck.BinaryStableSort \
  Shufflemath.FiniteDeck.FixedPairExchange \
  Shufflemath.FiniteDeck.FixedPairQuotient \
  Shufflemath.FiniteDeck.ProfileCount \
  Shufflemath.FiniteDeck.ProductOfBinomial \
  Shufflemath.FiniteDeck.HistogramQuotient \
  Shufflemath.FiniteDeck.AllocationProjection \
  Shufflemath.FiniteDeck.HistogramCounts \
  Shufflemath.FiniteDeck.ThreePileExample \
  Shufflemath.FiniteDeck.FeasibleTable \
  Shufflemath.FiniteDeck.TwoPileHist \
  Shufflemath.FiniteDeck.MultivariateVandermonde \
  Shufflemath.FiniteDeck.CostCertificate \
  Shufflemath.FiniteDeck.DeterministicFixedCut \
  Shufflemath.FiniteDeck.DeterministicCutCertificate \
  Shufflemath.FiniteDeck.MixingBound \
  Shufflemath.FiniteDeck.MixedOptimizer \
  Shufflemath.FiniteDeck.MixedChain \
  Shufflemath.FiniteDeck.MixedChainBridge \
  Shufflemath.FiniteDeck.MixedPhysical \
  Shufflemath.FiniteDeck.MixedPrefixBridge \
  Shufflemath.FiniteDeck.MixedAllStart \
  Shufflemath.FiniteDeck.MixedSelection \
  Shufflemath.FiniteDeck.ExchangeFiber \
  Shufflemath.FiniteDeck.RiffleSchedule \
  Shufflemath.FiniteDeck.PerCardSupportBound \
  Shufflemath.FiniteDeck.DirectBaseline \
  Shufflemath.FiniteDeck.Redistribution \
  Shufflemath.FiniteDeck.ExactTV \
  Shufflemath.FiniteDeck.LabelFiberCount \
  Shufflemath.FiniteDeck.EulerianBridge \
  Shufflemath.FiniteDeck.Optimizer \
  Shufflemath.FiniteDeck.PreResetProjection \
  Shufflemath.FiniteDeck.BiasedRankLaw \
  Shufflemath.FiniteDeck.BiasedHistories \
  Shufflemath.FiniteDeck.BoundaryBlock \
  Shufflemath.FiniteDeck.ConditionalTV \
  Shufflemath.FiniteDeck.BoundaryExpectation \
  Shufflemath.FiniteDeck.PrefixExpectation \
  Shufflemath.FiniteDeck.DestAllocComposition \
  Shufflemath.FiniteDeck.ProjectedBound \
  Shufflemath.FiniteDeck.TwoPileComposition \
  Shufflemath.FiniteDeck.RandomCutMixture \
  Shufflemath.FiniteDeck.FiberResetKernel \
  Shufflemath.FiniteDeck.IdealResetBridge \
  Shufflemath.FiniteDeck.IdealResetCut \
  Shufflemath.FiniteDeck.TieRankEquiv \
  Shufflemath.FiniteDeck.RandomCutSchedule \
  Shufflemath.FiniteDeck.RandomCutBridge \
  Shufflemath.FiniteDeck.CommanderBridge \
  Shufflemath.FiniteDeck.MultiPhaseTelescope \
  Shufflemath.FiniteDeck.MultiRoundCertificate \
  Shufflemath.FiniteDeck.PositionSwapCommute \
  Shufflemath.FiniteDeck.ToySchedule \
  Shufflemath.FiniteDeck.LocalEmbed \
  Shufflemath.FiniteDeck.EmbedRowBound \
  Shufflemath.FiniteDeck.PileTelescope \
  Shufflemath.FiniteDeck.PlancherelTrace \
  Shufflemath.FiniteDeck.PlancherelSymmetry \
  Shufflemath.FiniteDeck.PlancherelRelabel \
  Shufflemath.FiniteDeck.PlancherelRouting \
  Shufflemath.FiniteDeck.TwoPileExchange \
  Shufflemath.FiniteDeck.TwoPileExchangeBridge \
  Shufflemath.FiniteDeck.TwoPileFamily \
  Shufflemath.FiniteDeck.TwoPileIdealLeg \
  Shufflemath.FiniteDeck.PhysicalProtocol \
  Shufflemath.FiniteDeck.TerminalCertificate \
  Shufflemath.FiniteDeck.SixCardWitness \
  Shufflemath.FiniteDeck.PhysicalBiasedBridge \
  Shufflemath.FiniteDeck.PhysicalFixedPair \
  Shufflemath.FiniteDeck.ArbitraryPileLift \
  Shufflemath.FiniteDeck.ExecutableProfile \
  Shufflemath.FiniteDeck.HistogramProtocol \
  Shufflemath.FiniteDeck.WitnessSixCard \
  Shufflemath.FiniteDeck.WitnessSelection \
  Shufflemath.FiniteDeck.GeneralOptimizer \
  Shufflemath.FiniteDeck.GeneralSearch \
  Shufflemath.FiniteDeck.BalancedPeriodic \
  Shufflemath.FiniteDeck.PositiveMinorization \
  Shufflemath.FiniteDeck.RobustControl \
  Shufflemath.FiniteDeck.HeterogeneousSchedule \
  Shufflemath.FiniteDeck.SignedPairSpectrum \
  Shufflemath.FiniteDeck.SignedPairEigenfunction \
  Shufflemath.FiniteDeck.ProjectedModes \
  Shufflemath.FiniteDeck.BLTauCeti \
  Shufflemath.FiniteDeck.BLRadius \
  Shufflemath.FiniteDeck.BLTVBounds \
  Shufflemath.FiniteDeck.ImperfectMixture \
  Shufflemath.FiniteDeck.IdealListIdentity \
  Shufflemath.FiniteDeck.CorrelatedCutFirst \
  Shufflemath.BernoulliLaplaceSpectrum

if [[ "${1:-}" == "--pair" ]]; then
  lake build Shufflemath.BernoulliLaplace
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
