#!/usr/bin/env bash
# Targeted verification of the next-phase source overlay.
# The finite 2,401-pair native certificate is optional; pass --pair to check it.
set -euo pipefail

cd "$(dirname "$0")/.."
lake exe cache get
lake build \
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
  Shufflemath.FiniteDeck.DirectBaseline \
  Shufflemath.FiniteDeck.Redistribution \
  Shufflemath.FiniteDeck.ExactTV \
  Shufflemath.FiniteDeck.LabelFiberCount \
  Shufflemath.FiniteDeck.EulerianBridge \
  Shufflemath.FiniteDeck.Optimizer \
  Shufflemath.FiniteDeck.PreResetProjection \
  Shufflemath.FiniteDeck.BiasedRankLaw \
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
  Shufflemath.BernoulliLaplaceSpectrum

if [[ "${1:-}" == "--pair" ]]; then
  lake build Shufflemath.BernoulliLaplace
  lake env lean dev/BernoulliLaplacePairOptimality.lean
elif [[ "${1:-}" != "" ]]; then
  echo "Usage: $0 [--pair]" >&2
  exit 2
fi

python3 -m unittest discover -s tests -v
