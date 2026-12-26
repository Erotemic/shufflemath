# Literature review and novelty boundary

What we proved, set against these sources, is in [results.md](results.md).

Last empirical-literature update: 2026-11-28. Bibliographic records are in
[`references.bib`](../references.bib); the primary timing-based experimental plan is in
[`experimental_plan.md`](experimental_plan.md). The optional full-permutation
collection and fitting protocol is in [`measurement.md`](measurement.md).

## Deep review and implementation notes (2026-11-28)

- [Attribution audit and formalization crosswalk](related_work/2026-11-28-attribution-and-formalization-crosswalk.md): maps existing Lean theorem families to prior mathematics; especially Diaconis--Simper double-coset enumeration, Simper's contingency-table random-transposition chain, classical lumpability, and existing mechanization.
- [Literature-informed roadmap amendment](planning/roadmaps/2026-11-28-literature-informed-priorities.md): promotes physical deterministic/random-size cuts and exact local GSR probabilities, with exact one-cut TV identities and support lower bounds. Keeps the broader finite-deck campaign.

- [Expanded source-by-source literature record](related_work/2026-11-28-deep-literature-notes.md): precise assumptions, theorem/section pointers, applicability to finite deck optimization, empirical evidence boundaries, and search log. Includes recent multi-urn and cut-distribution work, critical exchange sizes, repeated cards, and mixing-rate optimization.
- [Finite-model implications](related_work/2026-11-28-finite-model-implications.md): worked derivations, candidate protocols, numerical comparisons, finite bounds, and step-by-step implementation priorities. In particular, independently choosing the cross-pile exchange size with hypergeometric weights makes the ideal allocation law exactly uniform in one exchange. A pre-reset, randomized-size contiguous cut, and terminal reset can implement this without manually selecting uniform card subsets. This is an additional action family, not an assumption of the fixed-k result.
- [Timing-first experimental plan](experimental_plan.md) remains the primary plan. The optional permutation-capture study in [measurement.md](measurement.md) is deferred. Existing published finite GSR/biased bounds should be used before commissioning a personal shuffle-quality study.
- `experiments/literature_model_checks.py` reproduces the new exact numerical and small-deck checks; it is not a Lean verification or a human experiment.

## Executive summary

The broad question "how can a human shuffle a deck too large to hold?" is **not novel**. Nestoridi and White study precisely that motivation by splitting a large deck into manageable piles, perfectly randomizing each pile, recombining the piles, applying a deterministic operation such as a cut, and repeating.

Several other ingredients are also established research topics:

- ideal Gilbert--Shannon--Reeds (GSR) riffles and exact finite mixing;
- biased riffles and unequal cuts;
- clumpy/dealer riffles intended to better approximate human shuffling;
- empirical human-shuffle studies, source-word data, and automated
  photograph-based extraction of full card orders;
- Bernoulli--Laplace exchange processes;
- shuffle block dynamics where only a subdeck is randomized;
- optimization and scan-order questions for heterogeneous Markov kernels in general MCMC.

The apparent gap is the **combined finite control problem**:

> A deck is larger than the player's comfortable working set. A local shuffle is itself imperfect and takes finite time. Recombining/repartitioning the deck also has a distinct cost. Choose the finite sequence of local shuffles and cross-working-set operations that minimizes physical cost subject to a quantitative distance-to-uniform target.

A novelty claim should remain narrow until a broader bibliographic search (including theses and casino-industry literature) is complete.

**Research priority (2026-11-28):** the primary new empirical data should be
personal operation durations and working-set feasibility. Use prior GSR,
biased-riffle, and geometric/dealer models as the mixing assumptions;
compare model-specific optimum protocols and robustness where finite bounds
permit. Retrieve existing human-shuffle data before contemplating a new
permutation study. Do not assume that a published model or parameter value
is an independently validated description of a particular person's sleeved
mash shuffles. Missing useful finite guarantees for clumpy models are a
mathematical limitation, not a reason to require a new empirical dataset
before solving the time optimization under the ideal model.

## Closest prior work

### Bayer and Diaconis: GSR riffle shuffles

Dave Bayer and Persi Diaconis, *Trailing the Dovetail Shuffle to its Lair*, Annals of Applied Probability 2(2), 1992, 294--313. DOI: 10.1214/aoap/1177005705.

Canonical source for the GSR model, exact formulas after repeated riffles, and the cutoff scale near `(3/2) log_2 n`.

- Stanford record: https://statistics.stanford.edu/technical-reports/trailing-dovetail-shuffle-its-lair
- DOI: https://doi.org/10.1214/aoap/1177005705

Relevance: this is our first local-shuffle kernel because it is exact, finite,
and compositional. It is not yet a realistic human model. The cutoff is an
asymptotic mixing phenomenon, not a finite threshold for exact uniformity;
"seven shuffles" is not an optimality theorem without a specified tolerance
and cost. Use exact finite probabilities or a rigorous upper bound for a
chosen TV target rather than treating seven as a universal rule.

### Aldous and Diaconis: collision bounds and human neatness

David Aldous and Persi Diaconis, *Shuffling Cards and Stopping Times*,
American Mathematical Monthly 93(5), 1986, 333--348. BibTeX:
`aldous1986stopping`.

- DOI: https://doi.org/10.1080/00029890.1986.11971821
- Author-hosted copy: https://www.stat.berkeley.edu/~aldous/Papers/shuffling.pdf

Section 4, Theorem 5 establishes the binary-label collision bound by a
strong uniform time. For `n` cards and `a = 2^t` labels, the bound is
`1 - product_{i=0}^{n-1}(1-i/a)` when `a >= n`, and 1 when `a < n`.
The simpler `min(1, choose(n,2)/a)` bound in Shufflemath follows by a
union bound. This is established mathematics, not a novel probabilistic
bound of this repository.

Remark (e), p. 345, reports single-card release proportions of about 80%
for professional dealers and 60% for less experienced handlers, versus
50% for the ideal model (away from finite endpoint effects). It also raises
the question whether finer interleaving actually improves mixing. These
are historical observations, not a modern controlled study of training or
sleeved cards, and not direct estimates for our experiments.

### Nestoridi and White: large decks / Bernoulli--Laplace

Evita Nestoridi and Graham White, *Shuffling Large Decks of Cards and the Bernoulli--Laplace Urn Model*, Journal of Theoretical Probability 32(1), 2019, 417--446. DOI: 10.1007/s10959-018-0807-3. Preprint arXiv:1606.01437.

- arXiv: https://arxiv.org/abs/1606.01437
- Journal metadata: https://doi.org/10.1007/s10959-018-0807-3

This is the nearest ancestor of the project. Their motivating procedure is to:

1. split a large deck into manageable piles;
2. shuffle each pile thoroughly;
3. recombine the piles;
4. apply a simple deterministic operation such as a cut;
5. repeat.

The decisive difference is that the local piles are treated as **perfectly shuffled**. That collapses the state to pile membership and makes consecutive perfect local resets with no intervening exchange redundant. Therefore their model cannot express our central tradeoff: "perform another cheap local shuffle or pay for an expensive repartition now?"

### Jonasson and Morris: clumpy/dealer human riffles

Johan Jonasson and Benjamin Morris, *Rapid mixing of dealer shuffles and clumpy shuffles*, Electronic Communications in Probability 20 (2015), paper 20. DOI: 10.1214/ECP.v20-3682.

- DOI: https://doi.org/10.1214/ECP.v20-3682
- Chalmers record: https://research.chalmers.se/en/publication/215159

- Open full text: https://publications.lib.chalmers.se/records/fulltext/215159/local_215159.pdf

They generate a **forward interleaving source word** from a stationary
symmetric two-state Markov chain, cut at the number of zeros in that word,
and interleave the packets in the indicated order. Their parameter `p` is
the probability of staying with the same source: `p > 1/2` is clumpy,
`p < 1/2` is dealer-like, and `p = 1/2` is GSR. For fixed `0 < p < 1` they
establish an `O(log^4 n)` mixing upper bound. The result does not itself
supply a sharp finite-99-card TV certificate or a guarantee uniform over
arbitrarily extreme `p`.

The source-word convention matters: the inverse operation is stable sorting
by that word. Do not generate dependent per-card histories using the
independent-label GSR composition law without a new justification.

Relevance: a strong candidate for the second local-shuffle model after GSR. It directly represents clumping instead of compressing "shuffle quality" into one ad hoc efficiency number.

### Jiang (2026): adhesive riffles

[arXiv:2611.02092](https://arxiv.org/abs/2611.02092), a working manuscript that has not been refereed. It studies one-parameter models of clumpy riffles, among them the
Jonasson--Morris model, with polynomial mixing bounds and lower bounds for each model. It gives no numerical constants, so it does not give us a time for a real deck.

### Biased cuts

Jason Fulman, *The combinatorics of biased riffle shuffles*, 1998; arXiv:math/9712240.

- https://arxiv.org/abs/math/9712240

Sami Assaf, Persi Diaconis, and Kannan Soundararajan, *Riffle shuffles with biased cuts*, DMTCS Proceedings, 2012; arXiv:1112.2650.

- https://arxiv.org/abs/1112.2650
- https://doi.org/10.46298/dmtcs.3053

These show that persistent cut bias is already a mathematically developed problem. We should not claim novelty for "humans do not cut exactly 50/50."

### General cut-size distributions

Mark Sellke, Jialu Shi, and Jiamin Wang, *Universality of Cutoff for Riffle Shuffling*, arXiv:2510.22783 (2025).

- https://arxiv.org/abs/2510.22783

This extends cutoff analysis to broad pile-size distributions and deterministic/random sequences of pile sizes, still under a uniform interleaving model. It makes it especially important to keep **cut imbalance** distinct from **clumping / untouched chunks**.

### Block shuffle dynamics

Evita Nestoridi, Amanda Priestley, and Dominik Schmid, *The S_k Shuffle Block Dynamics*, ALEA 21 (2024), 1547--1566; arXiv:2304.02588.

- https://arxiv.org/abs/2304.02588
- https://doi.org/10.30757/ALEA.v21-58

At each step, a contiguous block of `k` cards is chosen and perfectly uniformly shuffled. This is a close neighbor of a working-set constraint, but it again treats local randomization as an oracle operation and uses a different block-selection protocol.

### Unequal Bernoulli--Laplace urns

Thomas Griffin, Bailey Hall, Jackson Hebner, David Herzog, Denis Selyuzhitsky, Kevin Wong, and John Wright, *Cutoff in the Bernoulli-Laplace Model With Unequal Colors and Urn Sizes*, arXiv:2308.08676.

- https://arxiv.org/abs/2308.08676

This is relevant to the 50/49 Commander split. It treats two unequal urn sizes and exchange of `k` uniformly sampled elements from each urn, including spectral analysis used by our first-mode calculation.

### Book-length overview

Persi Diaconis and Jason Fulman, *The Mathematics of Shuffling Cards*, AMS, 2023.

- https://doi.org/10.1090/mbk/146

This should be treated as a general map of established shuffle models and terminology.

## Empirical studies and measurement precedents

### Cope (2011); Drouillard (2013); Lee, Lewandoski and Refior (2014)

Jieun Lee, Janine Lewandoski, and Kevin Refior, *Exploring the Geometric
Model of Riffle Shuffling*, University of Michigan REU report, August 8,
2014. BibTeX: `lee2014geometric`.

- Full report: https://lsa.umich.edu/content/dam/math-assets/math-document/reu-documents/Lee_Lewandoski_Refior%20REU%202014.pdf
- Earlier reports cited there: Alex Cope (2011), *Collecting data on how a
  riffle shuffle permutes a deck of cards*; Christopher Drouillard (2013),
  *An alternative model for card shuffling*.

The 2014 report, section 3.1, describes Cope's collection of approximately
50 binary interleaving words per person for 45 participants. It fits a
switch-probability parameter `alpha` and reports that the switch-count
goodness-of-fit test did not reject the fitted geometric model for 16/45
participants, compared with 5/45 for GSR. These are the report's outcomes,
not independently validated estimates of the fraction of people who follow
those models.

Relevance: substantial prior human source-word data exist. Before recruiting
participants, try to obtain the original 2011 data, acquisition instructions,
and reuse terms through the authors or Michigan REU archive. The primary
2011/2013 reports and raw data were not located in this search; their entries
in `references.bib` are secondary bibliographic leads.

Methodological caution: the 2014 fit uses the number of switches, not the
full word. With about 50 observations and many possible switch counts, a
naive chi-square reference distribution can be unreliable; the parameter is
also estimated from the data. Reanalyze with a simulation-calibrated or
parametric-bootstrap test that refits the model, and with additional
held-out sequence diagnostics. Do not interpret a non-rejection as a
full-permutation TV guarantee.

### Silverman (2019): repeated human and mechanical riffles

M. P. Silverman, *Progressive Randomization of a Deck of Playing Cards:
Experimental Tests and Statistical Analysis of the Riffle Shuffle*,
Open Journal of Statistics 9(2), 2019, 268--298. BibTeX:
`silverman2019progressive`.

- DOI: https://doi.org/10.4236/ojs.2019.92020
- Full text: https://www.scirp.org/journal/paperinformation?paperid=92119

Section 2 describes 12 sequences of 19 successive shuffles of 52-card decks
and records intermediate card orders for manual and machine experiments.
The analysis compares several tests (runs, ranks, correlations, and rising
sequences); the apparent randomization threshold depends on the test. The
manual rising-sequence mean was closer to the GSR prediction than the
machine result in these experiments.

Relevance: a useful precedent for repeated-shuffle trajectories rather than
only terminal snapshots. The results concern specific apparatus, card
stock, and diagnostics. A test ceasing to reject a null is not a proof
that the permutation law is uniform. Do not transplant the observed
shuffle-count thresholds to other techniques or deck sizes.

### Young (2025): overhead photograph capture using ArUco markers

Elijah Young, *From Order to Chaos: Measuring Randomness Across Card
Shuffling Methodologies*, MIT 2.671 Measurement and Instrumentation course
report, December 7, 2025. BibTeX: `young2025order`.

- Project: https://elijahhyoung.github.io/projects/card-shuffling-randomness.html
- Report: https://elijahhyoung.github.io/assets/projects/card-shuffling/young-final-paper.pdf

Sections 3.1--3.3 describe printed 4x4 ArUco markers on the faces of 52
cards, a 13-column by 4-row photograph layout, OpenCV detection, and
ordered ID export. Ten seven-shuffle trajectories per method (manual
riffle, overhand, machine) yield 210 post-shuffle snapshots, not 210
independent trajectories. Missed detections prompted a new photo.

Relevance: directly supports a cheap, reproducible shuffle--spread--photo
measurement station. A sleeved-deck adaptation with exposed edge markers
and overlap is our proposed engineering variation; it was not validated by
this report. Compare full-grid and overlapping layouts in a pilot.

Metric caution: section 4.3 normalizes empirical per-card position TV by
subtracting a finite-sample lower floor. That diagnostic is not the TV of
permutations. Even perfect positional marginals can coexist with almost
maximal full-deck TV, and attaining the empirical support-size floor does
not establish a uniform population distribution. We should borrow the
apparatus, not interpret its fitted decay rate as a full-deck mixing
certificate. See the precise distinction in [measurement.md](measurement.md).

### Palomares (2025): does finer shuffling improve mixing?

Mateo Palomares, *Comparing the Mixing Rates of Neat Riffle Shuffles*,
University of Michigan REU report, August 2025, mentor Mark Conger.
BibTeX: `palomares2025neat`.

- Report: https://lsa.umich.edu/content/dam/math-assets/reu-su22/2025/REU_Report_Final_Mateo_Palomares.pdf

The report develops techniques for studying the geometric/neatness model.
Small-deck evidence motivates the possibility that a moderate tendency to
alternate can improve mixing relative to GSR; perfect alternation with a
fixed cut and starting hand is deterministic. It does not establish the
best neatness parameter for arbitrary deck sizes.

Relevance: practice may change both the physical cost and the shuffle law.
More dexterity or shorter clumps is not automatically better. We should
compare several fitted model regimes, and collect longitudinal data without
assuming that a trend toward greater neatness is a trend toward lower
full-deck TV.

### Conger: low-tech collection of interleaving words

Mark Conger, *Experiments in Riffle Shuffling*, University of Michigan
experiment instructions (undated). BibTeX: `congerShuffleExperiment`.

- https://websites.umich.edu/~mconger/ShuffleExperiment/

The protocol turns one cut packet face-up and uses the resulting card
orientations to recover source words. It asks for fresh cuts and includes
failed shuffles. It is an alternative when camera capture is impractical.
It changes physical handling and does not preserve full card identities,
so use it as a separate measurement condition, not an interchangeable
replacement for natural sleeved mash shuffles.

### 52Shuffled (2026): prospective crowdsourced dataset

52Shuffled Project, *Scientific Research Protocol*, version 1.0, February
13, 2026, principal investigator S Singh. BibTeX: `shuffled52protocol2026`.

- https://www.52shuffled.com/legal/research-protocol.html

The published plan describes timed human shuffles, video capture and
computer-vision recognition with participant confirmation, and analysis of
repeated participation. This is a **research protocol**, not evidence of
completed results. The page was available in the indexed copy, but direct
retrieval failed; no released dataset was verified. Recheck its availability
and terms before using it as comparison data. Do not repeat its priority
claims without independent evidence.

### Implementation reference: OpenCV marker detection

- OpenCV ArUco dictionaries: https://docs.opencv.org/4.2.0/d9/d6a/group__aruco.html
- Marker generation reference: https://docs.opencv.org/doc/doxygen/html/d5/d0b/classcv_1_1aruco_1_1Dictionary.html

The dictionaries include 100- and 250-ID families, enough for the initial
Commander example or larger working sets. Pin and test a specific OpenCV
version rather than assuming an API from a different release is available.

## Model and evidence distinctions

Write `w` for the **forward** source word of length `n`, and `s(w)` for
its number of adjacent switches. The symmetric geometric model has

```
P_alpha(w) = (1/2) alpha^s(w) (1-alpha)^(n-1-s(w))
p_Jonasson_Morris = 1-alpha
```

with a fair first source, and with cut size derived from the word. The
same model may also be described as inverse stable sorting; a forward
shuffle and its inverse must not be confused in data or code. See
Jonasson--Morris and Lee et al. for the parameter conventions. Conditional
on a fixed observed cut size, the word law must be normalized over words
with that many occurrences of the first source. It is not the same as the
unconditional symmetric Markov model. A separate cut distribution plus a
conditional interleaving model is a useful alternative.

Keep four kinds of statements separate:

- **Mathematical:** finite TV bounds under an explicit shuffle kernel.
- **Empirical:** distributions of observed summaries and fitted model
  parameters with sampling uncertainty.
- **Model validation:** held-out predictive checks; evidence for or against
  the chosen family, not a guarantee that it describes every human shuffle.
- **Optimization:** certified costs relative to a stated operation model;
  practical cost comparisons require measured durations and feasible actions.

In particular, a deterministic cut/resplit is not an independent uniform
subset exchange. It can be compared through an appropriate preceding
local-randomization model, but the terminal-only shuffle guarantee for
uniform subset exchanges cannot be directly assigned to deterministic cuts.

## What appears to remain open / at least not directly treated

The project should avoid a broad "first cost-aware shuffle" claim. Cost-aware kernel selection and scan-order optimization exist in general Markov-chain / MCMC literature.

The narrower problem is:

- finite deck size `N`;
- physical working-set bound `m < N`;
- local shuffle kernel `R_theta` that is not an oracle uniform permutation;
- cross-working-set operations `X_k` that change which cards can interact;
- heterogeneous physical costs `c_R` and `c_X(k)`;
- finite protocol `sigma` selected to minimize total cost;
- quantitative terminal requirement such as total-variation distance at most `epsilon`.

Symbolically,

```
sigma = R^(r0) X_(k1) R^(r1) X_(k2) ... X_(kq) R^(rq)
```

and we seek

```
min_sigma cost(sigma)
subject to distance(delta_start K_sigma, Uniform) <= epsilon.
```

The GSR working-set version is the clean first target. The clumpy-human
version is the more realistic follow-on — and is now substantially landed as a
finite-model companion (task 5.4, `experiments/clumped_sources.py`): the
history-conditional Markov generator, the order-preserving interleaving, the
finite discrepancy bound (TV clumped vs IID), and the conservative
perturbation guarantee (composed TV ≤ source δ) are all computed exactly in
rational arithmetic and tested. The clumped/dealer/correlated model remains
finite-model research (not a compiled Lean theorem); the honest nonlinear-
composition claim that these models describe real human shuffles remains an
empirical, not a mathematical, question.

On the empirical side, the November 2026 search found substantial prior
work on ordinary 52-card riffles and permutation capture. We did not
identify a directly comparable study of **sleeved mash shuffles across
working-pile sizes, longitudinal practice, and operation-specific timing for
multi-pile protocols**. This is a provisional search gap, not a claim that
such research does not exist. A useful first contribution is to connect **measured physical operation
costs** to explicit finite-kernel bounds, with model uncertainty and
approximation assumptions reported separately. New permutation data are
optional; see the [timing-first plan](experimental_plan.md).

## Novelty language to use carefully

Reasonable provisional wording:

> We study shuffling under a physical working-set constraint, where local randomization is achieved by repeated finite-cost riffle shuffles rather than by an oracle uniform shuffle. We assign distinct costs to local shuffles and operations that transfer cards between working sets, and optimize finite protocols for minimum cost at a prescribed distance from uniformity.

Do **not** currently claim:

- first mathematics of shuffling large decks;
- first imperfect-riffle model;
- first empirical study of human riffles or automatic card-order recognition;
- first discovery that the best interleaving neatness may differ from GSR;
- first collision-based bound for repeated ideal riffles;
- first biased-cut model;
- first partial/block-deck shuffle;
- first cost-aware Markov-chain optimization;
- first varying-transfer-size Bernoulli--Laplace process.

## Search gaps still worth checking before publication

- dissertations/theses citing Nestoridi--White;
- casino shuffle-procedure optimization (riffle/strip/riffle and automatic shufflers);
- patents or operations-research work on large-deck manual shuffling;
- control of finite Markov chains with action-dependent costs under a terminal mixing constraint;
- exact finite rather than asymptotic work for block-update permutations;
- the Cope and Drouillard REU reports and raw shuffle-word data; obtain
  permissions and data provenance before attempting a pooled reanalysis;
- references and empirical protocols cited by Aldous--Diaconis and Diaconis's
  1988 monograph;
- sleeved trading-card mash shuffles, practice/fatigue, varying working sizes,
  and measured times for realistic multi-pile operations;
- subsequent work citing Jonasson--Morris and Palomares on neatness and
  quantitative finite mixing, as well as public datasets with complete
  pre/post card orders.
