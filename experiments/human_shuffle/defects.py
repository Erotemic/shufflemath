"""Per-operation defect model: envelopes, retries, robust bounds (H5).

Model (scaffold §G): each riffle pass independently *degenerates to the
identity* with probability ``delta`` (a declared, per-operation defect
rate), and otherwise applies the ordinary forward GSR.  Uniform remains
stationary under every such kernel, so no defect can increase TV above
the ideal-model bound for the same pass sequence — but it slows mixing.

Two-card identity-failure control (the reference control, exact):
``TV_r = 1/2 * ((1+delta)/2)^r``; at ``delta = 1/5, r = 3`` this is
``27/250`` (vs nominal ``1/16`` ideal), and target ``eps = 1/10`` needs
4 passes vs 3.  ``delta = 0`` must reduce exactly to the ideal formula.

The general single-operation envelope is ``eta = delta + (1-delta)*beta``
(conditional on the operation's post-defect behavior ``beta``), composed
through the Dobrushin-type recurrence ``e_{t+1} <= kappa*e_t + eta_t``.
Retry economics: a pass that succeeds with probability ``p`` needs
``1/p`` expected attempts.

All arithmetic is exact rational.  Defect parameters are INPUTS (profile
or measurement-backed); nothing here fabricates a rate.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import List, Optional, Sequence


def two_card_defective_tv(delta: Fraction, r: int) -> Fraction:
    """Exact TV to uniform after ``r`` identity-failure-prone 2-card passes.

    Derivation: each non-degenerate pass swaps with probability
    ``(1-delta)/4``; the ``r``-fold composition has swap probability
    ``(1 - (1 - 2q)^r)/2`` with ``q = (1-delta)/4``, so
    ``TV = (1 - 2q)^r / 2 = ((1+delta)/2)^r / 2``.
    """
    if delta < 0 or delta > 1:
        raise ValueError("delta must be in [0, 1]")
    if r < 0:
        raise ValueError("r must be >= 0")
    return Fraction(1, 2) * ((1 + delta) / 2) ** r


def two_card_min_passes(delta: Fraction, eps: Fraction) -> int:
    """Smallest ``r`` with ``two_card_defective_tv(delta, r) <= eps``."""
    if eps <= 0 or eps > 1:
        raise ValueError("eps must be in (0, 1]")
    r = 0
    while two_card_defective_tv(delta, r) > eps:
        r += 1
        if r > 10 ** 6:
            raise OverflowError("no pass count meets the threshold")
    return r


def envelope_eta(delta: Fraction, beta: Fraction) -> Fraction:
    """Conditional one-pass envelope ``eta = delta + (1-delta)*beta``.

    ``beta`` is the declared bound on the distance-to-beat given the
    operation does NOT degenerate; ``delta`` charges the degenerate
    branch in full.
    """
    return delta + (1 - delta) * beta


def dobrushin_recurrence(e0: Fraction,
                         kappas: Sequence[Fraction],
                         etas: Sequence[Fraction]) -> List[Fraction]:
    """Exact iterate ``e_{t+1} = kappa_t * e_t + eta_t`` (upper envelope).

    Returns ``[e_0, e_1, ...]``; callers compare against their declared
    threshold.  Contraction needs ``kappa_t < 1``; the recurrence is an
    UPPER bound on the true distance only when each ``(kappa_t, eta_t)``
    pair is itself a validated envelope for its step.
    """
    if len(kappas) != len(etas):
        raise ValueError("kappas and etas must have equal length")
    out = [e0]
    e = e0
    for kappa, eta in zip(kappas, etas):
        e = kappa * e + eta
        out.append(e)
    return out


def retry_expected_attempts(p_success: Fraction) -> Fraction:
    """Expected attempts until one success: ``1/p`` (exact)."""
    if not (0 < p_success <= 1):
        raise ValueError("p_success must be in (0, 1]")
    return Fraction(1) / p_success


@dataclass(frozen=True)
class DefectSpec:
    """Declared per-operation defect rates (inputs; never fabricated).

    ``riffle_identity_failure``: probability a riffle pass degenerates to
    identity.  ``provenance`` says where the rate came from
    (synthetic/estimate/measured); a measured rate must cite the timing
    store derivation in its notes.
    """

    riffle_identity_failure: Fraction
    provenance: str
    notes: str = ""

    def __post_init__(self):
        d = self.riffle_identity_failure
        if not (0 <= d <= 1):
            raise ValueError("riffle_identity_failure must be in [0, 1]")
        if self.provenance not in ("synthetic", "estimate", "measured"):
            raise ValueError(f"bad provenance {self.provenance!r}")

    @property
    def is_ideal(self) -> bool:
        """The defect=0 reduction: exactly the ideal model."""
        return self.riffle_identity_failure == 0