"""Exact lower bounds from positions of three named cards.

The stable-sort recursion acts on a tensor, with one axis per tracked
card. This avoids a matrix on all ordered triples. See the two-swap note.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product

import numpy as np

from dev.human_shuffle_planner.two_swap_floor import (
    UNIT, PairRows, TwoSwapRows, check_seventeen,
)


MASS = 1 << 50


def forward(tensor):
    """Apply one forward GSR transition to all axes, rounding down.

    With z zeros in a processed prefix of length i, a zero at i
    inserts slot i at z, shifting slots z through i-1 up one. A one
    leaves the new slot at the end. Run this construction backwards
    on the probabilities to transport input names to output positions.
    """
    if tensor.ndim == 0 or tensor.dtype != np.int64:
        raise ValueError("need a positive number of axes of int64 masses")
    size = tensor.shape[0]
    if not all(s == size for s in tensor.shape):
        raise ValueError("each axis must use the same pile")
    if np.any(tensor < 0) or np.any(tensor > MASS):
        raise ValueError("each mass must lie between zero and MASS")
    later = [tensor] * (size + 1)
    slots = np.arange(size)
    for i in reversed(range(size)):
        earlier = []
        for z in range(i+1):
            rotate = slots.copy()
            rotate[z:i] += 1
            rotate[i] = z
            # Read masses at the image of each ordered tuple.
            shifted = later[z+1][np.ix_(*([rotate] * tensor.ndim))]
            earlier.append((later[z]+shifted)//2)
        later = earlier
    return later[0]


def _apply(kernel, values):
    """Floor an integer kernel product divided by UNIT without overflow."""
    radix = 1 << 25
    high = kernel @ (values // radix)
    low = kernel @ (values % radix)
    return (high + low // radix) // (UNIT // radix)


class TripleRows:
    """Follow distinct input names through each phase of two fixed swaps."""

    def __init__(self, model):
        self.model = model
        pairs = PairRows(model)
        self.kernels = [k.T for k in pairs.kernels]
        self.mask = pairs.mask

    def _phase(self, mass, batches):
        cuts = (slice(0, self.model.cut), slice(self.model.cut, self.model.n))
        for labels in product((0, 1), repeat=3):
            block = mass[tuple(cuts[i] for i in labels)]
            if not block.any():
                continue
            if labels.count(labels[0]) == 3:
                for _ in range(batches[labels[0]]):
                    block[:] = forward(block)
            else:
                # Bring the two cards in one pile to the first two axes.
                h = int(sum(labels) == 2)
                view = np.moveaxis(block, labels.index(1-h), -1)
                data = view[self.mask[h]]
                for _ in range(batches[h]):
                    data = _apply(self.kernels[h], data)
                single = self.model.piles[1-h][batches[1-h]]
                view[self.mask[h]] = _apply(single, data.T).T

    def row(self, batches, triple):
        """Lower bounds in units of 1/MASS, indexed by final positions."""
        self.model.check(batches)
        n = self.model.n
        if len(triple) != 3 or len(set(triple)) != 3 or min(triple) < 0 or max(triple) >= n:
            raise ValueError("need three different card names")
        mass = np.zeros((n, n, n), dtype=np.int64)
        mass[tuple(triple)] = MASS
        for phase in range(3):
            if phase:
                mass = mass[np.ix_(*([self.model.swap]*3))]
            self._phase(mass, batches[2*phase:2*phase+2])
        return mass

    def witness(self, batches, triple):
        """Use the event where retained mass exceeds the uniform mass."""
        n = self.model.n
        count = n*(n-1)*(n-2)
        row = self.row(batches, triple)
        # Sum first, then multiply as unbounded integers.
        hit = row > MASS // count
        return Fraction(int(row[hit].sum()), MASS) - Fraction(int(hit.sum()), count)


if __name__ == "__main__":
    singles, pairs, remaining = check_seventeen(99)
    print("Remaining after singles, pairs, unions:", singles, pairs, len(remaining), flush=True)
    model = TripleRows(TwoSwapRows(99, 25, 17))
    for batches in remaining:
        bound = model.witness(batches, (0, 49, 98))
        print(batches, bound, flush=True)
        if bound <= Fraction(1, 10):
            raise ArithmeticError("witness did not exclude the schedule")
