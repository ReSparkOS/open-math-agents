"""Exact translated-section certificate for the empty EHPS diagonal band.

Run beside phase3_patch_single.py: python phase3_steps_empty_band.py 12 24 36
The largest tested section uses two temporarily allocated q^4-sized arrays.
"""

from argparse import ArgumentParser
from fractions import Fraction

import numpy as np

from phase3_patch_single import Section, SAMPLES, membership


def check(q):
    if q % 12:
        raise ValueError("q must be divisible by twelve")
    model = Section(q)
    den = 6 * q
    possible = []
    totals = [0, 0]
    for k, (dx, dy) in enumerate(SAMPLES):
        x, y = 6 * model.x + dx, 6 * model.y + dy
        c = (x + y) % den
        empty_band = (12*c > 5*den) & (3*c < 2*den)
        vertical = (2*x > den) & (12*x < 11*den)
        horizontal = (6*y > den) & (12*y < 5*den)
        candidates = empty_band & ~vertical & ~horizontal
        base = membership(x, y, den)
        assert model.feasible(base)
        assert not np.any(base & empty_band)
        totals[0] += int(np.count_nonzero(empty_band))
        totals[1] += int(np.count_nonzero(candidates))
        for i in np.flatnonzero(candidates):
            base[i] = True
            if model.feasible(base):
                possible.append((int(model.x[i]), int(model.y[i]), k))
            base[i] = False
    expected = [(q//2 - 1, q//6 - 1, k) for k in (2, 3)]
    assert totals[0] == q*q
    assert possible == expected, (q, possible, expected)
    print(f"q={q} band={totals[0]} after_axis={totals[1]} "
          f"survivors={possible} area={Fraction(len(possible), 4*q*q)}",
          flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("orders", type=int, nargs="+")
    for order in parser.parse_args().orders:
        check(order)
