"""Exact fixed-height lower benchmarks. Run with Python 3, with assertions enabled.

The default replays the checked continuum certificate using only the standard
library. Pass --generate to reproduce its multipliers with z3-solver installed.
"""
import argparse
import json
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from phase8_height_calibration import tile_area
from phase8_quadratic_transfer import Tile, ehps, generate_branch, verify_branch


CERTIFICATE = Path(__file__).with_name('phase8_qp_fixed12_trim18.json')


def fixed_tile(eps, trim):
    data = ehps(trim)
    a = 24 / eps**2
    data['Q'] = [[a + 6, a], [a, a]]
    return Tile(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate', action='store_true')
    args = parser.parse_args()
    assert __debug__, 'Run with assertions enabled.'
    for eps, old, new in [(F(1, 6), F(31, 144), F(1, 4)),
                          (F(1, 12), F(143, 576), F(113, 432))]:
        trim = 2 * eps / 3
        a = 24 / eps**2
        assert a * trim**2 / 2 == F(16, 3) > 5
        assert a > 4
        assert tile_area(eps) == old
        assert max(F(1, 4), tile_area(trim)) == new
        print('epsilon, original polygon, certified lower bound:', eps, old, new)

    tile = fixed_tile(F(1, 12), F(1, 18))
    branches = list(tile.branches())
    if args.generate:
        rows = [generate_branch(tile, cells, carry) for cells, carry in branches]
    else:
        rows = json.loads(CERTIFICATE.read_text(encoding='utf-8'))
    assert len(rows) == len(branches) == 162
    counts = Counter()
    for (cells, carry), row in zip(branches, rows):
        counts[verify_branch(tile, cells, carry, row)] += 1
    if args.generate:
        CERTIFICATE.write_text(json.dumps(rows, separators=(',', ':')) + '\n', encoding='utf-8')
    print('continuum branches at A=3456 and delta=1/18:', dict(sorted(counts.items())))


if __name__ == '__main__':
    main()
