"""Exact two-sided trim threshold at fixed A=3456, plus a calibration at A=864.

Default replay uses standard Python 3. --generate also requires z3-solver.
"""
import argparse
import json
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from phase8_calibration_correction import fixed_tile
from phase8_height_calibration import tile_area
from phase8_quadratic_transfer import dot, generate_branch, verify_branch


LOW, HIGH = F(1, 26), F(1, 25)
SPECIAL = {((1, 1, 2), (-1, 1)): (1, 13, 18, 24),
           ((1, 2, 2), (0, 0)): (1, 8, 19, 25)}
CERTIFICATE = Path(__file__).with_name('phase8_exact_trim.json')


def residual(t):
    return 1730 * t**2 + t - F(11, 4)


def check_special(t, key, interior):
    tile = fixed_tile(F(1, 12), t)
    cells, carry = key
    rows = tile.constraints(cells, carry)
    p = [F(3, 4) - t / 2, F(1, 2), F(1, 4) + t / 2, F(1)]
    weights = [3456 * t - 1, 3460 * t + 4, 3460 * t + 1, 2 + 4 * t]
    bound_rows = [rows[i] for i in SPECIAL[key]]
    assert all(dot(a, p) >= b for a, b in rows)
    assert all(dot(a, interior) > b for a, b in rows)
    assert all(dot(a, p) == b for a, b in bound_rows)
    assert min(weights) > 0
    objective, gradient = tile.value_gradient(cells, carry, p)
    assert objective == residual(t)
    assert gradient == [sum(w * a[j] for w, (a, _) in zip(weights, bound_rows))
                        for j in range(4)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate', action='store_true')
    args = parser.parse_args()
    assert __debug__, 'Run with assertions enabled.'
    data = {} if args.generate else json.loads(CERTIFICATE.read_text(encoding='utf-8'))
    for eps, trim, name in [(F(1, 12), LOW, 'threshold'), (F(1, 6), F(1, 13), 'second_height')]:
        tile = fixed_tile(eps, trim)
        if args.generate:
            data[name] = []
        counts = Counter()
        for index, (cells, carry) in enumerate(tile.branches()):
            key = (cells, carry)
            special = name == 'threshold' and key in SPECIAL
            if args.generate:
                if special:
                    high_tile = fixed_tile(eps, HIGH)
                    entry = {'strict_point_at_high': generate_branch(high_tile, cells, carry)['interior']}
                else:
                    entry = generate_branch(tile, cells, carry)
                data[name].append(entry)
            entry = data[name][index]
            if special:
                p = list(map(F, entry['strict_point_at_high']))
                for t in (LOW, (LOW + HIGH) / 2, HIGH):
                    check_special(t, key, p)
                counts['symbolic'] += 1
            else:
                counts[verify_branch(tile, cells, carry, entry)] += 1
        assert len(data[name]) == sum(counts.values()) == 162
        print(eps, trim, dict(sorted(counts.items())))
    assert residual(LOW) < 0 < residual(HIGH)
    assert 1 + 1730 * 11 == 19031
    assert tile_area(HIGH) == F(4043, 15000)
    assert tile_area(F(1, 13)) == F(1019, 4056)
    if args.generate:
        CERTIFICATE.write_text(json.dumps(data, separators=(',', ':')) + '\n', encoding='utf-8')
    print('critical root (sqrt(19031)-1)/3460 is between', LOW, 'and', HIGH)


if __name__ == '__main__':
    main()
