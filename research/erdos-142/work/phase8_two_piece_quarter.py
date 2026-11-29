"""Exact checks for the two-polynomial volume bound and the 3D nested height."""

from fractions import Fraction as F
from itertools import combinations, product


def check_quarter_pairs(dim):
    """In the order-four group, the half-period subgroup is the even vectors."""
    bits = tuple(product(range(2), repeat=dim))
    for direction in bits[1:]:
        delta = tuple(2 * value for value in direction)
        # Translation and independent coordinate relabeling reduce the base to zero.
        for lift in bits:
            first = tuple(2 * value for value in lift)
            second = tuple((x + v) % 4 for x, v in zip(first, delta))
            candidates = [
                tuple(b + 2 * tag for b, tag in zip(direction, tags))
                for tags in bits
            ]
            for middle in candidates:
                assert all((x + z - 2*y) % 4 == 0
                           for x, y, z in zip(first, middle, second))
                partner = tuple((y + v) % 4 for y, v in zip(middle, delta))
                assert all((y + w - 2*x) % 4 == 0
                           for x, y, w in zip(first, middle, partner))


def finite_example():
    """Coordinates are (4*i+1)/16. Heights and costs are scaled by 256."""
    sites = {
        (0, 2): (2, 3), (0, 3): (0, 1), (1, 0): (0, 1),
        (1, 1): (0, 1), (2, 0): (2, 3), (2, 1): (0, 1),
    }
    selected = {(i, j, k) for (i, j), levels in sites.items() for k in levels}

    def height(point):
        x, y, z = (4*t + 1 for t in point)
        return 20*(x+y+z)**2 + 12*(x+y)**2 + 10*(x % 8)**2

    count = strict = torsion = 0
    for first in selected:
        for middle in selected:
            last = tuple((2*y - x) % 4 for x, y in zip(first, middle))
            if last not in selected:
                continue
            cost = 16 * sum((x-z)**2 for x, z in zip(first, last))
            assert height(first) + height(last) - 2*height(middle) >= cost
            count += 1
            strict += first != last
            torsion += first == last and first != middle
    assert len(selected) == 12 and F(len(selected), 4**3) == F(3, 16)
    return len(selected), count, strict, torsion


def check_levels():
    levels = {(i+j, i+j+k) for i, j, k in product(range(2), repeat=3)}
    ordered = sorted(levels)
    assert len(ordered) == 6
    for left, right in combinations(ordered, 2):
        assert all(a <= b for a, b in zip(left, right)) and left != right


def check_piece_counts():
    for pieces, expected in ((2, F(3, 2)), (3, F(9, 4))):
        # t >= b+1 can only give a larger bound than t=b in these cases.
        bounds = [F(t+1, 2) + F(pieces*(pieces-1), 4*t)
                  for t in range(1, pieces+1)]
        assert min(bounds) == expected
        for occupied in range(pieces+1):
            for t in range(1, pieces+1):
                assert 2*t*occupied <= occupied*(occupied-1) + t*(t+1)


if __name__ == "__main__":
    for dimension in range(2, 6):
        check_quarter_pairs(dimension)
    check_levels()
    check_piece_counts()
    print("3D finite witness (sites, ordered rows, distinct endpoints, torsion):",
          finite_example())
    # Relative to the half cube, the respective targets rise by these powers.
    assert F(7, 6)**2 < F(3, 2) < F(7, 6)**3
    assert F(7, 6)**5 < F(3, 2)**2 < F(7, 6)**6
    assert F(7, 48)**2 < F(7, 24)**3 < F(49, 288)**2 < F(3, 16)**2
    print("Iteration first exceeds ceiling in dimension 4; record target in 6.")
