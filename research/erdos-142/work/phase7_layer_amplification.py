"""Check the tag cap and its consequences for the 21- and 15-square samples."""
from fractions import Fraction
from itertools import product


def main():
    tags = tuple(product(range(3), repeat=2))
    directions = ((1, 0), (0, 1), (1, 1), (1, 2))
    lines = {sum(1 << tags.index(((x + k * a) % 3, (y + k * b) % 3))
                 for k in range(3))
             for x, y in tags for a, b in directions}
    assert len(lines) == 12 and all(line.bit_count() == 3 for line in lines)
    cap = max(s.bit_count() for s in range(1 << len(tags))
              if all((s & line) != line for line in lines))
    assert cap == 4
    for side, maximum, mixed_bound in ((7, 19, 56), (5, 10, 29)):
        assert mixed_bound < 3 * maximum
        occupied = cap * maximum + (9 - cap) * (maximum - 1)
        bound = Fraction(occupied, (3 * side) ** 2)
        print(f"At most {cap} full layers: side {3 * side}, {occupied} sites, area <= {bound}")
        if side == 7:
            assert bound == Fraction(166, 441)
            assert Fraction(19, 49) - bound == Fraction(5, 441)
            assert Fraction(8, 21) - bound == Fraction(2, 441)
            assert bound - Fraction(7, 24) == Fraction(299, 3528)
        else:
            assert bound == Fraction(17, 45)


if __name__ == "__main__":
    main()
