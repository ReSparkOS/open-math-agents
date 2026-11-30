"""Exact certificate for a modular progression on the mean-height surface."""
from fractions import Fraction as Q
from itertools import permutations


def jacobian_determinant(rows):
    result = Q(0)
    for p in permutations(range(3)):
        inversions = sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        result += (-1)**inversions * rows[0][p[0]] * rows[1][p[1]] * rows[2][p[2]]
    return result


def run():
    width, height = Q(3, 5), Q(1, 2)
    t = (width**2 + height**2) / 3
    assert t == Q(61, 300)
    wrapped = ((Q(1, 32), Q(1, 4)), (Q(17, 32), Q(1, 4)), (Q(1, 32), Q(1, 4)))
    pattern = [wrapped]
    for i in [342]*5 + [220, 224, 453, 463]:
        a = Q(i, 960)
        row = ((a, Q(1, 8)), (a, Q(1, 4)), (a, Q(3, 8)))
        pattern.extend((row, row[::-1]))
    score = lambda p: sum(z*z for z in p)
    for row in pattern:
        assert all(0 < x < width and 0 < y < height for x, y in row)
        assert all((row[0][j]+row[2][j]-2*row[1][j]).denominator == 1 for j in range(2))
    gaps = [score(x)+score(z)-2*score(y) for x,y,z in pattern]
    assert gaps == [Q(-9, 16)] + [Q(1, 32)]*18
    totals = tuple(sum(score(r[j]) for r in pattern) for j in range(3))
    assert totals == (19*t, )*3 and any(x != z for x,_,z in pattern)
    a = pattern[1][1][0]
    matrix = [[2*a, -2*a, -Q(1, 4)], [2*a, 0, 0], [2*a, 2*a, Q(3, 4)]]
    det = jacobian_determinant(matrix)
    assert det == 2*a*a > 0
    print("rectangle area", width*height, "one-site mean squared height", t)
    print("19-block totals", *totals, "one gap", gaps[0], "18 gaps", gaps[1])
    print("ordinary row submersion determinant", det)


if __name__ == "__main__":
    run()

