"""Verify the vertical quadratic identities in the two-colour stack lift."""
from fractions import Fraction as F
from itertools import product


HALF = F(1,2)


def height(z):
    return 2*(z % HALF - F(1,4))**2


def check(first, second, middle, deficit):
    assert 0 < first < 1 and 0 < second < 1 and 0 < middle < 1
    assert all(x != HALF for x in (first, second, middle))
    assert (first+second-2*middle).denominator == 1
    actual = (first-second)**2 - (height(first)+height(second)-2*height(middle))
    assert actual == deficit


def main():
    # On each specified branch the residual of the claimed identity is a
    # polynomial of degree at most two in each of u,v. Three values of each
    # variable determine that polynomial identically by two applications of
    # the univariate root bound.
    low = (F(1,32), F(2,32), F(3,32))
    high = tuple(HALF - x for x in low)
    count = 0
    for u,v in product(low, repeat=2):
        for endpoint_half, middle_half in product((0,HALF), repeat=2):
            check(endpoint_half+u, endpoint_half+v, middle_half+(u+v)/2, 0)
            count += 1
    for branch, grid in enumerate((low,high)):
        for u,v in product(grid, repeat=2):
            assert (u+v > HALF) == bool(branch)
            folded_middle = (u+v+(HALF if branch == 0 else -HALF))/2
            for middle_half in (0,HALF):
                check(u,HALF+v,middle_half+folded_middle,2*v if branch == 0 else 1-2*u)
                count += 1
    assert count == 72
    print('72 rational evaluations verified the eight vertical branch identities.')


if __name__ == '__main__':
    assert __debug__, 'Run with assertions enabled.'
    main()
