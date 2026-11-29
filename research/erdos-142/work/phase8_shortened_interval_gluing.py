"""Exact sumset-hole and volume verification for shortened vertical intervals."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

from torus_polygons import add, area, rect, scale, source_regions, subtract


def sumset_holes(pieces):
    holes = [rect()]
    for left, right in combinations_with_replacement(pieces, 2):
        sums = add(left, right)
        for i,j in product(range(2), repeat=2):
            obstacle = scale(sums, 1, (-i,-j))
            holes = [h for region in holes for h in subtract(region, obstacle)]
    return holes


def check_trim():
    tile = source_regions(eps=F(1,60))
    holes = sumset_holes(tile)
    assert sum(map(area,tile)) == F(4063,14400)
    assert sorted(map(area,holes)) == [F(1,14400),F(37,14400)]
    assert all(F(5,6) <= v <= 1 for poly in holes for p in poly for v in p)
    added = sum(map(area,holes))/6
    total = sum(map(area,tile))/2+added
    assert (added,total) == (F(19,43200),F(12227,86400))
    assert total < F(7,48)
    print('Trim 1/60:', 'wide footprint',sum(map(area,tile)),
          'sumset hole',sum(map(area,holes)), 'added volume',added, 'total',total)
    assert not sumset_holes(source_regions(eps=F(0)))
    print('Limiting trim 0: no positive-area sumset hole.')


def check_stripes():
    radius = F(1,12)
    # The horizontal correction needed on the cross-strip row is affine in
    # the difference of local endpoint coordinates, of magnitude < 2r.
    max_extra = max((d-F(1,3))**2-d*d for d in (-2*radius,2*radius))
    assert max_extra == F(2,9)
    stripe_area = 2*radius*F(1,2)
    assert stripe_area*(F(1,2)+2*F(1,6)) == F(5,72)
    print('Three-strip example:', 'cross-strip correction',max_extra, 'volume',F(5,72))


if __name__ == '__main__':
    assert __debug__, 'Run with assertions enabled.'
    check_trim()
    check_stripes()
