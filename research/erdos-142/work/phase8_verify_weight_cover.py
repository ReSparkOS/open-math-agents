"""Independent raw-height referee for the twelve-cube coefficient cover.

Usage: python phase8_verify_weight_cover.py [phase8_weight_cover.json]
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import sys


CUBES = {
    (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1),
    (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1),
    (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1),
}


@lru_cache(None)
def sites(q):
    width = q // 4
    return sorted((i*width+a, j*width+b, k*width+c)
                  for i, j, k in CUBES
                  for a, b, c in product(range(width), repeat=3))


@lru_cache(None)
def height(q, site, offset, weights):
    # q² times height, followed by multiplication by the common weight denominator.
    # At a closed cell's right edge use the limit from the interior of that cell.
    i, j, k = site
    u, v, w = offset
    x, y, z = i+u, j+v, k+w
    folded = x if i < q//2 else x-q//2
    a, t, b = weights
    return a*(x+y+z)**2 + t*(x+y)**2 + b*folded**2


def rectangle_weight(r, s):
    return (r.numerator*s.numerator,
            (r.denominator-r.numerator)*s.denominator,
            r.numerator*(s.denominator-s.numerator))


def check_rows(q, rows, weights, upper):
    assert q in (8,12) and len(sites(q)) == 12*(q//4)**3
    assert Fraction(len(sites(q))-len(rows),q**3) <= upper
    seen = set()
    checks = 0
    for row in rows:
        assert len(row) == 3 and all(type(i) is int and 0 <= i < len(sites(q)) for i in row)
        assert len(set(row)) == 3 and seen.isdisjoint(row)
        seen.update(row)
        first, middle, last = [sites(q)[i] for i in row]
        assert all((x+z-2*y)%q == 0 for x,y,z in zip(first,middle,last))
        for weight in weights:
            for o in product((0,1), repeat=3):
                assert (height(q,first,o,weight) + height(q,last,o,weight)
                        <= 2*height(q,middle,o,weight))
                checks += 1
    return checks


def validate(tree, dominant):
    leaves = []
    checks = 0
    def visit(node, x0, y0, depth):
        nonlocal checks
        if isinstance(node, list):
            assert len(node) == 4
            for n, child in enumerate(node):
                visit(child, 2*x0+(n>>1), 2*y0+(n&1), depth+1)
            return
        denominator = 2**depth
        x1 = Fraction(x0, denominator)
        y1 = Fraction(y0, denominator)
        side = Fraction(1, denominator)
        leaves.append((x1,y1,side,node['q']))
        q, rows = node['q'], node['rows']
        weights = [rectangle_weight(r,s) for r,s in product((x1,x1+side),(y1,y1+side))]
        checks += check_rows(q, rows, weights, Fraction(5,32))
    visit(tree,0,0,0)
    assert sum(w*w for x,y,w,q in leaves) == 1
    for x,y,w,q in leaves:
        assert 0 <= x <= x+w <= 1 and 0 <= y <= y+w <= 1
    for (x,y,w,_),(a,b,c,_) in combinations(leaves,2):
        assert x+w <= a or a+c <= x or y+w <= b or b+c <= y
    print('Leaves by grid:', dict(sorted(Counter(q for x,y,w,q in leaves).items())))
    print('General cover:', checks, 'raw inequalities, parameter area 1, volume bound 5/32')
    # If A >= T >= B, use coefficients A-T, T-B, B on the first cone's rays.
    # If A >= B >= T, use coefficients A-B, B-T, T on the second cone's rays.
    cones = (((1,0,0),(1,1,0),(1,1,1)), ((1,0,0),(1,0,1),(1,1,1)))
    assert len(dominant) == len(cones)
    extra = sum(check_rows(8, rows, rays, Fraction(37,256))
                for rows,rays in zip(dominant, cones))
    print('Primary-dominant cones:', extra, 'raw inequalities, volume bound 37/256')


if __name__ == '__main__':
    assert __debug__, 'Run with assertions enabled.'
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('phase8_weight_cover.json')
    data = json.loads(path.read_text(encoding='utf-8-sig'))
    validate(data['cover'],data['dominant'])
