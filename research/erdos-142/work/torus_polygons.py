"""Exact planar polygons for testing a torus midpoint construction.

Coordinates are rational. Intersections and unions below concern area, so
polygon boundaries may be assigned arbitrarily or removed from the sets.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product


def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def hull(points):
    points = sorted(set(points))
    def chain(order):
        side = []
        for p in order:
            while len(side) >= 2 and cross(side[-2],side[-1],p) <= 0:
                side.pop()
            side.append(p)
        return side
    if len(points) < 3:
        return []
    poly = chain(points)[:-1]+chain(reversed(points))[:-1]
    return poly if len(poly) >= 3 else []


def restrict(poly, f):
    """Intersect a convex polygon with the half-plane f >= 0."""
    out = []
    for a, b in zip(poly,poly[1:]+poly[:1]):
        fa, fb = f(a), f(b)
        if fa >= 0:
            out.append(a)
        if fa*fb < 0:
            t = Q(fa, fa-fb)
            out.append(tuple(u+t*(v-u) for u,v in zip(a,b)))
    return hull(out)


def scale(poly, a, offset=(0,0)):
    return hull([(a*x+offset[0], a*y+offset[1]) for x,y in poly])


def add(p, q):
    return hull([(a[0]+b[0], a[1]+b[1]) for a,b in product(p,q)])


def rect(x0=0, x1=1, y0=0, y1=1):
    return [(Q(x),Q(y)) for x,y in [(x0,y0),(x1,y0),(x1,y1),(x0,y1)]]


def cut(poly, constraints):
    for a,b,c in constraints:
        poly = restrict(poly, lambda p: a*p[0]+b*p[1]-c)
    return poly


def area(poly):
    return sum(p[0]*q[1]-p[1]*q[0] for p,q in zip(poly,poly[1:]+poly[:1]))/2


def subtract(poly, obstacle):
    """Disjoint-interior convex pieces of poly minus obstacle."""
    if not obstacle:
        return [poly]
    remaining = poly
    pieces = []
    for a,b in zip(obstacle,obstacle[1:]+obstacle[:1]):
        outer = restrict(remaining, lambda p: -cross(a,b,p))
        if outer:
            pieces.append(outer)
        remaining = restrict(remaining, lambda p: cross(a,b,p))
        if not remaining:
            return [poly]
    return pieces


def source_regions(t=Q(2,3), eps=Q(0)):
    half = Q(1,2)
    u = t+half
    v = t+Q(3,4)
    return [cut(rect(half,1,0,1),[(1,1,t),(-1,-1,-u)]),
            cut(rect(half,1,0,half),[(1,1,u+eps),(-1,-1,-v)]),
            cut(rect(0,half,half,1),[(1,1,u+eps),(-1,-1,-v),(2,1,3*half+eps)])]


def primary_room(regions):
    """Candidate centers for a positive-area addition. Disallow a torus
    midpoint whose coordinate sum exceeds the mean endpoint sum. The case
    of two coinciding new endpoints at the tentative center is included.
    """
    obstacles = list(regions)
    half = Q(1,2)
    for h in [(0,1),(1,0),(1,1)]:
        for x,z in combinations_with_replacement(regions,2):
            obstacles.append(scale(add(x,z),half,tuple(half*t for t in h)))
        for y,z in product(regions,repeat=2):
            obstacles.append(scale(add(scale(y,2),scale(z,-1)),1,tuple(-t for t in h)))
        for y in regions:
            obstacles.append(scale(y,1,tuple(-half*t for t in h)))
    pieces = [rect()]
    for obstacle in obstacles:
        pieces = [q for p in pieces for q in subtract(p,obstacle)]
    return pieces


def centered_room(regions,center):
    """For F(s)=(s-center)^2, retain carries which strictly decrease the
    distance to center from the average endpoint level. Degenerate midpoint
    pairs are included. This sufficient rule drops the favorable variance.
    """
    half=Q(1,2)
    obstacles=list(regions)
    for h in product((-1,0,1),repeat=2):
        k=sum(h)
        if k==0: continue
        sign=1 if k>0 else -1
        level=center+Q(k,4)
        middle_halfplane=[(sign,sign,sign*level)]
        delta=tuple(half*t for t in h)
        for x,z in combinations_with_replacement(regions,2):
            obstacles.append(cut(scale(add(x,z),half,delta),middle_halfplane))
        for old_y in regions:
            y=cut(old_y,middle_halfplane)
            if not y: continue
            obstacles.append(scale(y,1,tuple(-v for v in delta)))
            for z in regions:
                obstacles.append(scale(add(scale(y,2),scale(z,-1)),1,tuple(-v for v in h)))
    pieces=[rect()]
    for obstacle in obstacles:
        pieces=[q for p in pieces for q in subtract(p,obstacle)]
    return pieces


if __name__ == "__main__":
    current = source_regions()
    assert sum(map(area,current)) == Q(7,24)
    pieces = primary_room(current)
    print("area remaining after positive-carry exclusions:",sum(map(area,pieces)))
    for p in pieces:
        print("area",area(p),"corners",[(str(x),str(y)) for x,y in p])
