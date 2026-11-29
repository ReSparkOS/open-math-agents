"""Exact planar certificate. Run with ordinary Python 3, without -O."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product

CUTOFF = F(169,120)
TRIM = F(1,10**6)
ETA = F(1,60000)
SPAN = F(1,60)
BASE = 2*CUTOFF-1
L = 2-BASE
C = F(1,2)


def polygon(constraints):
    """Enumerate all feasible pairwise line intersections; return their cyclic hull."""
    vertices = set()
    for (a,b,c),(h,k,t) in combinations(constraints,2):
        det = a*k-b*h
        if det:
            x, y = F(c*k-b*t,det), F(a*t-c*h,det)
            if all(j*x+l*y>=s for j,l,s in constraints):
                vertices.add((x,y))
    return hull(vertices)


def hull(vertices):
    vertices = sorted(set(vertices))
    if len(vertices)<3:
        return []
    def cross(p,q,r):
        return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
    def half(seq):
        out = []
        for v in seq:
            while len(out)>=2 and cross(out[-2],out[-1],v)<=0:
                out.pop()
            out.append(v)
        return out
    result = half(vertices)[:-1]+half(vertices[::-1])[:-1]
    return result if len(result)>=3 else []


def edges(poly):
    for (x,y),(p,q) in zip(poly,poly[1:]+poly[:1]):
        a,b = y-q,p-x
        yield a,b,a*x+b*y


def interiors_overlap(p,q):
    # Convex polygons have disjoint interiors iff an edge of either separates them.
    for a,b,c in edges(p):
        if max(a*x+b*y for x,y in q)<=c:
            return False
    for a,b,c in edges(q):
        if max(a*x+b*y for x,y in p)<=c:
            return False
    return True


def area(poly):
    return sum(x*q-y*p for (x,y),(p,q) in zip(poly,poly[1:]+poly[:1]))/2


def cells():
    unit = [(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1)]
    old = [
        [(1,0,F(1,2)),(1,1,F(2,3)),(-1,-1,F(-7,6))],
        [(1,0,F(1,2)),(0,-1,F(-1,2)),(1,1,F(7,6)+TRIM)],
        [(-1,0,F(-1,2)),(0,1,F(1,2)),(2,1,F(3,2)+TRIM),(1,1,F(7,6)+TRIM)]]
    p = [polygon(unit+facets+[(-1,-1,-CUTOFF)]) for facets in old]
    q = []
    for i,j in ((0,1),(1,0),(0,0)):
        band = [(1,1,BASE+ETA),(-1,-1,-BASE-SPAN)]
        if (i,j)==(0,0):
            # 1/12 < a=1-v_x < 1/8.
            band += [(1,0,F(7,8)),(-1,0,F(-11,12)),(1,1,BASE+F(1,64))]
        v = polygon(unit+band)
        q.append([((x+i)/2,(y+j)/2) for x,y in v])
    return p,q


def verify():
    assert __debug__
    p,q = cells()
    tiles = p+q
    assert all(not interiors_overlap(x,y) for x,y in combinations(tiles,2))
    areas = list(map(area,tiles))
    theta = sum(areas)
    assert theta == F(10500314627527,36000000000000)
    assert theta-F(7,24)==F(314627527,36000000000000)
    tags = ((0,1),(1,0),(0,0))
    count = dict(old_old_new=0, mixed_odd_new=0, mixed_even_new=0, new_new_new=0)
    for i,j in combinations_with_replacement(range(6),2):
        poly = hull((x+a,y+b) for x,y in tiles[i] for a,b in tiles[j])
        for m in range(3):
            t = tags[m]
            for h,k in product((-1,0,1),repeat=2):
                target = [(2*x+h,2*y+k) for x,y in q[m]]
                if not interiors_overlap(poly,target):
                    continue
                if j<3:
                    count['old_old_new'] += 1
                elif i<3:
                    # p+q_endpoint = v_middle + wrap.
                    wrap = (t[0]+h,t[1]+k)
                    if sum(tags[j-3])==1:
                        assert sum(wrap)==1
                        count['mixed_odd_new'] += 1
                    else:
                        assert i==0 and wrap==(0,0)
                        count['mixed_even_new'] += 1
                else:
                    assert tags[i-3]==tags[j-3]
                    assert all(tags[i-3][a]==t[a]+d for a,d in enumerate((h,k)))
                    count['new_new_new'] += 1
    assert count['old_old_new']==0
    assert min(count[key] for key in count if key!='old_old_new')>0
    # Uniform mixed row estimates, all independent of the polygon intersection checks.
    odd_ratio = 2*(C-L)/C
    even_ratio = F(1,64)/SPAN*(C-F(1,24))/(C-F(1,12))
    assert (odd_ratio,even_ratio)==(F(19,15),F(33,32))
    assert (C-L)/C*min(odd_ratio,even_ratio)**48>F(5,2)
    print('old and new polygon areas:', ', '.join(map(str,areas)))
    print('positive-area row branches into new middles:', count)
    print('tile area:',theta,'excess over 7/24:',theta-F(7,24))
    with localcontext() as ctx:
        ctx.prec = 40
        def constant(x):
            return 2*((Decimal(x.denominator)/Decimal(x.numerator)).ln()/Decimal(2).ln()).sqrt()
        print('base-2 coefficients, new and reference:',constant(theta),constant(F(7,24)))


if __name__=='__main__':
    verify()
