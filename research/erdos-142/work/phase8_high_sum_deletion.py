"""Exact section-by-section certificate for U+U on the two-torus. Python 3."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product


# Physical coordinates are divided by 12. A half-plane means a*x+b*y >= c.
UNIT=[(1,0,0),(-1,0,-12),(0,1,0),(0,-1,-12)]
UPPER=[(1,1,14),(-1,-1,-15)]
PIECES=[[(1,0,6),(1,1,8),(-1,-1,-14)],
        [(1,0,6),(0,-1,-6)]+UPPER,
        [(-1,0,-6),(0,1,6),(2,1,18)]+UPPER]


def hull(pts):
    pts=sorted(set(pts))
    def half(order):
        chain=[]
        for p in order:
            while len(chain)>=2:
                a,b=chain[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]): break
                chain.pop()
            chain.append(p)
        return chain
    out=half(pts)[:-1]+half(reversed(pts))[:-1]
    return out if len(out)>=3 else []


def from_planes(rows):
    pts=[]
    for (a,b,c),(d,e,f) in combinations(rows,2):
        det=a*e-b*d
        if not det: continue
        x,y=F(c*e-b*f,det),F(a*f-c*d,det)
        if all(i*x+j*y>=k for i,j,k in rows): pts.append((x,y))
    return hull(pts)


def edges(p): return zip(p,p[1:]+p[:1])


def facet_rows(p):
    return [(y-v,u-x,(y-v)*x+(u-x)*y) for (x,y),(u,v) in edges(p)]


def check():
    original=[from_planes(UNIT+r) for r in PIECES]
    sums=[]
    for p,q in combinations_with_replacement(original,2):
        for dx,dy in product((0,-12),repeat=2):
            convex=hull((x+u+dx,y+v+dy) for x,y in p for u,v in q)
            clipped=from_planes(UNIT+facet_rows(convex))
            if clipped: sums.append(clipped)

    # Heights of polygon edges on vertical lines are affine until two edges
    # meet or a vertex is reached. Include the predicted hole boundaries too.
    knots={F(0),F(12)}; functions={(F(-1),F(18)),(F(-1),F(22)),(F(0),F(0)),(F(0),F(12))}
    for p in sums:
        knots.update(x for x,y in p)
        for (x,y),(u,v) in edges(p):
            if x!=u:
                slope=(v-y)/(u-x); functions.add((slope,y-slope*x))
    for (a,b),(c,d) in combinations(functions,2):
        if a!=c:
            x=(d-b)/(a-c)
            if 0<x<12 and 0<=a*x+b<=12: knots.add(x)
    knots=sorted(knots)
    total=F(0)
    for left,right in zip(knots,knots[1:]):
        x=(left+right)/2; sections=[]
        for p in sums:
            ys=[y+(v-y)*(x-u)/(w-u) for (u,y),(w,v) in edges(p) if min(u,w)<x<max(u,w)]
            if ys: sections.append((min(ys),max(ys)))
        merged=[]
        for lo,hi in sorted(sections):
            if merged and lo<=merged[-1][1]: merged[-1]=(merged[-1][0],max(hi,merged[-1][1]))
            else: merged.append((lo,hi))
        bot,top=max(0,18-x),min(12,22-x)
        expected=[(F(0),F(12))] if bot>=top else [(u,v) for u,v in [(0,bot),(top,12)] if u<v]
        assert merged==expected,(left,right,merged,expected)
        total+=(right-left)*sum(hi-lo for lo,hi in merged)
    assert total/144==F(8,9)
    # The two affine lift maps of W have disjoint images in the high polygons.
    W=from_planes(UNIT+[(1,1,18),(-1,-1,-22)])
    for x,y in W:
        lifts=[((x+12)/2,y/2),(x/2,(y+12)/2)]
        for (u,v),side in zip(lifts,PIECES[1:]):
            assert all(a*u+b*v>=c for a,b,c in UNIT+side[:-2]+[(1,1,15),(-1,-1,-17)])
    print(f'{len(sums)} clipped sums, {len(knots)-1} vertical slabs; |U+U| = {total/144}, |W| = {1-total/144}')


if __name__=='__main__': check()
