"""Exact inner polygons for the shifted-cut planar area."""
from fractions import Fraction as F
from itertools import combinations
from phase9_three_lift_certificate import polygon, area, interiors_overlap

trim = F(1,10**6)
h = F(1,4)
score_lines = [(F(1261,5000),F(1,3)),(F(2787,10000),F(1,2)),(F(649,2000),F(2,3))]


def compute(shift):
    A,B,c = F(2,3)+shift,F(7,6)+shift,F(31,24)+shift
    L = 3-2*c
    C = L+trim
    square = [(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1)]
    old = [[(1,0,F(1,2)),(1,1,A),(-1,-1,-B)],
           [(1,0,F(1,2)),(0,-1,-F(1,2)),(1,1,B+trim)],
           [(-1,0,-F(1,2)),(0,1,F(1,2)),(1,1,B+trim),(2,1,F(3,2)+trim)]]
    polygons = [polygon(square+[(-1,-1,-c)]+r) for r in old]
    # In (a,n) coordinates, b=L-a-n, w=(1-a,1-b).
    band = [(1,0,0),(0,1,trim),(0,-1,-h),(-1,-1,-L)]
    def physical(poly,i,j):
        return [((1-a+i)/2,(1-L+a+n+j)/2) for a,n in reversed(poly)]
    for i,j in [(1,0),(0,1)]:
        polygons.append(physical(polygon(band),i,j))
    for r,m in score_lines:
        lin = (1+trim)*h-r/2-m*C
        assert 2*m*C*(r-(1+trim)*h)>lin**2
        facets = band+[(m,1,r)]+[(m-M,0,r-R) for R,M in score_lines if (r,m)!=(R,M)]
        polygons.append(physical(polygon(facets),0,0))
    for p,q in combinations(polygons,2):
        assert not interiors_overlap(p,q)
    return polygons


def axis_strips(poly):
    ends = sorted({x for x,_ in poly})
    out = []
    for lo,hi in zip(ends,ends[1:]):
        mid = (lo+hi)/2
        lines = []
        for (x,y),(X,Y) in zip(poly,poly[1:]+poly[:1]):
            if min(x,X)<mid<max(x,X):
                slope = (Y-y)/(X-x)
                lines.append((slope,y-slope*x))
        (m,b),(s,c) = sorted(lines,key=lambda row:row[0]*mid+row[1])
        out.append((lo,hi,m,b,s,c))
    assert sum((s-m)*(r*r-l*l)/2+(c-b)*(r-l) for l,r,m,b,s,c in out)==area(poly)
    return out


def log_enclosure(x):
    z = (x-1)/(x+1)
    value = sum(2*z**(2*i+1)/(2*i+1) for i in range(24))
    return value, value+2*z**49/(49*(1-z*z))


def limiting(shift):
    L = F(5,12)-2*shift
    d = L-h
    # Zero-tag vertical band: h(L-a)/(L-a/2)<n<min(h,L-a), for 0<a<2d.
    # Old polygons plus both odd sheets have area 7/24-3*shift^2/2
    # on these two cuts; recheck by exact convex clipping below.
    A,B,c = F(2,3)+shift,F(7,6)+shift,F(31,24)+shift
    square = [(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1),(-1,-1,-c)]
    old = [[(1,0,F(1,2)),(1,1,A),(-1,-1,-B)],
           [(1,0,F(1,2)),(0,-1,-F(1,2)),(1,1,B)],
           [(-1,0,-F(1,2)),(0,1,F(1,2)),(1,1,B),(2,1,F(3,2))]]
    five = sum(area(polygon(square+r)) for r in old)+(L*L-d*d)/4
    assert five == F(7,24)-3*shift**2/2
    loglo,loghi = log_enclosure(L/h)
    const = (h*d+L*d-3*d*d/2-4*h*d)/4
    return (five+const+h*L*loglo/2, five+const+h*L*loghi/2)


if __name__ == "__main__":
    polys = compute(-F(1,64))
    areas = [area(p) for p in polys]
    strips = [axis_strips(p) for p in polys]
    total = sum(areas)
    assert total > F(1471,5000) > F(29396662,10**8)
    print("old, odd, zero rational physical polygon areas:", " ".join(str(a) for a in areas))
    print("vertical strip counts:", [len(s) for s in strips])
    print("fixed-trim area:", total, float(total), "> 1471/5000")
    for shift in [-F(1,64),-F(1,200)]:
        lower,upper = limiting(shift)
        n = 10**12
        print("shift",shift,"limiting area between",F(lower*n//1,n),"and",F(-((-upper*n)//1),n))
