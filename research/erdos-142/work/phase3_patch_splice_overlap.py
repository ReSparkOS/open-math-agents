"""Exact piecewise-affine certificate for reflection overlap of a spliced semicircle.

The two parameters are a and T, in the triangle 0 <= 2a <= T <= 1/6.
All computations use exact rational numbers, and no external module is needed.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product


def val(f,p):
    return f[0]*p[0]+f[1]*p[1]+f[2]


def clip(poly,line):
    out=[]
    for i,p in enumerate(poly):
        z=poly[(i+1)%len(poly)]
        u,v=val(line,p),val(line,z)
        if u>=0:
            out.append(p)
        if u*v<0:
            s=u/(u-v)
            out.append((p[0]+s*(z[0]-p[0]),p[1]+s*(z[1]-p[1])))
    return out


def area(poly):
    return sum(x*z-y*w for (x,y),(w,z) in zip(poly,poly[1:]+poly[:1]))/2


# Arc endpoints in the order 0, 1/2-T, 1/2-a, 1/2, 1-T, 1-a.
ENDS=((0,0,F(0)),(0,-1,F(1,2)),(-1,0,F(1,2)),
      (0,0,F(1,2)),(0,-1,F(1)),(-1,0,F(1)))
KNOTS=sorted({tuple(x+y for x,y in zip(i,j)) for i,j in combinations_with_replacement(ENDS,2)})
DOMAIN=[(F(0),F(0)),(F(1,12),F(1,6)),(F(0),F(1,6))]


def regions():
    walls={(F(4),F(-1),F(0))}
    for s,t in combinations(KNOTS,2):
        i,j,k=[x-y for x,y in zip(s,t)]
        if not (i or j):
            continue
        # Coincidence of knots mod 1 includes passage through 0 (also a knot).
        for shift in range(-2,3):
            line=(F(i),F(j),k+shift)
            norm=i if i else j
            line=tuple(c/norm for c in line)
            if min(val(line,p) for p in DOMAIN)<0<max(val(line,p) for p in DOMAIN):
                walls.add(line)
    polygons=[DOMAIN]
    for wall in sorted(walls):
        polygons=[cut for poly in polygons for sign in (-1,1)
                  if len(cut:=clip(poly,tuple(sign*x for x in wall)))>=3 and area(cut)>0]
    assert sum(map(area,polygons))==area(DOMAIN)
    return polygons


def overlap(point,knot):
    endpoints=[val(f,point) for f in ENDS]
    arcs=list(zip(endpoints[::2],endpoints[1::2]))
    t=val(knot,point)%1
    return sum(max(F(0),min(r,t-l2+m)-max(l,t-r2+m))
               for (l,r),(l2,r2),m in product(arcs,arcs,(-1,0,1,2)))


def claimed(p):
    a,t=p
    return min(2*a,t-2*a)


if __name__=='__main__':
    polygons=regions()
    vertices={p for poly in polygons for p in poly}
    values={(p,k):overlap(p,k) for p,k in product(vertices,KNOTS)}
    for poly in polygons:
        for p,k in product(poly,KNOTS):
            assert values[p,k]>=claimed(p)
        assert any(all(values[p,k]==claimed(p) for p in poly) for k in KNOTS)
    print('PASS',len(polygons),'parameter chambers,',len(vertices),
          'distinct vertices,',len(KNOTS),'affine knot functions,',
          len(values),'exact vertex evaluations.')
    print('At a=1/96 and T=1/12: minimum overlap',claimed((F(1,96),F(1,12))),
          'so removal is at least',claimed((F(1,96),F(1,12)))/2)
