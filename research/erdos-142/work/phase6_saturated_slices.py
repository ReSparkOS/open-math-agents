"""Exact line-section obstructions to thickening one-donor trades on the 24-grid."""
from fractions import Fraction as F
from itertools import product
from math import floor, gcd
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO

from phase6_global_donor import analyze
from torus_polygons import source_regions


def projection(point, normal):
    return sum(x*k for x,k in zip(point,normal))


def fibre_length(polys, normal, c):
    """Haar length of the section, at a regular value modulo one."""
    a,b=normal
    idx,unit=(0,abs(b)) if b else (1,abs(a))
    result=F(0)
    for poly in polys:
        values=[projection(p,normal) for p in poly]
        for shift in range(floor(min(values)-c),floor(max(values)-c)+1):
            h=c+shift
            crossings=[]
            for i,p in enumerate(poly):
                k=(i+1)%len(poly)
                lo,hi=values[i],values[k]
                if min(lo,hi)<h<max(lo,hi):
                    t=(h-lo)/(hi-lo)
                    crossings.append(p[idx]+t*(poly[k][idx]-p[idx]))
            if crossings:
                assert len(crossings)==2
                result+=abs(crossings[1]-crossings[0])/unit
    return result


def saturated_near(polys, normal, c):
    knots={projection(p,normal)%1 for poly in polys for p in poly}
    left=max(k if k<c else k-1 for k in knots)
    right=min(k if k>c else k+1 for k in knots)
    # The section length is affine between projected polygon vertices.
    # Two interior evaluations test each side even at a knot itself.
    probes=[(c*k+end*(3-k))/3 for end in [left,right] for k in [1,2]]
    lengths=[fibre_length(polys,normal,h) for h in probes]
    assert all(0<=v<=F(1,2) for v in lengths)
    return all(v==F(1,2) for v in lengths)


def main():
    with redirect_stdout(StringIO()):
        _,wins=analyze(False)
    normals=[(a,b) for a,b in product(range(3),range(-2,3))
             if gcd(a,b)==1 and (a>0 or b>0)]
    polys=source_regions(eps=F(0))
    def level(p,v):
        return projection(((p[0]+F(1,7))/24,(p[1]+F(2,11))/24),v)%1
    sites={p for p,r,d,h in wins}|{r for p,r,d,h in wins}
    directions={p:[v for v in normals if saturated_near(polys,v,level(p,v))]
                for p in sites}
    counts=Counter()
    for p,r,d,h in wins:
        excluded=[z for z in (p,r)
                  if any(level(z,v)!=level(d,v) for v in directions[z])]
        common=set(directions[p])&set(directions[r])
        counts[len(excluded),bool(common)]+=1
        print(p,r,'donor',d,'individually excluded near',excluded,
              'common saturated directions',sorted(common))
    print('counts by number individually excluded and presence of common normal:',dict(counts))


if __name__=='__main__':
    main()
