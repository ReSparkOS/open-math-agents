"""Independent exact verifier of the 127/288 footprint and its 7/24 ceiling."""
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
import sys


def size(p):
    return abs(sum((a*d-b*c for (a,b),(c,d) in zip(p,p[1:]+p[:1])),Q(0)))/2


def clip(p,forms):
    for a,b,c in forms:
        out=[]
        for x,y in zip(p,p[1:]+p[:1]):
            u=a*x[0]+b*x[1]-c
            v=a*y[0]+b*y[1]-c
            if u>=0: out.append(x)
            if u*v<0: out.append(tuple((u*y[j]-v*x[j])/(u-v) for j in (0,1)))
        p=out
    return p


def halfplanes(poly):
    return [(b-d,c-a,(b-d)*a+(c-a)*b) for (a,b),(c,d) in zip(poly,poly[1:]+poly[:1])]


# EHPS Definition 4.1 at epsilon zero, using >= for null boundaries.
T=(
    ((1,0,Q(1,2)),(1,1,Q(2,3)),(-1,-1,Q(-7,6))),
    ((1,0,Q(1,2)),(0,-1,Q(-1,2)),(1,1,Q(7,6)),(-1,-1,Q(-17,12))),
    ((-1,0,Q(-1,2)),(0,1,Q(1,2)),(1,1,Q(7,6)),(-1,-1,Q(-17,12)),(2,1,Q(3,2))),
)
pts=tuple(product(range(3),repeat=2))


def check_cap(f,n):
    # Check that every set of n+1 allowed points contains a complete line.
    allowed=[p for i,p in enumerate(pts) if f>>i&1]
    for U in combinations(allowed,n+1):
        assert any(all((a[j]+b[j])%3==2*c[j]%3 for j in range(2))
                   for a,b,c in combinations(U,3))


def verify(path):
    record=json.loads(path.read_text())
    pieces=[]
    base_area=foot_area=Q(0)
    for r in record["chambers"]:
        P=[tuple(map(Q,p)) for p in r["polygon"]]
        assert 0<size(P) and all(0<=s<=Q(1,3) for t in P for s in t)
        assert all(a*x+b*y>=c for x,y in P for a,b,c in halfplanes(P))
        assert all(size(clip(P,halfplanes(R)))==0 for R in pieces)
        pieces.append(P)
        S,F=r["seed"],r["footprint"]
        assert 0<=S<=511 and 0<=F<=511 and S&F==S
        for k,(i,j) in enumerate(pts):
            # Independently check equality of membership almost everywhere on the
            # chamber, by whole-area polygon clipping rather than sample points.
            lifted=[(x+Q(i,3),y+Q(j,3)) for x,y in P]
            area_in=sum(size(clip(lifted,forms)) for forms in T)
            assert area_in==(size(P) if S>>k&1 else 0)
        n=S.bit_count()
        check_cap(F,n)
        base_area+=size(P)*n
        foot_area+=size(P)*F.bit_count()
    assert sum(map(size,pieces))==Q(1,9)
    assert (base_area,foot_area)==(Q(7,24),Q(127,288))
    print(f"PASS. {len(pieces)} disjoint rational shift chambers cover [0,1/3]^2 up to boundaries.")
    print("Published section masks checked by area; all forbidden cardinalities checked by explicit line triples.")
    print(f"Footprint {foot_area}; section-integrated upper bound {base_area}.")


if __name__=="__main__":
    verify(Path(sys.argv[1]))
