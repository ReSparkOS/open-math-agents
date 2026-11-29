"""Enlarge the EHPS footprint without increasing its sharp admissible-area supremum.

In each order-three square section, the published limiting sample is a cap.
Choose a largest allowed superset whose cap number equals the size of that
sample. An admissible set on that footprint cannot gain any points in the
section. Rational chambers account for every translated section up to null sets.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
from torus_polygons import area,rect,restrict


POINTS=list(product(range(3),repeat=2))


def inside(x,y):
    s=x+y
    return (x>=Q(1,2) and Q(2,3)<s<=Q(7,6)
            or x>=Q(1,2) and y<Q(1,2) and Q(7,6)<=s<=Q(17,12)
            or x<Q(1,2) and y>=Q(1,2) and Q(7,6)<=s<=Q(17,12) and 2*x+y>=Q(3,2))


def chambers():
    box=rect(0,Q(1,3),0,Q(1,3))
    forms=((1,0,Q(1,2)),(0,1,Q(1,2)),(1,1,Q(2,3)),(1,1,Q(7,6)),
           (1,1,Q(17,12)),(2,1,Q(3,2)))
    lines={(a,b,k-Q(a*i+b*j,3)) for i,j in POINTS for a,b,k in forms}
    tiles=[box]
    for a,b,k in sorted(lines):
        nxt=[]
        for poly in tiles:
            signs=[a*x+b*y-k for x,y in poly]
            if min(signs)<0<max(signs):
                nxt.extend(restrict(poly,lambda p: s*(a*p[0]+b*p[1]-k)) for s in (-1,1))
            else:
                nxt.append(poly)
        tiles=nxt
    assert sum(area(p) for p in tiles)==Q(1,9)
    return tiles


def cap_numbers():
    lines=[]
    for triple in combinations(range(9),3):
        if all(sum(POINTS[i][j] for i in triple)%3==0 for j in (0,1)):
            lines.append(sum(1<<i for i in triple))
    assert len(lines)==12
    alpha=[]
    for mask in range(512):
        if any(mask&line==line for line in lines):
            alpha.append(max(alpha[mask^(1<<i)] for i in range(9) if mask>>i&1))
        else:
            alpha.append(mask.bit_count())
    assert alpha[-1]==4
    return alpha


def main(output):
    alpha=cap_numbers()
    certified=[]
    hist=Counter()
    original=enlarged=Q(0)
    for poly in chambers():
        x=sum(t[0] for t in poly)/len(poly)
        y=sum(t[1] for t in poly)/len(poly)
        seed=sum(1<<k for k,(a,b) in enumerate(POINTS) if inside(x+Q(a,3),y+Q(b,3)))
        n=seed.bit_count()
        assert alpha[seed]==n
        best=max((f for f in range(512) if seed&f==seed and alpha[f]==n),
                 key=lambda f:(f.bit_count(),-f))
        wt=area(poly)
        original+=n*wt
        enlarged+=best.bit_count()*wt
        hist[n,best.bit_count()]+=9*wt
        certified.append(dict(polygon=[[str(a),str(b)] for a,b in poly],seed=seed,footprint=best))
    assert original==Q(7,24)
    if output:
        output.write_text(json.dumps(dict(section_modulus=3,spacing="1/3",
             bit_order="index 3*i+j at translate (i/3,j/3)",footprint_area=str(enlarged),
             published_area=str(original),chambers=certified),separators=(",",":"))+"\n",encoding="utf-8")
    print("PASS. Rational chambers:",len(certified),"published area:",original,"footprint area:",enlarged)
    print("Normalized offset proportions (published count, enlarged count):",
          {str(k):str(v) for k,v in sorted(hist.items())})


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate",type=Path,nargs="?")
    main(ap.parse_args().certificate)
