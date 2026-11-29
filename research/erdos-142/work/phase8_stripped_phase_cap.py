"""Verify the arbitrary-height obstruction for Claude's 0091 strip stack.

Run as python work/phase8_stripped_phase_cap.py (Python 3.10+, standard library).
The companion JSON lists disjoint midpoint cores in translated 12-grids. Each
entry is the integer 144*x+12*y+z of a site in the grid.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

Q = 12


def cut(poly, a, b, c):
    """Intersect a rational convex polygon with a*x+b*y>=c."""
    out = []
    for p, r in zip(poly, poly[1:] + poly[:1]):
        s = a*p[0] + b*p[1] - c
        t = a*r[0] + b*r[1] - c
        if s >= 0:
            out.append(p)
        if s*t < 0:
            out.append(tuple((s*y-t*x)/(s-t) for x,y in zip(p,r)))
    return out


def bands(bound, offsets):
    cuts = {F(0), F(bound)}
    cuts.update(i+t for i in range(bound+1) for t in offsets if 0<i+t<bound)
    ordered = sorted(cuts)
    return zip(ordered, ordered[1:])


def chambers(eps):
    # At q=12 the quarter shift, half-sheets, x<1/3, and x,y boundaries
    # are on integer lines. Only the two oblique slopes can change a site
    # in an open phase cell. For 2*x+y only the trimmed wall is relevant.
    square = [(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
    for (lo,hi),(bot,top) in product(bands(2,[0,Q*eps]), bands(3,[Q*eps])):
        poly = square
        for plane in [(1,1,lo),(-1,-1,-hi),(2,1,bot),(-2,-1,-top)]:
            poly = cut(poly,*plane)
        area = sum(a*d-b*c for (a,b),(c,d) in zip(poly,poly[1:]+poly[:1]))/2
        if area <= 0:
            continue
        sample = tuple(sum(v,F(0))/len(poly) for v in zip(*poly))
        assert 0<min(sample) and max(sample)<1
        assert lo<sum(sample)<hi and bot<2*sample[0]+sample[1]<top
        yield area,sample


def offered(x,y,z,eps):
    if z<F(1,2):
        if not (F(1,4)<x<F(1,2) or F(3,4)<x<1):
            return False
    else:
        if not (0<x<F(1,4) or F(1,2)<x<F(3,4)):
            return False
        x = (x+F(1,4))%1
    return (x>F(1,2) and F(2,3)<x+y<F(7,6)) or (
        F(7,6)+eps<x+y<F(17,12) and
        (x>F(1,2)>y or x<F(1,2)<y and 2*x+y>F(3,2)+eps))


def footprints(u,v,eps):
    whole = {p for p in product(range(Q),repeat=3)
             if offered((p[0]+u)/Q,(p[1]+v)/Q,(p[2]+F(1,2))/Q,eps)}
    steps = [t for t in product((0,4,8),repeat=3) if any(t)]
    def shift(p,t,k):
        return tuple((a+k*b)%Q for a,b in zip(p,t))
    filtered = {p for p in whole if (p[0]+u)/Q>=F(1,3) or
                not any(shift(p,t,1) in whole and shift(p,t,2) in whole for t in steps)}
    return {'whole':whole, 'filtered':filtered}


def verify_pack(points, lists):
    seen = set()
    for packed in lists:
        assert packed and all(type(n) is int and 0<=n<Q**3 for n in packed)
        edge = {(n//144,n//12%12,n%12) for n in packed}
        assert len(edge)==len(packed) and edge<=points and edge.isdisjoint(seen)
        for mid in edge:
            def reflected(x):
                return tuple((2*b-a)%Q for a,b in zip(x,mid))
            assert any(reflected(x) in edge and reflected(x)!=x for x in edge)
        seen.update(edge)
    return len(lists)


def run():
    records = json.loads(Path(__file__).with_name('phase8_stripped_cores.json').read_text())
    for es,rows in records.items():
        eps = F(es)
        cert = {(r['chamber'],r['footprint']):r['cores'] for r in rows}
        places = list(chambers(eps))
        assert sum(a for a,p in places)==1
        assert len(cert)==len(rows)==2*len(places)
        vols = {name:F(0) for name in ('whole','filtered')}
        caps = vols.copy()
        for j,(area,(u,v)) in enumerate(places):
            evidence = []
            for name,points in footprints(u,v,eps).items():
                loss = verify_pack(points,cert[j,name])
                vols[name] += area*len(points)/Q**3
                caps[name] += area*(len(points)-loss)/Q**3
                evidence.append((len(points),loss))
            print(es,j,area,*evidence)
        print('volume',vols,'capacity',caps)
        assert all(v*v<F(7,24)**3 for v in caps.values())
        if eps==0:
            assert vols['whole']==F(1,6) and caps['whole']==F(181,1152)
        else:
            assert vols=={'whole':F(78803,480000),'filtered':F(77203,480000)}


if __name__ == '__main__':
    assert __debug__, 'Run with assertions enabled.'
    run()
