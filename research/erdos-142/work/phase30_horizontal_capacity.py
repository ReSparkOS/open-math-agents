"""Exact horizontal slice capacity remaining after the verified finite-cover exclusions.

Inputs are read from the published rectangle certificate and its standard-library
referee. Run that referee first to check physical membership and every midpoint.
"""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import json
from phase29_cover_referee import pieces, raw_ceiling, old_exclusion, T, L, H, h, e

def clip(poly, u, v, c):
    out = []
    for p,q in zip(poly,poly[1:]+poly[:1]):
        fx=u*p[0]+v*p[1]-c
        fy=u*q[0]+v*q[1]-c
        if fx>=0:
            out.append(p)
        if fx*fy<0:
            t=fx/(fx-fy)
            out.append((p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])))
    return out

def area(poly):
    return abs(sum(x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1])))/2 if poly else Q(0)

def raw_polygons():
    square=[(Q(0),Q(0)),(Q(1),Q(0)),(Q(1),Q(1)),(Q(0),Q(1))]
    for facets in list(pieces())[:3]:
        p=square
        for a,b,c in facets:
            p=clip(p,a,b,c)
        yield p
    edges=[Q(0),T,T+H-h,L-H,Q(1,2)]
    assert edges==sorted(edges)
    def roof(a):
        return min(L-a,H,max(h,h+a-T))
    for left,right in zip(edges,edges[1:]):
        base=[(left,e),(right,e),(right,roof(right)),(left,roof(left))]
        for i,j in [(0,0),(1,0),(0,1)]:
            yield [((1-a+i)/2,(Q(5,12)+a+n+j)/2) for a,n in base]

def test(path):
    data=json.loads(path.read_bytes())
    s=data['size']; b=2*s
    assert b%24==0
    bins=[Q(0) for _ in range(b)]
    def position(poly,k):
        return clip(clip(poly,0,1,Q(k,b)),0,-1,-Q(k+1,b))
    for p in raw_polygons():
        for k in range(b):
            bins[k]+=area(position(p,k))
    assert sum(bins)==raw_ceiling()
    def sector(i,j):
        a,c=Q(i,s),Q(i+1,s)
        n,v=Q(j,s),Q(j+1,s)
        return [(a,n),(c,n),(c,v),(a,v)]
    boxmass=Q(1,8*s*s)
    for i,j,m in data['boxes']:
        k=5*b//24+i+j
        bins[k]-=boxmass;bins[k+1]-=boxmass
        p=sector(i,j)
        # The earlier exclusion may intersect the box. Restore exactly the
        # overlap, separated into its lower and upper triangles in (a,n).
        if ((j*24<s and (i+1)*3>s) or
            (5*(i+1)>s and 5*i<2*s and 40*j<7*s)):
            p0,p1,p2,p3=p
            bins[k]+=old_exclusion([p0,p1,p3])/4
            bins[k+1]+=old_exclusion([p1,p2,p3])/4
    full=[(Q(0),Q(0)),(Q(1,2),Q(0)),(Q(1,2),H),(Q(0),H)]
    for k in range(b):
        t0=Q(2*k,b)-Q(5,12)
        t1=Q(2*(k+1),b)-Q(5,12)
        slab=clip(clip(full,1,1,t0),-1,-1,-t1)
        bins[k]-=old_exclusion(slab)/4 if slab else 0
    gross=sum(bins)
    target=(Q(96915414702307712621203,323208000000000000000000)
            if data.get('use_zero') else Q(98137234783294962621203,323208000000000000000000))
    assert gross==target, (gross,target)
    assert all(z>=0 for z in bins)
    cap=Q(1,2*b)
    excess=sum(max(0,z-cap) for z in bins)
    bound=gross-excess
    print('bands',b,'over half capacity',sum(z>cap for z in bins))
    print('additional excluded area',excess,'lower trillionths',int(excess*10**12))
    print('resulting upper area',bound,'upper trillionths',-int(-bound*10**12//1))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    test(parser.parse_args().certificate)

