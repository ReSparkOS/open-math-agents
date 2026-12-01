"""Replay singleton certificates by looking outward from each middle, using integer arithmetic."""
import json
import sys
from fractions import Fraction as F
from math import lcm
from seam_height_range import ROOT, grid_points


def check(rec):
    n=rec['n']
    pts=grid_points(n,F(3,10),F(83,160))
    old=set(pts)
    if rec['extend']:
        pts[0,0]=int(F(3,10)*n),int(F(83,160)*n)
    keys=sorted({(2*x%n,2*y%n) for x,y in pts})
    v=list(map(F,rec['v']))
    denom=lcm(*(x.denominator for x in v))
    labels=dict(zip(keys,[int(x*denom) for x in v],strict=True))
    sites={p:(labels[2*p[0]%n,2*p[1]%n],*coord) for p,coord in pts.items()}
    # Reverse tight edges propagate zero reachability.
    reverse={key:set() for key in keys}
    for mid in keys:
        center=labels[mid]
        for a,(val,x,y) in sites.items():
            b=(mid[0]-a[0])%n,(mid[1]-a[1])%n
            if b<=a or b not in sites:
                continue
            other,z,w=sites[b]
            c=int((0,0) in (a,b)) if rec['relative'] else (x-z)**2+(y-w)**2
            if c and rec.get('hard',False):
                c=int(not any(((a[0]+i)%n,(a[1]+j)%n) in old and
                              ((b[0]+i)%n,(b[1]+j)%n) in old
                              for i in (0,n//2) for j in (0,n//2)))
            slack=2*center-val-other-denom*c
            assert slack>=0
            if slack==0:
                for p in (a,b):
                    reverse[2*p[0]%n,2*p[1]%n].add(mid)
    live={k for k in keys if labels[k]==0}
    stack=list(live)
    while stack:
        for nxt in reverse[stack.pop()]-live:
            stack.append(nxt)
            live.add(nxt)
    assert live==set(keys) and min(v)==0
    return max(v)/(1 if rec['relative'] else n**2)


if __name__=='__main__':
    records=json.loads((ROOT/(sys.argv[1] if len(sys.argv)>1 else
                              'seam_height_range_certificates.json')).read_text())
    for record in records:
        if not record['strip']:
            print(record['n'],record['extend'],record['relative'],check(record),flush=True)
