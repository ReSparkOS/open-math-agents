"""Independent referee for public-grid integer caps, box duals and occupancy rules."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys
import numpy as np


def verify_height(rec,pts):
    q=rec["q"]
    lookup={p:i for i,p in enumerate(pts)}
    rows=[]
    for j,y in enumerate(pts):
        for i,x in enumerate(pts):
            z=tuple((2*t-a)%q for t,a in zip(y,x))
            k=lookup.get(z)
            if k is not None and k>=i and (i!=j or i!=k):
                rows.append((i,j,k))
    a,b,c=np.array(rows,dtype=int).T
    strict=(a!=c).astype(np.int64)
    if rec["complete"]:
        h=np.array(rec["heights"],dtype=np.int64)
        assert h.min()==0 and h.max()==rec["lower_bound"]
        assert (h[a]+h[c]-2*h[b]>=strict).all()
    # Refute every smaller cap. This time use uncollapsed point coordinates,
    # direct reflected pairs, and explicit weak rows between tied points.
    T=rec["lower_bound"]
    u=np.zeros(len(pts),dtype=np.int64)
    while u.max()<T:
        v=u.copy()
        np.maximum.at(v,b,(u[a]+u[c]+strict+1)//2)
        assert np.any(v!=u)
        u=v


def verify_dual(rec,pts):
    q=rec["q"]; m=2*q
    indices=set(rec["indices"])
    coords={t:tuple((a+t*v)%m for a,v in zip(rec["start"],rec["step"])) for t in indices}
    assert len(set(coords.values()))==len(indices)
    for x,y in coords.values():
        assert (x//2,y//2) in pts
    coef=Counter()
    rhs=0
    for x,y,z,w in rec["dual"]:
        assert isinstance(w,int) and w>0 and {x,y,z}<=indices
        assert all((i+k-2*j)%m==0 for i,j,k in zip(coords[x],coords[y],coords[z]))
        coef[x]+=w;coef[z]+=w;coef[y]-=2*w
        rhs+=w*(x!=z)
    assert rhs>0 and not any(coef.values())
    assert Fraction(rec["box_area_ceiling"])==Fraction(len(pts),4*q*q)
    return rhs


if __name__ == "__main__":
    cache,grid,boxes=map(Path,sys.argv[1:])
    records=[json.loads(s) for s in grid.read_text().splitlines()]
    proofs={r["file"]:r for r in map(json.loads,boxes.read_text().splitlines())}
    for r in records:
        data=(cache/(r["file"]+".json")).read_bytes()
        assert sha256(data).hexdigest()==r["sha256"]
        pts=list(map(tuple,json.loads(data)["removal_order"]))
        assert len(set(pts))==len(pts)==r["points"]
        verify_height(r,pts)
        rhs=verify_dual(proofs[r["file"]],set(pts)) if r["d"]==2 else None
        print(r["file"],"height lower bound",r["lower_bound"],"attained",r["complete"],"box dual rhs",rhs,flush=True)
    for A in range(16):
        if A.bit_count()!=3: continue
        for B in range(16):
            if B.bit_count()<2: continue
            assert {a^b for a,b in product(range(4),repeat=2) if A>>a&1 and B>>b&1}==set(range(4))
    print("PASS. All ten height bounds, all six geometric duals and planar tag sums.")
