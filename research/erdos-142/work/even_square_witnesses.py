"""Build and verify the 8x8 and 10x10 witnesses from earlier finite-grid data."""
from collections import Counter
import json
from itertools import product
from pathlib import Path
import sys


def source(work,m,n):
    return next(r["points"] for r in map(json.loads,(work/f"finite-torus-{m}.jsonl").read_text().splitlines())
                if r.get("status")=="feasible" and len(r["points"])==n)


def certificate(m,points):
    pts=sorted(map(tuple,points))
    assert len(pts)==len(set(pts))
    lookup={p:i for i,p in enumerate(pts)}
    rows=[]
    for j,(a,b) in enumerate(pts):
        for i,(x,y) in enumerate(pts):
            k=lookup.get(((2*a-x)%m,(2*b-y)%m))
            if k is not None and k>=i: rows.append((i,j,k))
    g=[0]*len(pts)
    while True:
        next_g=g.copy()
        for i,j,k in rows:
            next_g[j]=max(next_g[j],(g[i]+g[k]+int(i!=k)+1)//2)
        if next_g==g:break
        g=next_g
        assert max(g)<100000
    H=max(g)
    h=[H-v for v in g]
    assert all(h[i]+h[k]-2*h[j]>=int(i!=k) for i,j,k in rows)
    n=m//2
    masks=[[sum(1<<(2*i+j) for i,j in product(range(2),repeat=2) if (a+n*i,b+n*j) in lookup)
            for b in range(n)] for a in range(n)]
    counts=Counter(v.bit_count() for row in masks for v in row)
    return dict(modulus=m,lower_bound=len(pts),upper_bound=len(pts),points=pts,heights=h,max_height=H,
                occupancy_masks=masks,mask_convention="mask[a][b], bit 2*i+j for (a+n*i,b+n*j)",
                fibre_multiplicities={k:counts[k] for k in range(5)},verified_rows=len(rows))


if __name__=="__main__":
    folder=Path(__file__).resolve().parent
    small=next(r["points"] for r in map(json.loads,(folder/"finite-torus-5-low.jsonl").read_text().splitlines())
               if r.get("status")=="feasible" and len(r["points"])==10)
    lift=[(x,y) for x,y in product(range(10),repeat=2) if [x%5,y%5] in small]
    with Path(sys.argv[1]).open("w",encoding="utf8",newline="\n") as out:
        for m,pts in ((8,source(folder,8,27)),(10,lift)):
            record=certificate(m,pts)
            print(json.dumps(record,separators=(",",":")),file=out)
            print(m,len(pts),"minimum cap for this witness",record["max_height"],
                  "verified midpoint rows",record["verified_rows"])
