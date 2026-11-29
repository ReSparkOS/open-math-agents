"""Exact independent geometry replay of board 0062. No order-36 rank search."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import re
from torus_polygons import source_regions

PRINTED={
  24:{(2,23):[(12,13),(22,3)],(9,10):[(13,10)],(22,21):[(22,1)]},
  36:{(2,0):[(18,20),(34,4)],(2,1):[(18,21),(34,5)],(2,35):[(18,19),(34,3)],
      (14,16):[(18,16)],(15,15):[(19,15)],(33,33):[(33,1)],(34,32):[(34,0)]}}


def filter_sites(q):
    polys=source_regions(eps=F(1,10000))
    D=lcm(77*q,2*q,*(v.denominator for poly in polys for vertex in poly for v in vertex))
    polys=[[(int(a*D),int(b*D)) for a,b in poly] for poly in polys]
    R=3*D//(2*q)
    raw=[list(zip(poly,poly[1:]+poly[:1])) for poly in polys]
    # Shifts by the half lattice outside this list are at least half
    # a torus unit away from every sample in the fundamental square.
    edges=[(a+(i*D)//2,b+(j*D)//2,c-a,d-b)
           for ring in raw for (a,b),(c,d) in ring for i,j in product(range(-2,3),repeat=2)]

    def near(x,y):
        for a,b,u,v in edges:
            w,t=x-a,y-b
            if not (min(0,u)-R<=w<=max(0,u)+R and min(0,v)-R<=t<=max(0,v)+R):
                continue
            dot=w*u+t*v
            length=u*u+v*v
            if dot<=0:
                hit=w*w+t*t<R*R
            elif dot>=length:
                hit=(w-u)**2+(t-v)**2<R*R
            else:
                hit=(w*v-t*u)**2<R*R*length
            if hit:
                return True
        return False

    base=set()
    cand=set()
    for i,j in product(range(q),repeat=2):
        x=i*(D//q)+D//(7*q)
        y=j*(D//q)+(2*D)//(11*q)
        if any(all((c-a)*(y-b)-(d-b)*(x-a)>0 for (a,b),(c,d) in ring)
               for ring in raw):
            base.add((i,j))
        elif not near(x,y):
            cand.add((i,j))
    return base,cand


if __name__=="__main__":
    for q in (24,36):
        base,cand=filter_sites(q)
        assert len(cand)=={24:161,36:507}[q]
        assert all(p in cand and all(d in base for d in ds) for p,ds in PRINTED[q].items())
        print("q",q,"baseline",len(base),"eligible outside",len(cand),"printed one-deletion sites passing",len(PRINTED[q]))
        if q==24:
            from phase5_three_sites import BASE,mask,points,peel,minimal_core
            assert set(points(BASE))==base
            donors={}
            for p in cand:
                state=BASE|mask([p])
                core=peel(state)[0]
                assert core
                ds=[d for d in points(minimal_core(core)&BASE) if not peel(state^mask([d]))[0]]
                if ds:
                    donors[p]=ds
            assert donors==PRINTED[q]
            source=Path(__file__).with_name("phase6_global_donor.out").read_text()
            counts=Counter(); passing=set()
            for row in source.splitlines():
                if row.startswith("pair ("):
                    coords=[tuple(map(int,z)) for z in re.findall(r"\((\d+), (\d+)\)",row)]
                    pair=set(coords[:2])
                    counts[len(pair&cand)]+=1
                    passing.update(pair&cand)
            assert sum(counts.values())==26
            print("q 24 all filtered one-deletion sites and donors",sorted(donors.items()))
            print("q 24 winners by number of eligible additions",dict(sorted(counts.items())),"eligible endpoints",sorted(passing))
