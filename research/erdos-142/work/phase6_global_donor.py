"""Exhaustive rank-feasibility classification of one-deletion exchanges at q=24.

Default tests two individually blocked sites. --brute independently tests every
one-deletion singleton repair, including donors outside the obstruction used
for pruning. Heights on every successful pair are checked on all midpoint rows.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations,product
from phase5_three_sites import BASE,FULL,Q,certify,check_core,mask,minimal_core,peel,points
from torus_polygons import source_regions


def directions(poly):
    es = [(1,0),(-1,0),(0,1),(0,-1)]
    es += [(v[1]-u[1],u[0]-v[0]) for u,v in zip(poly,poly[1:]+poly[:1])]
    return [(a,b,max(a*x+b*y for x,y in poly)) for a,b in es]


FACES = [directions(poly) for poly in source_regions(eps=F(1,10000))]


def distance_in_steps(p):
    # P+[-r,r]^2 has the outward face normals of P and of the square.
    # The least r containing p is the largest norm-corrected violation.
    a,b = (p[0]+F(1,7))/Q,(p[1]+F(2,11))/Q
    return Q*min(max(F(0),max((x*(a+i)+y*(b+j)-k)/(abs(x)+abs(y))
                             for x,y,k in face))
                 for face in FACES for i,j in product((-1,0,1),repeat=2))


def limiting_saturated_families(p):
    """Geometric placement relative to full-length slices of the limiting set."""
    a,b = (p[0]+F(1,7))/Q,(p[1]+F(2,11))/Q
    c = (a+b)%1
    return {axis for axis,inside in (("X",F(1,2)<a<F(11,12)),
        ("Y",F(1,6)<b<F(5,12)),("D",0<c<F(1,6))) if inside}


def analyze(brute):
    by_donor = defaultdict(list)
    donors = {}
    singles = Counter()
    for p in points(FULL^BASE):
        whole=BASE|mask([p])
        core=peel(whole)[0]
        if not core:
            singles["free"]+=1
            continue
        obstruction=minimal_core(core)
        check_core(obstruction)
        candidates=points(obstruction&BASE)
        donors[p]=set()
        for d in candidates:
            if not peel(whole^mask([d]))[0]:
                donors[p].add(d)
                by_donor[d].append(p)
        if brute:
            assert donors[p]=={d for d in points(BASE) if not peel(whole^mask([d]))[0]}
        singles["one" if donors[p] else "at_least_two"]+=1
    print("singleton minimum costs",dict(singles),"distinct available donors",len(by_donor),flush=True)
    tested=0
    success=[]
    for d,sites in by_donor.items():
        for p,r in combinations(sites,2):
            tested+=1
            state=(BASE|mask([p,r]))^mask([d])
            if not peel(state)[0]:
                success.append((p,r,d,certify(state,False)))
    pairs={(p,r) for p,r,d,h in success}
    depth={p:distance_in_steps(p) for pair in pairs for p in pair}
    print("pair/donor candidates",tested,"successful triples",len(success),
          "distinct winning pairs",len(pairs),"winners by number of additions >1 grid step from baseline",
          dict(Counter(sum(depth[p]>1 for p in pair) for pair in pairs)))
    memberships={p:limiting_saturated_families(p) for p in depth}
    common=Counter("".join(sorted(memberships[p]&memberships[r])) or "none" for p,r in pairs)
    coverage=Counter(sum(bool(memberships[p]) for p in pair) for pair in pairs)
    print("common limiting saturated family",dict(common),"number of covered additions",dict(coverage))
    for p,r,d,h in success:
        print("pair",p,r,"delete",d,"distances in grid steps",str(depth[p]),str(depth[r]),
              "layers, height cap, verified ordered midpoint rows",h)
    return donors,success


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--brute",action="store_true")
    analyze(ap.parse_args().brute)
