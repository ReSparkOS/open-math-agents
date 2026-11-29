"""Exact midpoint peeling on finite torus sections of prospective building blocks."""
from collections import Counter, defaultdict
from itertools import combinations, product
import argparse


def motions(m, cells):
    for sx,sy,swap in product((-1,1),(-1,1),(False,True)):
        for a,b in product(range(m),repeat=2):
            pts = ((y,x) if swap else (x,y) for x,y in cells)
            yield tuple(sorted(((sx*x+a)%m,(sy*y+b)%m) for x,y in pts))


def grid_sample(cells, q):
    """Add a common half-mesh translation to place these points in cell interiors."""
    return {(q*a+x,q*b+y) for a,b in cells for x,y in product(range(q),repeat=2)}


def midpoint_core(n, points):
    """Return the obstruction or an elimination order. Equal heights are
    compulsory on each doubling fiber. At a maximal height, no pair with
    different endpoints can have its midpoint in that fiber.
    """
    cls = {p:((2*p[0])%n,(2*p[1])%n) for p in points}
    constraints = defaultdict(dict)
    active = set(cls.values())
    for y in points:
        for x in points:
            z = ((2*y[0]-x[0])%n,(2*y[1]-x[1])%n)
            if x < z and z in points:
                pair = tuple(sorted((cls[x],cls[z])))
                constraints[cls[y]].setdefault(pair,(x,y,z))
    layers = []
    while active:
        witnesses = {}
        for g in active:
            for (a,b), triple in constraints[g].items():
                if a in active and b in active:
                    witnesses[g] = triple
                    break
        if witnesses.keys() == active:
            # Checking this dictionary suffices without trusting the elimination.
            for g,(x,y,z) in witnesses.items():
                assert x != z and cls[y] == g and cls[x] in active and cls[z] in active
                assert all((a+c-2*b)%n == 0 for a,b,c in zip(x,y,z))
            return witnesses,layers
        exposed = active - witnesses.keys()
        layers.append(exposed)
        active -= exposed
    return {}, layers


def classify(m,k,qs):
    seen = set()
    tally = Counter()
    survivors = []
    cells = list(product(range(m),repeat=2))
    for shape in combinations(cells,k):
        if shape in seen:
            continue
        orbit = set(motions(m,shape))
        seen.update(orbit)
        for q in qs:
            bad,_ = midpoint_core(m*q,grid_sample(shape,q))
            if bad:
                tally[q] += len(orbit)
                break
        else:
            tally["undecided"] += len(orbit)
            survivors.append(shape)
    return dict(tally), survivors


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("m",type=int)
    p.add_argument("k",type=int)
    p.add_argument("mesh",type=int,nargs="+")
    args=p.parse_args()
    counts,remain=classify(args.m,args.k,args.mesh)
    print("first obstruction at mesh",counts,"undecided representatives",len(remain))
    for shape in remain[:12]:
        print(shape)
