"""Look for exact circle duals inside equal-box thickenings of planar grids.

An open square of side greater than 1/(2q) contains, after a common
translation, the four indices 2s + {0,1}^2 on a (2q)-grid. A certified
inadmissible line therein rules out every such thickening, for any height.
"""
from itertools import product
from math import gcd
from fractions import Fraction
from pathlib import Path
import json
import sys
from circle_obstruction_flows import dual


def cyclic_core(points, m):
    S = set(points)
    while S:
        exposed = {2*y%m for y in S if not any(
            (2*y-x)%m in S and (2*y-x)%m != x for x in S)}
        if not exposed:
            break
        S = {y for y in S if 2*y%m not in exposed}
    return S


def witness(q,points):
    m = 2*q
    blown = {((2*x+i)%m,(2*y+j)%m) for x,y in points for i,j in product(range(2),repeat=2)}
    # Representatives of all cyclic subgroups of order m, axes first.
    units = [u for u in range(m) if gcd(u,m)==1]
    searched = set()
    for v in sorted(product(range(m),repeat=2),key=lambda v:(sum(min(j,m-j) for j in v),v)):
        if gcd(*v,m)!=1 or v in searched:
            continue
        searched.update(tuple(u*j%m for j in v) for u in units)
        cosets = set()
        for a in sorted(blown):
            if a in cosets:
                continue
            line = [tuple((x+t*y)%m for x,y in zip(a,v)) for t in range(m)]
            cosets.update(line)
            S = cyclic_core([t for t,x in enumerate(line) if x in blown],m)
            if not S:
                continue
            for t in sorted(S):
                reduced = cyclic_core(S-{t},m)
                if reduced:
                    S = reduced
            family,rows = dual(m,sum(1<<i for i in S))
            return dict(q=q,start=a,step=v,indices=sorted(S),family=family,dual=rows,
                        box_area_ceiling=str(Fraction(len(points),(2*q)**2)))
    return dict(q=q,found=False)


if __name__ == "__main__":
    folder,output = map(Path,sys.argv[1:])
    with output.open("w",encoding="utf-8",newline="\n") as out:
        for path in sorted(folder.glob("*_2_*.json")):
            source = json.loads(path.read_bytes())
            rec = witness(source["q"],source["removal_order"])
            rec["file"] = path.stem
            print(json.dumps(rec,separators=(",",":")),file=out)
            print(path.stem,rec.get("start"),rec.get("step"),rec.get("indices"),rec.get("box_area_ceiling"))
