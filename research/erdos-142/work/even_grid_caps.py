"""Test integer height budgets on published grids from DasPechCodeWeg.

The input revision is pinned. Collapse doubling fibres, reverse heights and
iterate forced integer lower bounds from zero. Every bounded feasible reversed
height dominates every iterate. A fixed point attains the minimum cap.
"""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from urllib.request import urlopen
import numpy as np


REV = "3137be316016a802fe0f43aa52c86d6cff32fc07"
FILES = ("z8_2_27", "z12_2_56", "z15_2_77", "z16_2_91", "z30_2_308",
         "z32_2_309", "z5_3_36", "z7_3_85", "z8_3_145", "z8_4_751")


def solve(name, directory, multiple):
    url = f"https://raw.githubusercontent.com/DasPechCodeWeg/z4-progression-free/{REV}/other_moduli/{name}.json"
    path = directory / (name+".json")
    if not path.exists():
        path.write_bytes(urlopen(url,timeout=30).read())
    data = json.loads(path.read_bytes())
    pts = [tuple(v) for v in data["removal_order"]]
    q,d = data["q"],data["d"]
    assert len(pts) == len(set(pts)) and all(len(v)==d and all(0<=j<q for j in v) for v in pts)
    def doubled(x): return tuple(2*a % q for a in x)
    keys = sorted({doubled(x) for x in pts})
    ix = {v:i for i,v in enumerate(keys)}
    pairs = [set() for _ in keys]
    for a,b in combinations(pts,2):
        k = tuple((x+y)%q for x,y in zip(a,b))
        if k in ix:
            pairs[ix[k]].add(tuple(sorted((ix[doubled(a)],ix[doubled(b)]))))
    edges = [(y,a,b) for y,row in enumerate(pairs) for a,b in sorted(row)]
    cap = multiple*q*q
    assert 0<cap<2**56
    g = np.zeros(len(keys),dtype=np.int64)
    if edges:
        yy,aa,bb = np.array(edges,dtype=int).T
        targets,starts = np.unique(yy,return_index=True)
        while True:
            lower = np.maximum.reduceat((g[aa]+g[bb]+2)//2,starts)
            inc = np.maximum(lower,g[targets])
            if np.array_equal(inc,g[targets]):
                break
            g[targets] = inc
            if g.max()>cap:
                break
    H = int(g.max())
    result = dict(file=name,q=q,d=d,points=len(pts),density=str(Fraction(len(pts),q**d)),
                  source=url,sha256=sha256(path.read_bytes()).hexdigest(),
                  tested_cap=cap,lower_bound=H,complete=H<=cap)
    if H<=cap:
        result["heights"]=[H-int(g[ix[doubled(x)]]) for x in pts]
    return result


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--cache", type=Path, default=Path("work")/"public-grid-cache")
    p.add_argument("--multiple", type=int, default=1)
    args = p.parse_args()
    args.cache.mkdir(exist_ok=True,parents=True)
    with args.output.open("w",encoding="utf-8",newline="\n") as out:
        for name in FILES:
            r=solve(name,args.cache,args.multiple)
            print(json.dumps(r,separators=(",",":")),file=out,flush=True)
            print(name,r["points"],r["density"],"minimum" if r["complete"] else "at least",r["lower_bound"],flush=True)
