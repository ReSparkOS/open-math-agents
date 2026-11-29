"""Find 52-point band witnesses independently by extending the published sample."""
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
import sys

from phase3_orbit_local import Section,template


def witnesses():
    q = 24
    group = Section(q)
    all_points = list(product(range(q),repeat=2))
    eps = Q(1,10000)
    def sampled(i,j):
        return template((i+Q(1,7))/q,(j+Q(2,11))/q,eps)
    def encode(points):
        return sum(1<<(i*q+j) for i,j in points)
    old = {p for p in all_points if sampled(*p)}
    base = encode(old)
    neg = group.negative(base)
    def feasible(s,n):
        return not group.core(s,n)
    assert feasible(base,neg)
    options = {}
    for k in range(6):
        sites = [(i,(k-i)%q) for i in range(q)]
        empty = [p for p in sites if p not in old]
        need = 13-(q-len(empty))
        options[k] = []
        for chosen in combinations(empty,need):
            mask = encode(chosen)
            rev = group.negative(mask)
            if feasible(base|mask,neg|rev):
                options[k].append((mask,rev,chosen))
    rows = []
    for start in range(3):
        band = list(range(start,start+4))
        def search(idx,s,n,added):
            if idx == len(band):
                return added
            for mask,rev,chosen in options[band[idx]]:
                if feasible(s|mask,n|rev):
                    found = search(idx+1,s|mask,n|rev,added+list(chosen))
                    if found is not None:
                        return found
            return None
        ans = search(0,base,neg,[])
        n_old = sum((i+j)%q in band for i,j in old)
        print("start",start,"old",n_old,"new",None if ans is None else n_old+len(ans))
        rows.append(dict(start=start,baseline=n_old,added=ans))
    return rows


if __name__ == "__main__":
    records = witnesses()
    assert all(r["added"] is not None for r in records)
    Path(sys.argv[1]).write_text(json.dumps(records,separators=(",",":"))+"\n")
