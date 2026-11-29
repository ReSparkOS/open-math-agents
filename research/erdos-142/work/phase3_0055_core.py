"""Generate robust finite-core certificates for three open continuum squares."""
from fractions import Fraction as F
import json
from pathlib import Path
import random
from itertools import product

from phase3_patch_single import Section
import numpy as np

Q = 36
R = F(1, 200)
CENTERS = [(7, 11), (8, 11), (9, 10)]
MODEL = Section(Q)


def guarded(a, b):
    s = a+b
    return (R < a < 1-R and R < b < 1-R
            and F(2,3)+F(1,48) < s-2*R and s+2*R < F(17,12)-F(1,24)
            and ((a-R > F(1,2) and s+2*R < F(7,6))
                 or (a-R > F(1,2) and b+R < F(1,2) and s-2*R > F(7,6))
                 or (a+R < F(1,2) and b-R > F(1,2) and s-2*R > F(7,6)
                     and 2*a+b-3*R > F(3,2))))


def generate(i,j):
    a,b = (F(i)+F(1,7))/24,(F(j)+F(2,11))/24
    P = np.array([guarded((a+F(u,Q))%1, (b+F(v,Q))%1)
                  for u,v in product(range(Q),repeat=2)])
    assert not P[0]
    P[0] = True
    M = MODEL
    active = set(int(c) for c in M.fibre[P])
    rows = {c:[] for c in active}
    for c in active:
        for x in np.flatnonzero(P & P[M.reflect[c]] & M.distinct[c]):
            z = int(M.reflect[c,x])
            if x<z:
                rows[c].append((int(x),z))
    while True:
        trimmed = {c:[(x,z) for x,z in rows[c]
                       if M.fibre[x] in active and M.fibre[z] in active]
                   for c in active}
        nxt = {c for c,t in trimmed.items() if t}
        rows = trimmed
        if active == nxt:
            break
        active = nxt
    assert active
    rng = random.Random(555)
    best = None
    # Keep a small closed reachable selection. Its size only affects replay time.
    for attempt in range(150):
        chosen = {c:rng.choice(opts) for c,opts in rows.items() if opts}
        start = rng.choice(sorted(chosen))
        stack = [start]
        reach = set()
        while stack:
            c = stack.pop()
            if c not in reach:
                reach.add(c)
                stack.extend(int(M.fibre[e]) for e in chosen[c])
        ys = {c:int(np.flatnonzero(P & (M.fibre==c))[0]) for c in reach}
        witness = [[ys[c],*chosen[c]] for c in sorted(reach)]
        if best is None or len(witness)<len(best):
            best = witness
    return dict(center=[str(a),str(b)],rows=best)


if __name__ == "__main__":
    cert = dict(q=Q,radius=str(R),top="1/24",bottom="1/48",
                certs=[generate(i,j) for i,j in CENTERS])
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(cert,separators=(",",":"))+"\n",encoding="utf8")
    print("Rows:",[len(c["rows"]) for c in cert["certs"]])
