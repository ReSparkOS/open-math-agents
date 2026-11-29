"""Separate all cyclic line tests from true admissibility in the 5 by 5 plane."""
from collections import Counter
from itertools import combinations, product
import json
from math import lcm
from pathlib import Path
import sys
from circle_obstruction_flows import stationary


def mid(x,z):
    return tuple((3*(a+b))%5 for a,b in zip(x,z))


def core(S):
    while S:
        keep={mid(x,z) for x,z in combinations(S,2)} & S
        if keep==S: break
        S=keep
    return S


def search():
    # 11 points guarantee a row of size three if we bound rows by three.
    # Every 3-subset of F5 is affinely equivalent to {0,1,2} by mapping
    # its complementary pair to {3,4}. Move the chosen row to y=0.
    slots=[set(c) for k in (3,2,1,0) for c in combinations(range(5),k)]
    best=set()
    def visit(rows,S,cts):
        nonlocal best
        y=len(rows)
        if len(S)+3*(5-y)<=len(best): return
        if y==5:
            best=S
            return
        for row in slots:
            add=Counter((t,(x+t*y)%5) for x in row for t in range(5))
            if any(cts[k]+v>3 for k,v in add.items()): continue
            visit(rows+[row],S|{(x,y) for x in row},cts+add)
    base={0,1,2}
    visit([base],{(x,0) for x in base},Counter((t,x) for x in base for t in range(5)))
    assert len(best)>=11
    return best


if __name__=="__main__":
    S=search()
    K=core(S)
    assert K
    for x in sorted(K):
        R=core(K-{x})
        if R: K=R
    pts=sorted(K)
    pairs={y:next((a,b) for a,b in combinations(pts,2) if mid(a,b)==y) for y in pts}
    weights=stationary([[pts.index(x) for x in pairs[y]] for y in pts])
    den=lcm(*(w.denominator for w in weights))
    terms=[(pairs[y][0],y,pairs[y][1],int(w*den)) for y,w in zip(pts,weights)]
    coeff=Counter()
    for a,y,b,w in terms:
        assert w>0 and a!=b and mid(a,b)==y
        coeff[a]+=w;coeff[b]+=w;coeff[y]-=2*w
    assert not any(coeff.values())
    for u,v in product(range(5),repeat=2):
        if u==v==0:continue
        assert max(Counter((u*x+v*y)%5 for x,y in S).values())<=3
    result=dict(line_max=len(S),line_witness=sorted(S),core=pts,dual=terms)
    Path(sys.argv[1]).write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf-8")
    print("Line tests maximum:",len(S),"mixed-direction minimal obstruction:",len(K),"dual strict RHS:",den)
