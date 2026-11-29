"""Exact geometric and integer checks for the whole three-cell footprint."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys

H=F(1,2)
TRIANGLES=(((0,0),(H,0),(0,1)),((H,0),(1,0),(0,1)),
           ((0,1),(H,1),(1,0)),((H,1),(1,1),(1,0)))


def belongs_throughout(p,q,tri):
    # Each original polygon is convex. Closed membership at all three
    # vertices gives membership up to boundary on the entire chamber.
    def forms(u,v):
        a,b=(p[0]+F(u))/q,(p[1]+F(v))/q
        s=a+b
        return [(a-H,s-F(2,3),F(7,6)-s),
                (a-H,H-b,s-F(7,6),F(17,12)-s),
                (H-a,b-H,s-F(7,6),F(17,12)-s,2*a+b-F(3,2))]
    corners=[forms(*v) for v in tri]
    return any(all(min(c[j])>=0 for c in corners) for j in range(3))


def run(path):
    cert=json.loads(path.read_text())
    q=cert["q"]
    cells=set(map(tuple,cert["cells"]))
    assert cells=={(7,11),(8,11),(9,10)} and q%24==0
    chambers=cert["chambers"]
    assert len(chambers)==len(TRIANGLES)
    count=0
    for chamber,(tri,phase) in enumerate(zip(TRIANGLES,chambers)):
        assert tuple(sum(F(t[j]) for t in tri)/3 for j in (0,1))==tuple(map(F,phase["phase"]))
        assert F(phase["weight"])==F(1,4)
        used_old=set()
        used_additions=set()
        for row in phase["cores"]:
            p=tuple(row["extra"])
            core=set(map(tuple,row["sites"]))
            assert p in core and p not in used_additions
            assert (24*p[0]//q,24*p[1]//q) in cells
            assert all(0<=x<q and 0<=y<q for x,y in core)
            old=core-{p}
            assert old.isdisjoint(used_old)
            assert all(belongs_throughout(s,q,tri) for s in old)
            for x,y in core:
                assert any(other!=(z:=((2*x-other[0])%q,(2*y-other[1])%q)) and z in core
                           for other in core)
            used_old.update(old)
            used_additions.add(p)
        count+=len(used_additions)
        if q==48:
            raw_sites={(i,j) for i in range(q) for j in range(q) if (i//2,j//2) in cells}
            remainder={(17,23)} if chamber<2 else {(15,23),(16,23),(17,23)}
            assert raw_sites-used_additions==remainder
        print("phase",phase["phase"],"disjoint obstructions",len(used_additions))
    raw=F(len(cells),24**2)
    remainder=raw-F(count,4*q*q)
    print("untrimmed baseline",F(7,24),"raw possible extra",raw,
          "extra area upper",remainder,"total area upper",F(7,24)+remainder)


if __name__=="__main__":
    run(Path(sys.argv[1]))
