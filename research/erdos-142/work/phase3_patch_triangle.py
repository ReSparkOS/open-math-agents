"""Produce finite midpoint cores for the diagonal triangle patch theorem.

This generator uses the orbit code from the parallel local-window analysis.
The standalone referee uses an independent phase dissection and direct
coordinate arithmetic, with no imports from the generator or the orbit code.
"""
from fractions import Fraction as F
import json
from itertools import product
from pathlib import Path
import sys

from phase3_orbit_local import Section, chambers, template

Q=48
EPS=F(1,240)


def core(group,points):
    reflected=group.negative(points)
    remaining=[c for c,f in enumerate(group.fs) if points&f]
    while remaining:
        keep=[c for c in remaining if group.forbidden(points,reflected,c)]
        if len(keep)==len(remaining):
            return points
        survivors=set(keep)
        for c in remaining:
            if c not in survivors:
                points &= ~group.fs[c]
                reflected &= ~group.nfs[c]
        remaining=keep
    return 0


def make():
    g=Section(Q)
    results=[]
    for area,(u,v) in chambers(Q,EPS):
        baseline=sum(1<<(Q*i+j) for i,j in product(range(Q),repeat=2)
                     if template((i+u)/Q,(j+v)/Q,EPS))
        variable=[c for c,(i,j) in enumerate(g.cs) if i+j+u+v<6]
        fixed=baseline & ~sum(g.fs[c] for c in variable)
        masks=[]
        for c in variable:
            for tag in (1,2):
                obstruct=core(g,fixed|g.tags[c][tag])
                assert obstruct & g.tags[c][tag]
                masks.append([g.cs[c][0],g.cs[c][1],tag,format(obstruct,"x")])
        results.append(dict(representative=[str(u),str(v)],area=str(area),obstructions=masks))
    return dict(q=Q,epsilon=str(EPS),threshold="1/8",phases=results)


if __name__=="__main__":
    result=make()
    Path(sys.argv[1]).write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    print("Phases",len(result["phases"]),"cores",sum(len(p["obstructions"]) for p in result["phases"]))
