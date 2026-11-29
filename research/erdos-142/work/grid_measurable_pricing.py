"""Dual bound for ANY measurable subset of the union of the 309 grid cells."""
from fractions import Fraction
import json
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix
from grid_rectangle_packing import candidates


def quadrants(rule):
    fixed=rule["fixed"]
    for t in rule["indices"]:
        for free in (0,1):
            if rule["axis"]==0:
                yield (fixed,t//2,free,t%2)
            else:
                yield (t//2,fixed,t%2,free)


if __name__=="__main__":
    source,output=map(Path,sys.argv[1:3])
    obj=json.loads(source.read_bytes())
    q=obj["q"]; pts=set(map(tuple,obj["removal_order"]))
    assert (q,len(pts))==(32,309)
    opts=candidates(pts,q,150)
    rules=list(opts.values())
    subcells=sorted({c for r in rules for c in quadrants(r)})
    ix={c:i for i,c in enumerate(subcells)}
    pairs=[(ix[c],i) for i,r in enumerate(rules) for c in quadrants(r)]
    rows,cols=zip(*pairs)
    A=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(ix),len(rules))).tocsr()
    den=int(sys.argv[3]) if len(sys.argv)>3 else 2
    res=milp(-np.ones(len(rules)),integrality=np.ones(len(rules)),bounds=Bounds(0,den),
             constraints=LinearConstraint(A,0,den),options={"time_limit":30})
    assert res.x is not None
    weights=np.rint(res.x).astype(int)
    assert ((A@weights)<=den).all() and min(weights)>=0
    use=[dict(**r,weight=str(Fraction(int(w),den))) for r,w in zip(rules,weights) if w]
    price=Fraction(int(sum(weights)),den)
    area=(len(pts)-price/2)/(q*q)
    record=dict(file=source.stem,q=q,prices=use,total=str(price),area_upper=str(area))
    output.write_text(json.dumps(record,separators=(",",":"))+"\n",encoding="utf-8")
    print("Active rules:",len(use),"sum of weights:",price,"area bound:",area,
          "gap under 7/24:",Fraction(7,24)-area)
