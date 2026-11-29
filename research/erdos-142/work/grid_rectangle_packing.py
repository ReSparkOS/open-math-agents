"""Find disjoint obstructions to unequal axis-aligned rectangles on the 309 centres.

Each cyclic obstruction on a row or column forces one rectangle in its support
to have at most half the cell side in that direction. A disjoint packing can
charge each area deficit separately. Only the integer duals are needed to check it.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
from random import Random
import sys
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix
from circle_obstruction_flows import dual
from grid_box_obstructions import cyclic_core


def candidates(pts,q,attempts):
    rng=Random(142)
    options={}
    for axis in (0,1):
        lines=defaultdict(set)
        for x in pts: lines[x[axis]].add(x[1-axis])
        for fixed,samples in sorted(lines.items()):
            def obstruct(S):
                return cyclic_core({2*x+b for x in S for b in (0,1)},2*q)
            if not obstruct(samples): continue
            for i in range(attempts):
                order=sorted(samples)
                rng.shuffle(order)
                S=set(order)
                for x in order:
                    if obstruct(S-{x}): S.remove(x)
                support=tuple(sorted((fixed,j) if axis==0 else (j,fixed) for j in S))
                if support in options: continue
                K=obstruct(S)
                for x in sorted(K):
                    T=cyclic_core(K-{x},2*q)
                    if T: K=T
                _,rows=dual(2*q,sum(1<<i for i in K))
                options[support]=dict(axis=axis,fixed=fixed,indices=sorted(K),dual=rows)
    return options


def pack(points,options):
    supports=sorted(options)
    lookup={p:i for i,p in enumerate(sorted(points))}
    pairs=[(lookup[p],j) for j,S in enumerate(supports) for p in S]
    row,col=zip(*pairs)
    mat=coo_matrix((np.ones(len(row)),(row,col)),shape=(len(points),len(supports))).tocsr()
    res=milp(-np.ones(len(supports)),integrality=np.ones(len(supports)),
             bounds=Bounds(0,1),constraints=LinearConstraint(mat,0,1),
             options={"time_limit":45})
    assert res.x is not None
    chosen=[supports[j] for j,w in enumerate(res.x) if w>.5]
    assert sum(map(len,chosen))==len(set().union(*chosen))
    return [options[s] for s in chosen]


def price(points,options):
    supports=sorted(options)
    ix={p:i for i,p in enumerate(sorted(points))}
    n=len(points)
    pairs=[(ix[p]+n*t,j) for j,S in enumerate(supports) for p in S
           for t in (options[S]["axis"],2)]
    rows,cols=zip(*pairs)
    A=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(3*n,len(supports))).tocsr()
    res=linprog(-np.ones(len(supports)),A_ub=A,b_ub=[2]*(2*n)+[3]*n,bounds=(0,None))
    assert res.success
    dual=[]
    totals={p:[Fraction(0),Fraction(0)] for p in points}
    for support,value in zip(supports,res.x):
        weight=Fraction(float(value)).limit_denominator(100000)
        if not weight: continue
        assert weight>0
        rule=options[support]
        for p in support: totals[p][rule["axis"]]+=weight
        dual.append(dict(**rule,weight=str(weight)))
    assert all(max(v)<=2 and sum(v)<=3 for v in totals.values())
    return dual


if __name__=="__main__":
    source,output=map(Path,sys.argv[1:3])
    raw=json.loads(source.read_bytes())
    pts=set(map(tuple,raw["removal_order"]))
    q=raw["q"]; assert (q,len(pts))==(32,309)
    opts=candidates(pts,q,int(sys.argv[3]) if len(sys.argv)>3 else 75)
    cert=pack(pts,opts)
    rect=Fraction(2*len(pts)-len(cert),2*q*q)
    sq=Fraction(4*len(pts)-3*len(cert),4*q*q)
    prices=price(pts,opts)
    weight=sum(Fraction(r["weight"]) for r in prices)
    forced=-((-weight.numerator)//weight.denominator)
    upper=Fraction(4*len(pts)-forced,4*q*q)
    result=dict(file=source.stem,q=q,packing=cert,count=len(cert),
                disjoint_rectangle_upper=str(rect),square_upper=str(sq),
                prices=prices,total_price=str(weight),rectangle_upper=str(upper))
    output.write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf-8")
    print("Candidates:",len(opts),"certified disjoint obstructions:",len(cert),
          "disjoint rectangle ceiling:",rect,"square ceiling:",sq,
          "priced rectangle ceiling:",upper,"dual weight:",weight,"positive rules:",len(prices))
