"""Exact maximum section of a height-admitting torus set on (Z/mZ)^2.

A finite set admits the required strict midpoint gaps iff its doubling
classes can be ordered so that each nondegenerate progression has an
endpoint class strictly above the middle class. Powers of three along such
an order give an explicit height. An arbitrary translated section has this
property, so an upper bound for the finite maximum bounds continuum area.
"""
import argparse
import itertools
import json
import threading
from math import gcd
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from torus_midpoint_core import midpoint_core


def line_obstructions(p):
    """Minimal forbidden point sets on one prime-order line, by exact peeling."""
    minimal=[]
    for k in range(3,(p+1)//2+2):
        for a in itertools.combinations(range(p),k):
            mask=sum(1<<x for x in a)
            if any(mask&b==b for b in minimal): continue
            v=set(a)
            while v:
                rest={y for y in v if any(x!=y and (2*y-x)%p in v for x in v)}
                if rest==v:
                    minimal.append(mask)
                    break
                v=rest
    return [[i for i in range(p) if mask>>i&1] for mask in minimal]


def rank_model(m,prime_frame=False):
    points=list(itertools.product(range(m),repeat=2))
    modulus=m//gcd(2,m)
    cls=[modulus*(a%modulus)+(b%modulus) for a,b in points]
    k=modulus**2
    next_id=len(points)
    pair={}
    for a,b in itertools.combinations(range(k),2):
        next_id+=1
        pair[a,b]=next_id
    def higher(a,b):
        return pair[a,b] if a<b else -pair[b,a]
    # Translate a highest chosen point to the origin and resolve ties by order.
    formula=[[1]]+[[higher(0,b)] for b in range(1,k)]
    if prime_frame:
        assert m>2 and all(m%p for p in range(2,int(m**.5)+1))
        # A set with more than m points spans the plane. Take the second
        # highest selected point to (1,0) and the highest selected point
        # outside its line to (0,1). A linear change over F_m achieves both.
        first,second=m,1
        formula.extend([[first+1],[second+1]])
        for i,(a,b) in enumerate(points):
            if i not in (0,first):
                formula.append([-(i+1),higher(first,i)])
            if b and i!=second:
                formula.append([-(i+1),higher(second,i)])
        forbid=line_obstructions(m)
        for slope in range(m+1):
            for shift in range(m):
                line=([m*t+(slope*t+shift)%m for t in range(m)] if slope<m else
                      [m*shift+t for t in range(m)])
                formula.extend([[-line[t]-1 for t in pattern] for pattern in forbid])
    for a,b,c in itertools.combinations(range(k),3):
        cycle=[higher(a,b),higher(b,c),higher(c,a)]
        formula.extend((cycle,[-x for x in cycle]))
    for j,(a,b) in enumerate(points):
        for i,(x,y) in enumerate(points):
            z=m*((2*a-x)%m)+(2*b-y)%m
            if i>=z: continue
            clause=[-(i+1),-(j+1),-(z+1)]
            for c in {cls[i],cls[z]}-{cls[j]}:
                clause.append(higher(c,cls[j]))
            formula.append(clause)
    return points,formula,next_id


def test(m,target,seconds,prime_frame=False):
    if prime_frame: assert target>m
    points,formula,top=rank_model(m,prime_frame)
    threshold=CardEnc.atleast(list(range(1,len(points)+1)),bound=target,top_id=top,
                              encoding=EncType.totalizer)
    with Solver(name="glucose42",bootstrap_with=formula+threshold.clauses) as s:
        timer=threading.Timer(seconds,s.interrupt)
        timer.start()
        try:
            status=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        if status is not True:
            return {"m":m,"target":target,"status":"infeasible" if status is False else "timeout"}
        solution=set(s.get_model())
    S={p for i,p in enumerate(points,1) if i in solution}
    core,layers=midpoint_core(m,S)
    assert not core and len(S)>=target
    rank={c:len(layers)-i for i,layer in enumerate(layers) for c in layer}
    height={(a,b):3**rank[((2*a)%m,(2*b)%m)] for a,b in S}
    for y in S:
        for x in S:
            z=tuple((2*b-a)%m for a,b in zip(x,y))
            if z in S:
                difference=height[x]+height[z]-2*height[y]
                assert difference>=0 and (x==z or difference>0)
    return {"m":m,"target":target,"status":"feasible","points":sorted(S),
            "peeling_layers":[sorted(layer) for layer in layers]}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("m",type=int)
    p.add_argument("targets",type=int,nargs="+")
    p.add_argument("--seconds",type=int,default=120)
    p.add_argument("--prime-frame",action="store_true")
    a=p.parse_args()
    for k in a.targets: print(json.dumps(test(a.m,k,a.seconds,a.prime_frame)),flush=True)
