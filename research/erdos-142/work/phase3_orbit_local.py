"""Rational-phase obstruction bounds for a single quotient cell in the EHPS limit.

For q divisible by 12 the sampled occupancy of the published limiting
polygons changes only on u+v=1 and 2u+v=1,2 in the open unit phase square.
This program enumerates all open chambers and all replacement tag masks
with the full exterior held fixed. Local impossibility needs no height cap.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path


def clip(poly,a,b,c):
    out=[]
    for p,r in zip(poly,poly[1:]+poly[:1]):
        u=a*p[0]+b*p[1]-c
        v=a*r[0]+b*r[1]-c
        if u>=0: out.append(p)
        if u*v<0:
            t=u/(u-v)
            out.append(tuple(x+t*(y-x) for x,y in zip(p,r)))
    return out


def chambers(q,epsilon):
    polys=[[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]]
    lines={(1,1,F(1))}
    delta=q*epsilon
    for a,b in ((1,1),(2,1)):
        lines.update((a,b,F(j)+delta) for j in range(-1,a+b+1) if 0<j+delta<a+b)
    for a,b,c in sorted(lines):
        polys=[p for poly in polys for sign in (-1,1)
               if len(p:=clip(poly,sign*a,sign*b,sign*c))>=3]
    ans=[]
    for poly in polys:
        area=sum(a*d-b*c for (a,b),(c,d) in zip(poly,poly[1:]+poly[:1]))/2
        if area>0:
            ans.append((area,tuple(sum(p[i] for p in poly)/len(poly) for i in (0,1))))
    assert sum(ar for ar,_ in ans)==1
    return ans


def template(x,y,epsilon):
    s=x+y
    return (x>=F(1,2) and F(2,3)<s<=F(7,6)
            or x>=F(1,2) and y<F(1,2) and F(7,6)+epsilon<s<=F(17,12)
            or x<F(1,2) and y>=F(1,2) and F(7,6)+epsilon<s<=F(17,12) and x+s>F(3,2)+epsilon)


class Section:
    def __init__(self,q):
        self.q=q; self.n=q//2; self.full=(1<<(q*q))-1
        self.rev=[(-x%q)*q+(-y%q) for x,y in product(range(q),repeat=2)]
        self.cs=list(product(range(self.n),repeat=2))
        self.tags=[[1<<((x+a*self.n)*q+y+b*self.n) for a,b in product(range(2),repeat=2)] for x,y in self.cs]
        self.fs=[sum(row) for row in self.tags]
        self.nfs=[sum(1<<self.rev[t.bit_length()-1] for t in row) for row in self.tags]
        self.left=[sum(((1<<(q-k))-1)<<(q*x) for x in range(q)) for k in range(q)]

    def negative(self,s):
        return sum(1<<j for i,j in enumerate(self.rev) if (s>>i)&1)

    def forbidden(self,s,ng,c):
        q=self.q
        x,y=self.cs[c]
        i=2*x*q; j=2*y
        nr=((ng<<i)&self.full)|(ng>>(q*q-i))
        l=self.left[j]
        shifted=((nr&l)<<j)|((nr&~l)>>(q-j))
        return (s & shifted & ~self.fs[c])!=0

    def core(self,s,ng):
        active=[c for c,f in enumerate(self.fs) if f&s]
        while active:
            locked=[c for c in active if self.forbidden(s,ng,c)]
            if len(locked)==len(active): return True
            locked_set=set(locked)
            for c in active:
                if c not in locked_set:
                    s &= ~self.fs[c]; ng &= ~self.nfs[c]
            active=locked
        return False


def run(q,epsilon=F(0),window_mesh=None):
    assert q%12==0
    if window_mesh is None: window_mesh=q
    assert window_mesh%2==0 and q%window_mesh==0
    ratio=q//window_mesh
    g=Section(q)
    by_cell=[F(0) for _ in g.cs]; tagsets=[[] for _ in g.cs]; area0=F(0)
    case_summary=[]
    for area,(u,v) in chambers(q,epsilon):
        base=sum(1<<(q*x+y) for x,y in product(range(q),repeat=2)
                 if template((x+u)/q,(y+v)/q,epsilon))
        neg=g.negative(base)
        assert not g.core(base,neg)
        area0+=area*base.bit_count()/q**2
        hist=Counter()
        allowed={}; negative={}
        for c,(x,y) in enumerate(g.cs):
            tile=(x//ratio,y//ratio)
            allowed[tile]=allowed.get(tile,0)|g.fs[c]
            negative[tile]=negative.get(tile,0)|g.nfs[c]
        for c,tags in enumerate(g.tags):
            x,y=g.cs[c];tile=(x//ratio,y//ratio)
            B=base&~allowed[tile]; N=neg&~negative[tile]
            old=(base&g.fs[c]).bit_count()
            valid=[]
            for k in sorted(range(16),key=int.bit_count,reverse=True):
                count=k.bit_count()
                if valid and count<valid[0].bit_count(): break
                add=sum(t for i,t in enumerate(tags) if k>>i&1)
                nr=sum(1<<g.rev[t.bit_length()-1] for i,t in enumerate(tags) if k>>i&1)
                if not g.core(B|add,N|nr): valid.append(k)
            optimum=valid[0].bit_count()
            by_cell[c]+=area*(optimum-old)
            tagsets[c].append([old,valid])
            hist[optimum-old]+=1
        case_summary.append(dict(weight=str(area),phase=list(map(str,(u,v))),cells=dict(hist)))
    if not epsilon: assert area0==F(7,24)
    return dict(q=q,window_mesh=window_mesh,epsilon=str(epsilon),template_area=str(area0),chambers=case_summary,cells=[
        dict(base_cell=[x,y],mean_extra_lifts=str(val),best=opts)
        for (x,y),val,opts in zip(g.cs,by_cell,tagsets)])


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("q",type=int);ap.add_argument("output",type=Path)
    ap.add_argument('--epsilon',type=F,default=F(0))
    ap.add_argument("--window-mesh",type=int)
    args=ap.parse_args();result=run(args.q,args.epsilon,args.window_mesh)
    args.output.write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    print("q",args.q,"template area",result["template_area"],"chambers",result["chambers"])
    print("Number of cells by upper bound on the mean gain, in lift counts:",
          Counter(c["mean_extra_lifts"] for c in result["cells"]))
