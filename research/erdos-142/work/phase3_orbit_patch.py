"""All-phase bound for a fixed coarse window on a refined torus section.

Try the four-tag choices of every free fibre in the same branch-and-bound,
with the section outside the entire coarse window fixed. The area bound
charges the joint optimum in each phase, not separate per-fibre optima.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json,sys
from phase3_orbit_local import Section,chambers,template


def patch(q,m,e,only=None):
    assert q%12==0 and q%m==0 and m%2==0
    g=Section(q); r=q//m; n=m//2
    tiles=[only] if only is not None else list(product(range(n),repeat=2))
    gains={k:F(0) for k in tiles}
    cases=[]; area=F(0)
    for aw,(u,v) in chambers(q,e):
        S=sum(1<<(q*x+y) for x,y in product(range(q),repeat=2)
              if template((x+u)/q,(y+v)/q,e))
        Nd=g.negative(S)
        area+=aw*S.bit_count()/q**2
        bounds=[]
        for p in tiles:
            indices=[i for i,(x,y) in enumerate(g.cs) if (x//r,y//r)==p]
            free=sum(g.fs[i] for i in indices)
            nfree=sum(g.nfs[i] for i in indices)
            outer=S&~free; N=Nd&~nfree
            best=(S&free).bit_count()
            options=[]
            for c in indices:
                opts=[]
                for mask in range(16):
                    tags=g.tags[c]
                    add=sum(t for i,t in enumerate(tags) if mask>>i&1)
                    reverse=sum(1<<g.rev[t.bit_length()-1] for i,t in enumerate(tags) if mask>>i&1)
                    if not g.core(outer|add,N|reverse): opts.append((mask.bit_count(),add,reverse))
                opts.sort(reverse=True)
                options.append(opts)
            options.sort(key=lambda vs:(len(vs),-vs[0][0]))
            suffix=[0]*(len(options)+1)
            for k in range(len(options)-1,-1,-1): suffix[k]=suffix[k+1]+options[k][0][0]
            def branch(k,s,ng,sz):
                nonlocal best
                if sz+suffix[k]<=best: return
                if k==len(options):
                    best=sz
                    return
                for count,a,b in options[k]:
                    if sz+count+suffix[k+1]<=best: break
                    if not g.core(s|a,ng|b): branch(k+1,s|a,ng|b,sz+count)
            branch(0,outer,N,0)
            gain=best-(S&free).bit_count()
            gains[p]+=aw*gain/q**2
            bounds.append(gain)
        cases.append(dict(weight=str(aw),phase=list(map(str,(u,v))),delta=bounds))
    return dict(q=q,m=m,epsilon=str(e),baseline=str(area),phases=cases,tiles=[
        dict(base_cell=k,gain=str(val)) for k,val in gains.items()])


if __name__=="__main__":
    q,m=map(int,sys.argv[1:3]);e=F(sys.argv[3])
    only=tuple(map(int,sys.argv[5:7])) if len(sys.argv)>5 else None
    d=patch(q,m,e,only);Path(sys.argv[4]).write_text(json.dumps(d,separators=(",",":"))+"\n",encoding="utf8")
    print("q",q,"physical window side",F(1,m),"epsilon",e,"zero-gain",sum(F(w["gain"])==0 for w in d["tiles"]),
          "record excluded",sum(F(w["gain"])+F(d["baseline"])<=F(7,24) for w in d["tiles"]))
    print("Remaining tiles and upper gains:",[(w["base_cell"],w["gain"]) for w in d["tiles"] if F(w["gain"])>0])
