"""Check odd cyclic upper bounds on neighborhoods of the order-24 exchanges.

Input: phase6_global_donor.out in the same directory. Standard library only.
The output gives a generator of order m and the retained multiples on it.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm
from pathlib import Path
import re


def lines(m):
    seen=set()
    for i,j in product(range(m),repeat=2):
        if (i,j) in seen or gcd(m,gcd(i,j))!=1:
            continue
        orbit=[(k*i%m,k*j%m) for k in range(m)]
        assert len(set(orbit))==m
        seen.update(orbit[k] for k in range(m) if gcd(k,m)==1)
        yield (i,j),orbit


def safe_old(x,y,D,r):
    # All four corners of the radius-r box are in one convex EHPS piece.
    e=D//10000
    s=x+y
    if not (r<x<D-r and r<y<D-r):
        return False
    return ((2*(x-r)>D and 3*(s-2*r)>2*D and 6*(s+2*r)<7*D)
        or (s-2*r>7*D//6+e and 12*(s+2*r)<17*D and
            ((2*(x-r)>D and 2*(y+r)<D)
             or (2*(x+r)<D and 2*(y-r)>D and 2*x+y-3*r>3*D//2+e))))


def torus_gap(x,y,u,v,D):
    dx,dy=abs(x-u),abs(y-v)
    return max(min(dx,D-dx),min(dy,D-dy))


def physical(p,D):
    return (p[0]*(D//24)+D//168,p[1]*(D//24)+D//132)


def parse_exchanges():
    content=Path(__file__).with_name("phase6_global_donor.out").read_text()
    out=[]
    for line in content.splitlines():
        if line.startswith("pair ("):
            coords=[tuple(map(int,q)) for q in re.findall(r"\((\d+), (\d+)\)",line)[:3]]
            assert len(coords)==3
            out.append(tuple(coords))
    assert len(out)==26
    return out


def remaining_core(radius):
    # One nonuniform obstruction in the copy of Z/21 with direction (1,7).
    p,d=(6,0),(16,0)
    m=21
    D=lcm(168,132,12,10000,m,radius.denominator)
    r=int(radius*D)
    x,y=physical(p,D)
    a,b=physical(d,D)
    core={0,5,7,9,10,12,13,15}
    for k in core-{0}:
        u,v=(x+k*(D//m))%D,(y+7*k*(D//m))%D
        if not safe_old(u,v,D,r) or torus_gap(u,v,a,b,D)<=2*r:
            return None
    # At the largest height, the displayed midpoint row is impossible.
    rows=[]
    for middle in sorted(core):
        left=next(t for t in sorted(core) if t!=middle and (2*middle-t)%m in core)
        right=(2*middle-left)%m
        assert left!=right and (left+right-2*middle)%m==0
        rows.append((middle,left,right))
    return rows


def run(max_m,radius):
    exchanges=parse_exchanges()
    mult=Counter((z,d) for p,s,d in exchanges for z in (p,s))
    ans={}
    for m in range(3,max_m+1,2):
        D=lcm(168,132,12,10000,m,radius.denominator)
        r=int(radius*D)
        all_lines=list(lines(m))
        for p,d in mult.keys()-ans.keys():
            x,y=physical(p,D)
            a,b=physical(d,D)
            ok=set()
            for i,j in product(range(m),repeat=2):
                u,v=(x+i*(D//m))%D,(y+j*(D//m))%D
                if safe_old(u,v,D,r) and torus_gap(u,v,a,b,D)>2*r:
                    ok.add((i,j))
            for g,line in all_lines:
                klist=[k for k,t in enumerate(line) if k and t in ok]
                if len(klist)>=(m+1)//2:
                    ans[p,d]=(m,g,klist)
                    break
    print("radius",radius,"orders 3..",max_m,"incidences",sum(mult.values()),"distinct",len(mult))
    print("ruled out distinct",len(ans),"with multiplicity",sum(mult[k] for k in ans))
    print("exchanges by number of excluded additions",dict(Counter(
        int((p,d) in ans)+int((s,d) in ans) for p,s,d in exchanges)))
    for (p,d),(m,g,klist) in sorted(ans.items()):
        print("p",p,"donor",d,"m",m,"generator",g,"retained multiples",klist)
    print("surviving incidences",sorted(set(mult)-set(ans)))
    fallback=remaining_core(radius)
    residual=set(mult)-set(ans)
    if fallback:
        residual.discard(((6,0),(16,0)))
        print("additional closed core through (6,0) with donor (16,0), m=21 in direction (1,7); rows",fallback)
    print("still surviving (with multiplicity)",sum(mult[k] for k in residual))
    if max_m>=87 and radius==F(1,10000):
        assert len(mult)==27 and len(ans)==26 and sum(mult[k] for k in ans)==49
        assert not residual
    return ans


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--max-order",type=int,default=87)
    parser.add_argument("--radius",type=F,default=F(1,10000))
    args=parser.parse_args()
    if args.radius<=0 or args.max_order<3:
        parser.error("a positive radius and order at least three are required")
    run(args.max_order,args.radius)
