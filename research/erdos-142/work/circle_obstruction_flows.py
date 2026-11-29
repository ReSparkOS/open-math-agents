"""Enumerate all inclusion-minimal cyclic height obstructions, modulo the dihedral group."""
import argparse
import json
import math
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def points(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask-=bit


def orbit(m, mask):
    full=(1<<m)-1
    reflected=sum(1<<(-x%m) for x in points(mask))
    return {((v<<k)|(v>>(m-k))) & full for k in range(m) for v in (mask,reflected)}


def all_status(m):
    # A fibre can be assigned the highest remaining height exactly when no
    # distinct endpoints among the remaining points reflect about that fibre.
    good=bytearray(1<<m)
    good[0]=1
    fibres={y:sum(1<<z for z in range(m) if (2*z-2*y)%m==0) for y in range(m)}
    pairs={y:[(1<<x)|(1<<z) for x,z in combinations(range(m),2) if (x+z-2*y)%m==0]
           for y in range(m)}
    for mask in range(1,1<<m):
        for y in points(mask):
            if all(mask&p != p for p in pairs[y]):
                good[mask]=good[mask & ~fibres[y]]
                break
    return good


def stationary(adjacency):
    """Solve 2p=Aᵀp on a closed communicating class using exact rational arithmetic."""
    n=len(adjacency)
    rows=[[Fraction(2*(i==j)-adjacency[j].count(i)) for j in range(n)]+[Fraction(0)]
          for i in range(n-1)]
    rows.append([Fraction(1)]*(n+1))
    for j in range(n):
        k=next(k for k in range(j,n) if rows[k][j])
        rows[j],rows[k]=rows[k],rows[j]
        pivot=rows[j][j]
        rows[j]=[v/pivot for v in rows[j]]
        for i in range(n):
            if i!=j and rows[i][j]:
                a=rows[i][j]
                rows[i]=[u-a*v for u,v in zip(rows[i],rows[j])]
    p=[row[-1] for row in rows]
    assert min(p)>0 and sum(p)==1
    return p


def dual(m, mask):
    S=list(points(mask))
    # Prefer the transparent regular-polygon dual when it is available.
    for step in range(1,m):
        if len(S)==m//math.gcd(m,step) and len(S)>=3 and all((x+step)%m in S for x in S):
            return "regular_polygon", [[(y-step)%m,y,(y+step)%m,1] for y in S]
    fibres=defaultdict(list)
    for y in S:
        fibres[2*y%m].append(y)
    choices={}
    for c,members in fibres.items():
        a,b=next((a,b) for a,b in combinations(S,2) if (a+b)%m==c)
        choices[c]=(a,members[0],b)
    successors={c:[2*a%m,2*b%m] for c,(a,_,b) in choices.items()}
    reachable={}
    for c in fibres:
        visited={c}
        frontier=[c]
        while frontier:
            for z in successors[frontier.pop()]:
                if z not in visited:
                    visited.add(z)
                    frontier.append(z)
        reachable[c]=sorted(visited)
    closed=min(reachable.values(),key=lambda r:(len(r),r))
    index={c:j for j,c in enumerate(closed)}
    p=stationary([[index[k] for k in successors[c]] for c in closed])
    terms=[(*choices[c],t) for c,t in zip(closed,p)]
    balance=Counter()
    for a,y,b,t in terms:
        balance[a]+=t;balance[b]+=t;balance[y]-=2*t
    tied=False
    for members in fibres.values():
        if len(members)==2:
            u,v=members
            assert balance[u]+balance[v]==0
            if balance[u]:
                a,y=(v,u) if balance[u]>0 else (u,v)
                terms.append((a,y,a,abs(balance[u])/2))
                tied=True
    scale=math.lcm(*(t.denominator for *_,t in terms))
    rows=[[a,y,b,int(t*scale)] for a,y,b,t in terms]
    divisor=math.gcd(*(w for *_,w in rows))
    for row in rows:
        row[3]//=divisor
    family=("uniform" if len(set(p))==1 else "weighted")+("_with_ties" if tied else "_no_ties")
    return family,rows


def enumerate_modulus(m):
    good=all_status(m)
    seen=set()
    records=[]
    for mask in range(1,1<<m):
        if good[mask] or mask in seen or any(not good[mask^(1<<j)] for j in points(mask)):
            continue
        orb=orbit(m,mask)
        seen.update(orb)
        family,rows=dual(m,mask)
        records.append(dict(mask=mask,orbit=len(orb),family=family,dual=rows))
    return dict(m=m,maximum=max(x.bit_count() for x,v in enumerate(good) if v),
                minimal_total=len(seen),classes=len(records),records=records)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    with args.output.open("w",encoding="utf-8",newline="\n") as out:
        for m in range(1,17):
            rec=enumerate_modulus(m)
            print(json.dumps(rec,separators=(",",":")),file=out)
            print(m,rec["maximum"],rec["minimal_total"],rec["classes"],
                  dict(Counter(r["family"] for r in rec["records"])),flush=True)
