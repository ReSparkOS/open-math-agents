"""Independent referee for every obstruction, and completeness through modulus 16.

Mark all supersets of certified bad masks. For each maximal unmarked mask,
produce an integer primal height by an LP and check it with integer arithmetic.
Downward closure then verifies every remaining subset. No peeling or
stationary-flow code from the generator is used.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


def symmetry(m,S):
    return {sum(1<<((sign*i+s)%m) for i in S) for s in range(m) for sign in (-1,1)}


def rows(m,S):
    for y in S:
        for d in range(1,m//2+1):
            a,b=(y-d)%m,(y+d)%m
            if a in S and b in S:
                yield a,y,b


def primal(m,S):
    pts=sorted(S)
    ix={v:i for i,v in enumerate(pts)}
    inequalities=list(rows(m,S))
    if not inequalities:
        return
    mat=np.zeros((len(inequalities),len(S)))
    rhs=[]
    for j,(a,y,b) in enumerate(inequalities):
        mat[j,ix[y]]+=2
        mat[j,ix[a]]-=1
        mat[j,ix[b]]-=1
        rhs.append(-int(a!=b))
    result=linprog(np.zeros(len(S)),A_ub=mat,b_ub=rhs,bounds=(0,None))
    assert result.success
    rat=[Fraction(float(x)).limit_denominator(1000000) for x in result.x]
    scale=math.lcm(*(r.denominator for r in rat))
    h={x:int(scale*r) for x,r in zip(pts,rat)}
    assert all(h[a]+h[b]-2*h[y]>=int(a!=b) for a,y,b in inequalities)


def verify(rec):
    m=rec["m"]
    bad=bytearray(1<<m)
    family=Counter()
    for item in rec["records"]:
        mask=item["mask"]
        S={j for j in range(m) if mask>>j&1}
        orb=symmetry(m,S)
        assert mask==min(orb) and len(orb)==item["orbit"]
        assert not any(bad[i] for i in orb)
        coefficient=Counter()
        positive=0
        for a,y,b,w in item["dual"]:
            assert type(w) is int and w>0 and {a,y,b}<=S and (a+b-2*y)%m==0
            coefficient[a]+=w; coefficient[y]-=2*w; coefficient[b]+=w
            positive+=w*(a!=b)
        assert positive>0 and not any(coefficient.values()) and set(coefficient)==S
        family[item["family"]]+=1
        for other in orb:
            bad[other]=1
    assert bad.count(1)==rec["minimal_total"] and sum(family.values())==rec["classes"]
    # Boolean upward zeta transform.
    for j in range(m):
        bit=1<<j
        for mask in range(1<<m):
            if mask&bit:
                bad[mask]|=bad[mask^bit]
    for item in rec["records"]:
        mask=item["mask"]
        assert not any(bad[mask^(1<<j)] for j in range(m) if mask>>j&1)
    seen=set(); checked=0
    for mask in range(1<<m):
        if bad[mask] or mask in seen:
            continue
        S={j for j in range(m) if mask>>j&1}
        if any(not bad[mask|(1<<j)] for j in range(m) if j not in S):
            continue
        primal(m,S)
        seen.update(symmetry(m,S))
        checked+=1
    largest=max(mask.bit_count() for mask in range(1<<m) if not bad[mask])
    assert largest==rec["maximum"]==m//2+1
    return checked


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("file",type=Path)
    cases=[json.loads(line) for line in p.parse_args().file.read_text().splitlines()]
    assert [r["m"] for r in cases]==list(range(1,17))
    totals=[verify(rec) for rec in cases]
    print("PASS. Minimal bad subsets:",sum(r["minimal_total"] for r in cases),
          "dihedral classes:",sum(r["classes"] for r in cases),
          "maximal good classes checked:",sum(totals),
          "subsets covered:",sum(1<<r["m"] for r in cases))
