"""Exact finite checks for histogram calibration and the exponent LP."""
from fractions import Fraction as F
from itertools import product
from collections import Counter

S = 3
DIAG = [(i,i,i) for i in range(S)]
MIX = [(1,0,2),(0,1,2),(0,2,1)]
TYPES = DIAG + MIX


def vector(t):
    i,j,k = t
    return tuple(int(i==a)+int(k==a)-2*int(j==a) for a in range(S))


def dot(v,w):
    return sum(x*y for x,y in zip(v,w))


def calibration(mixed):
    if sum(mixed)<0:
        assert tuple(sum(vector(t)[a] for t in MIX) for a in range(S))==(0,0,0)
        return False
    mean=F(sum(mixed),3)
    d=tuple((mean-x)/3 for x in mixed)
    assert all(dot(vector(t),d)<=floor for t,floor in zip(TYPES,(0,0,0,*mixed)))
    return True


def exponent_lp():
    target=(3,2,1)
    p=tuple(F(x,6) for x in target)
    beta=(1,F(1,2),1,0,0,F(1,2))
    b=(1,F(1,2),-1)
    d=(F(1,3),F(1,6),-F(1,2))
    for t,cap in zip(TYPES,beta):
        assert b[t[1]] + dot(vector(t),d)<=cap
    costs=[]
    for mixed in product(*(range(n+1) for n in target)):
        q=tuple(F(n-v,6) for n,v in zip(target,mixed))+tuple(F(v,6) for v in mixed)
        if any(sum(m*vector(t)[i] for m,t in zip(q,TYPES)) for i in range(S)):
            continue
        costs.append(dot(q,beta))
    assert min(costs)==dot(p,b)==F(1,2)
    assert dot(p,(0,0,F(1,2)))==F(1,12)
    return min(costs)


def three_arcs():
    rowtypes=[t for t in product(range(3),repeat=3) if (t[0]+t[2]-2*t[1])%5==0]
    assert rowtypes==[(0,0,0),(0,1,2),(1,1,1),(2,1,0),(2,2,2)]
    balanced=0
    for rows in product(rowtypes,repeat=6):
        l,m,r=map(Counter,zip(*rows))
        if l==m==r:
            assert all(a==b==c for a,b,c in rows)
            balanced+=1
    return balanced


if __name__=="__main__":
    verdicts=Counter(calibration(floors) for floors in product(range(-3,4),repeat=3))
    print("calibration instances",sum(verdicts.values()),"offsets",verdicts[True],
          "negative circulations",verdicts[False])
    print("synthetic exponent table, full type optimum",exponent_lp(),"middle-only",F(1,12))
    print("six-coordinate three-arc example, balanced label assignments",three_arcs())

