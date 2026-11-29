"""Exhaust all half-density unions of equal cells on the indicated even sizes.

For a rejected footprint its entire translated refinement by four is checked
directly as a midpoint core. For an accepted footprint the canonical height
is checked on the same grid, including ties at antipodal points.
"""
from itertools import combinations
import sys


def classify(n):
    q=4*n
    full=(1<<n)-1
    accepted={}
    # b=0,n/2 cover a single semicircle. Other b give two intervals.
    for b in range(n//2+1):
        for origin in range(n):
            for sign in (1,-1):
                word=0
                for j in range(n):
                    x=sign*(2*j+1-2*origin)%(2*n)
                    if 0<x<2*b or n<x<2*n-2*b:
                        word|=1<<j
                accepted[word]=(origin,sign)
    proved,rejected=0,0
    for indices in combinations(range(n),n//2):
        word=sum(1<<j for j in indices)
        pts={i for i in range(q) if word>>(i//4)&1}
        if word in accepted:
            origin,sign=accepted[word]
            heights={j:(q-(sign*(2*j+1-8*origin)%q))**2 for j in pts}
            for p in pts:
                for x in pts:
                    z=(2*p-x)%q
                    if z in pts:
                        gap=heights[x]+heights[z]-2*heights[p]
                        assert gap>=0 and (x==z or gap>0)
            proved+=1
        else:
            for p in pts:
                assert any(x!=(z:=(2*p-x)%q) and z in pts for x in pts)
            rejected+=1
    assert proved==len(accepted)
    return proved,rejected


if __name__=='__main__':
    bounds=list(map(int,sys.argv[1:])) or list(range(4,19,2))
    yes=no=0
    for n in bounds:
        assert n>0 and n%2==0
        a,b=classify(n)
        print(n,'coarse cells:',a,'height witnesses,',b,'refined cores',flush=True)
        yes+=a
        no+=b
    print('PASS',yes,'height witnesses and',no,'full refined cores.')
