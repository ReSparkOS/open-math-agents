"""Exact finite checks of the count variance, including row-dependent changes of coordinates."""
from fractions import Fraction
from itertools import combinations

def masks(p, base):
    assert all((x+z-2*y) % p for x,z in combinations(base,2) for y in base)
    return [sum(1 << x for x in range(p) if (a*x+b) % p in base)
            for a in range(1,p) for b in range(p)]

def verify(p, base):
    rows=masks(p, base)
    k=len(base)
    # A second coarse bucket uses a different affine chart and the same full orbit.
    changed=[sum(((row >> ((3*x+1) % p)) & 1) << x for x in range(p)) for row in rows]
    assert sorted(changed)==sorted(rows)
    for q in range(1,1<<p):
        s=q.bit_count()
        values=[(row&q).bit_count() for row in rows]
        assert sum(values)*p==len(rows)*s*k
        total=sum((p*v-s*k)**2 for v in values)
        assert total==p*s*(p-s)*k*(p-k)
        # A nonconstant coarse filter, chosen after looking at the individual row counts.
        high=[p*v-s*k for v in values if p*v>s*k]
        f=len(high)
        assert len(rows)*sum(high)**2 <= f*(len(rows)-f)*total
    print('prime',p,'base size',k,'affine rows',len(rows),'nonempty targets',(1<<p)-1)

if __name__=='__main__':
    for p,b in ((7,{0,1,3}),(11,{0,1,3,4}),(13,{0,1,3,9})):
        verify(p,b)

