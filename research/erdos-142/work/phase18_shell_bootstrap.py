"""Integer verification of the cyclic one-energy counterexample."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement


def cyclic_example(j):
    q=2**j
    size=q**3
    order=size-1
    # Find a polynomial for which the residue x cycles through every nonzero
    # bit vector of length 3j. This simultaneously certifies primitiveness.
    for poly in range(size+1,2*size,2):
        powers=[]
        a=1
        while True:
            powers.append(a)
            a*=2
            if a>=size:
                a^=poly
            if a==1:
                break
        if len(powers)==order:
            break
    pos={a:i for i,a in enumerate(powers)}
    assert len(pos)==order
    field=[0]+powers[::order//(q-1)]
    A={pos[2^t] for t in field}
    triples={sum(t)%order for t in combinations_with_replacement(A,3)}
    assert len(A)==q and len(triples)==q*(q+1)*(q+2)//6
    delta=Counter((a-b)%order for a in A for b in A)
    S=set(delta)
    assert len(S)==q*q-q+1 and all(v==1 for a,v in delta.items() if a)
    rep=Counter((s+a)%order for s in S for a in A)
    assert all(rep[y]==q for y in A)
    assert all(v<=2 for y,v in rep.items() if y not in A)
    E=sum(v*v for v in rep.values())
    assert E==3*q**3-5*q*q+3*q
    M1=F(order*E,len(S)**2*q*q)
    lower=F(order,len(S))
    assert M1<4 and lower>=q
    return order,q,M1,lower


if __name__=="__main__":
    for j in (2,3,4):
        print("order, |A|, one retained energy, certified spectral lower bound:",
              cyclic_example(j))
