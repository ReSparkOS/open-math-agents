"""Exact checks for the separated-hole construction and periodic optimal caps."""
from fractions import Fraction as F
from itertools import combinations


def potential(x, holes):
    return x*(x-1)//2-3*sum(max(0,x-z) for z in holes)


def spread(table):
    return max(table.values())-min(table.values())


def check_rows(table, ends):
    left,right=ends
    for x in table:
        tight=False
        for d in range(1,min(x-left,right-x)+1):
            if x-d in table and x+d in table:
                gap=table[x-d]+table[x+d]-2*table[x]
                assert gap>=1
                if d<=2 and gap==1:
                    tight=True
        assert tight or x in ends


def periodic(q,K):
    T=q*K-1
    table={}
    for x in range(-T,T+1):
        if x%q:
            r=x%q
            value=F((q-3)*x*x+3*r*(r-q),2*q)
            assert value.denominator==1
            table[x]=value.numerator
    check_rows(table,(-T,T))
    cap=F((q-3)*K*(q*K-2),2)
    assert table[-T]==table[T]==max(table.values())
    assert spread(table)==cap and min(table.values())==-1
    return cap


def irregular():
    count=0
    for M in range(6,23):
        # The first/last three retained sites simplify the boundary condition.
        for k in range(1+(M-2)//4):
            for H in combinations(range(3,M-2),k):
                if any(v-u<4 for u,v in zip(H,H[1:])):
                    continue
                B=set(range(M+1))-set(H)
                F0,FM=potential(0,H),potential(M,H)
                real={x:potential(x,H)-F((M-x)*F0+x*FM,M) for x in B}
                check_rows(real,(0,M))
                assert max(real.values())==0
                count+=1
    return count


if __name__=="__main__":
    print("irregular masks with all rows and sharp exit comparison:",irregular())
    for q in range(4,23):
        for K in range(1,8):
            periodic(q,K)
    print("periodic masks checked:",19*7)
    print("sample optimal integer spans for K=3:",[(q,int(periodic(q,3))) for q in (4,5,7,10)])
