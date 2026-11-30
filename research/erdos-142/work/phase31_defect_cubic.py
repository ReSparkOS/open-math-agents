"""A four-carry example with equal linear, quadratic and cubic digit moments."""
from fractions import Fraction as F
from math import isqrt
from phase31_defect_packets import four_squares, words, encode

def construct(q,k):
    assert q>=4096 and 43<=k<=q
    v=q//2+2
    R=q+v-3
    W=((q-1)*(q-2)+v*(v-1))//2
    assert 2*W==(q-1)*(q-2)+v*(v-1)
    b0,extra=divmod(W,R)
    assert F(2,5)*q<F(W,R)<F(7,16)*q
    step=[1]*(k-4)
    t=R-k+4
    j=next(a for a in range(8) if (t-3*a)%8==4)
    step[:j]=[2]*j
    a,b,c,d=four_squares((t-3*j)//4)
    step.extend(map(abs,(a+b+c+d,a-b+c-d,a+b-c-d,a-b-c+d)))
    assert sum(s*s for s in step)==R and min(step)>0 and step.count(1)>=32
    center=[b0]*k
    for i,s in enumerate(step):
        if s==1:
            add=min(extra,q//16-2)
            center[i]+=add
            extra-=add
    assert extra==0 and sum(b*s*s for b,s in zip(center,step))==W
    X,Y,Z=words(q,step,step,center,center)
    for row in (X,Y,Z):
        for i in (4,6):row[i]-=q-1-v
        assert sum(2*x>=q for x in row)==4 and all(0<=x<q for x in row)
    assert [sum(a!=b for a,b in zip(U,V)) for U,V in ((X,Z),(X,Y),(Z,Y))]==[2*k+8,2*k+6,2*k+6]
    assert encode(q,X)+encode(q,Z)==2*encode(q,Y) and X<Y<Z
    for r in (1,2,3):
        assert len({sum(d**r for d in row) for row in (X,Y,Z)})==1
    assert sum(x+z!=2*y for x,y,z in zip(X,Y,Z))==8
    carry=0
    nonzero=0
    for x,y,z in zip(reversed(X),reversed(Y),reversed(Z),strict=True):
        carry,remainder=divmod(x+z-2*y+carry,q)
        assert not remainder
        nonzero+=carry!=0
    assert carry==0 and nonzero==4
    return X,Y,Z

if __name__=='__main__':
    count=0
    for q in range(4096,4128):
        for k in (43,44,59,80,q//3):
            construct(q,k);count+=1
    X,Y,Z=construct(4096,43)
    print(count,"cubic packets checked in full.")
    print("q=4096, length",len(Y),"digit moments",*[sum(x**r for x in Y) for r in (1,2,3)])
