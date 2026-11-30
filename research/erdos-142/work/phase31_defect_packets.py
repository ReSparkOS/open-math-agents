"""Construct and check sparse-carry integer progressions. Requires Python 3 only."""
from functools import lru_cache
from math import isqrt
from collections import Counter

@lru_cache(None)
def four_squares(n):
    pairs={}
    for a in range(isqrt(n)+1):
        for b in range(isqrt(n-a*a)+1):
            pairs[a*a+b*b]=(a,b)
    for s,p in pairs.items():
        if n-s in pairs:return p+pairs[n-s]
    raise AssertionError("four-square theorem")

def finish(q,prefix,k):
    """Finish a positive k-vector, after <=k-11 supplied small square roots."""
    assert 33<=q and 11<=k<=2*q-25 and len(prefix)<=k-11
    steps=prefix+[1]*(k-4-len(prefix))
    need=2*q-4-sum(t*t for t in steps)
    j=next(j for j in range(8) if (need-3*j)%8==4)
    assert need-3*j>=4
    for i in range(j):steps[len(prefix)+i]=2
    a,b,c,d=four_squares((need-3*j)//4)
    steps.extend(map(abs,(a+b+c+d,a-b+c-d,a+b-c-d,a-b-c+d)))
    assert len(steps)==k and min(steps)>0 and sum(x*x for x in steps)==2*q-4
    return steps

def encode(q,row):
    out=0
    for x in row:
        assert 0<=x<q
        out=q*out+x
    return out

def words(q, t, u, b, c):
    X=(0,q-2);Y=(0,q-1);Z=(1,0)
    flip=lambda a:tuple(q-1-x for x in a)
    x=list(X+Z+flip(X)+flip(Z))
    y=list(Y+Y+flip(Y)+flip(Y))
    z=list(Z+X+flip(Z)+flip(X))
    for h,v in zip(t,b,strict=True):
        x.append(v-h);y.append(v);z.append(v+h)
    for h,v in zip(u,c,strict=True):
        x.append(v+h);y.append(v);z.append(v-h)
    return x,y,z

def check(q,k,export=False):
    t=finish(q,[],k)
    x,y,z=words(q,t,t,t,t)
    word=[x,y,z]
    d=len(x)
    E=[sum(t*t for t in s) for s in word]
    assert len(set(E))==len(set(map(sum,word)))==1
    assert [sum(2*j>=q for j in s) for s in word]==[4,4,4]
    num=[encode(q,s) for s in word]
    assert num[0]+num[2]==2*num[1] and num[0]!=num[2]
    dist=lambda v,w:sum(a!=b for a,b in zip(v,w,strict=True))
    assert [dist(x,z),dist(x,y),dist(z,y)]==[d,d-2,d-2]
    assert sum(a+c!=2*b for a,b,c in zip(x,y,z,strict=True))==8
    carry=0;active=0
    for a,b,c in reversed(list(zip(x,y,z))):
        residue=a+c-2*b+carry
        assert residue%q==0
        carry=residue//q
        active+=carry!=0
    assert carry==0 and active==4
    if export:
        print("q =",q,"d =",d,"digit sum",sum(y),"squared norm",E[0])
        for name,s in zip("XYZ",word):print(name,s)
        print("integer endpoints and midpoint",num[0],num[1],num[2])

if __name__=='__main__':
    count=0
    for q in range(33,102):
        for k in range(11,2*q-24):
            check(q,k);count+=1
    print(count,"complete radix and length cases checked.")
    check(41,11,True)
