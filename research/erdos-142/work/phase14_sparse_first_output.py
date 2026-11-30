"""Exact arithmetic and independent small-set checks for an equal-fibre obstruction."""
from collections import defaultdict
from itertools import combinations, product
from math import isqrt


def floor_root(n, k):
    if n < 2: return n
    x=1 << ((n.bit_length()+k-1)//k)
    while True:
        y=((k-1)*x+n//x**(k-1))//k
        if y>=x:
            assert x**k<=n<(x+1)**k
            return x
        x=y


def ceil_div(x,y):
    return (x+y-1)//y


def cantor(j):
    v=0; place=1
    while j:
        v+=(j%2)*place
        place*=3
        j//=2
    return v


def check_full_parameters(ell):
    # Lucas--Lehmer, with trial primality of the exponent.
    assert all(ell%d for d in range(2,isqrt(ell)+1))
    p=2**ell-1
    residue=4
    for _ in range(ell-2):
        x=residue*residue-2
        residue=(x&p)+(x>>ell)
        if residue>=p:residue-=p
    assert residue==0
    q=p**64; colors=2**64*(64*(p-1)**2+1)
    H=3**(colors.bit_length())  # capacity >= colors+1
    W0=(2*p)**32; W=2*p*W0
    Y=ceil_div(p**32,32*(p-1)**2+1)
    d=floor_root(p//2,64)//2
    B=ceil_div(d**64,64*(d-1)**2+1)
    assert 2*(2*d)**64 < p
    K=Y*B
    L=floor_root((K**4-1)//(4000*p)**2,3)+1
    t=floor_root(K**4//(4000**2*L**3),2)
    group=p*(p-1)
    r=group*(q//(colors*group)-p)
    assert r>0 and r+p*group<=q//colors
    assert L>=8*W*H and t in (p-1,p)
    assert t<=p<=2*t
    assert min((L+1)//2-p,L//2)>=t
    assert 16*K*p <= B*L               # selected density >=16 times baseline
    assert r*L**4*48000000 >= q*K**4     # required number of residues
    assert q*K**4 >= 2**100*L**4         # nonvacuous at this prime
    assert (2*t-1)*(floor_root(L-1,2)+1) < 6*W
    if ell==9689:
        assert B**18 * p >= 2**200 * p**18   # beta^9 sqrt(p) >=2^100
    print("full exponent",ell,"parameter checks: radix bit length",d.bit_length(),"t=p offset",t-p,
          "floor(log2 L)",L.bit_length()-1,"floor(log2 |R|)",r.bit_length()-1,
          "floor(log2 q delta^4)",(q*K**4//L**4).bit_length()-1)


def check_toy():
    # The finite toy tests actual set membership; its size is below the
    # theorem's t>=1 scale, which is tested separately above.
    p=5; n=5; q=3**n
    classes=defaultdict(list)
    for word in product(range(3),repeat=n):
        i=sum(x*3**j for j,x in enumerate(word))
        classes[tuple(x==2 for x in word)].append(i)
    largest=sorted(classes.pop((False,)*n))
    groups=[largest[:20],largest[20:],*classes.values()]
    assert all((2*y-x)%q not in G for G in groups for x in G for y in G if x!=y)
    B=(0,1); Y=(0,1)
    W=2*p*2
    orbit=[sorted({(a*b+c)%p for b in B}) for a in range(1,p) for c in range(p)]
    A=set(); fibers={}
    for c,G in enumerate(groups):
        for h,i in enumerate(G):
            b=orbit[h%len(orbit)] if c==0 else B
            f={8*W*cantor(c)+2*(2*p*y+x) for y in Y for x in b}
            fibers[i]=f; A.update(q*u+i for u in f)
    assert len(fibers)==q and {len(v) for v in fibers.values()}=={4}
    assert all((a+b)%2 or (a+b)//2 not in A for a,b in combinations(A,2))
    chunk=set(range(0,2*p,2))
    assert {i for i,f in fibers.items() if f&chunk}==set(groups[0])
    assert {len(chunk&fibers[i]) for i in groups[0]}=={2}
    assert all(sum(2*j in fibers[i] for i in groups[0])==8 for j in range(p))
    assert all(sum(2*j in fibers[i] and 2*k in fibers[i] for i in groups[0])==2
               for j,k in combinations(range(p),2))
    print("direct toy check",q,"rows,",len(A),"points,",len(groups[0]),"selected rows")


if __name__=='__main__':
    check_toy()
    check_full_parameters(521)
    check_full_parameters(9689)
