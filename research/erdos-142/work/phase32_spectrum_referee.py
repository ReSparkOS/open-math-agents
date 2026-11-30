"""Independent table enumeration and mixed-prime graph checks; Python standard library."""
from collections import Counter
from itertools import product
from math import isqrt


def spec(f,p,modular=True):
    q=len(f)
    out={f[i]+f[j]-2*f[(i+j)*((q+1)//2)%q] for i in range(q) for j in range(i)}
    return {a%p for a in out} if modular else out


def orbit(s,p):
    return min(tuple(sorted(a*x%p for x in s)) for a in range(1,p))


def brute(q,p):
    # Domain affine precomposition plus a vertical affine transformation let
    # two inputs with unequal labels be set to 0,1 with labels 0,1.
    best=p
    orbits=set()
    for rest in product(range(p),repeat=q-2):
        s=spec((0,1,*rest),p)
        if 0 in s or len(s)>best:
            continue
        if len(s)<best:
            best=len(s)
            orbits.clear()
        orbits.add(orbit(s,p))
    print("independent raw tables, q",q,"p",p,"minimum",best,"multiplicative orbits",sorted(orbits))
    return best,orbits


def small_graph():
    a=(0,5,0,7,7)
    b=(0,1,0,1,1,-1,0)
    assert spec(a,11)=={1,2,4,7} and spec(b,11,False)=={-2,-1,1,2,3}
    vals={(x,y):(a[x]+8*b[y])%11 for x in range(5) for y in range(7)}
    rows=0
    for x,y in vals:
        for u,v in vals:
            if (x,y)!=(u,v):
                z=((2*u-x)%5,(2*v-y)%7)
                assert (vals[x,y]-2*vals[u,v]+vals[z])%11
                rows+=1
    assert {8,0,3}<=set(vals.values())
    print("F5 x F7 -> F11, graph size",len(vals),"verified proper ordered domain rows",rows,
          "image",sorted(set(vals.values())))
    m,os=brute(7,11)
    assert m==5 and os=={orbit(spec(b,11),11)}
    s=spec(b,11)
    assert all(s & {(-c*x)%11 for x in s} for c in range(1,11))
    print("F7 x F7 -> F11 cannot use a separable scalar graph; every possible optimal-orbit pairing intersects.")


def mixed_large():
    def prime(n):
        return n>2 and all(n%i for i in range(2,isqrt(n)+1))
    p=2**32-5
    qs=tuple(sorted((q for q in range(p-100,p) if prime(q)),reverse=True)[:2])
    assert len(qs)==2 and prime(p)
    w=(max(qs).bit_length()+3)//4
    B=2**w
    R=3**4
    d=len(qs)
    bound=R**d*(1+2*d*(3*(B//2-1)**2+(B-1)**2))
    assert bound<p
    def f(xs):
        total=0
        for i,(x,q) in enumerate(zip(xs,qs)):
            assert 0<=x<q
            tag=2*x//q
            E=0
            for j in range(4):
                u=(x//(B**j))%B
                if j<3:
                    bit,u=divmod(u,B//2)
                    tag+=3**(j+1)*bit
                E+=u*u
            total+=R**i*tag+R**d*E
        return total
    labels=tuple(f((i,0)) for i in (0,1,B+1))
    assert labels==(0,R**d,2*R**d)
    print("unequal near-prime inputs",qs,"output",p,"dimension",d,"bound",bound,
          "proper arithmetic progression in labels",labels)


def extract():
    q,p=7,101
    f=(0,1,0,1,1,-1,0)
    s=spec(f,p)
    h=(p-2)//(4*len(s))+1
    avoid={j%p for j in range(-2*(h-1),2*h-1)}
    a=next(a for a in range(1,p) if not ({a*v%p for v in s}&avoid))
    best=()
    for start in range(p):
        domain=tuple(i for i,y in enumerate(f) if (a*y-start)%p<h)
        assert all((2*b-c)%q not in domain for b in domain for c in domain if b!=c)
        if len(domain)>len(best):best=domain
    assert len(best)*p>=q*h and (p+h-1)//h<=4*len(s)+1
    print("interval extraction at q",q,"p",p,"s",len(s),"multiplier",a,
          "length",h,"largest extracted set",best)


if __name__=="__main__":
    for q,p in ((5,7),(5,11),(5,13),(5,17)):
        brute(q,p)
    small_graph()
    mixed_large()
    extract()
