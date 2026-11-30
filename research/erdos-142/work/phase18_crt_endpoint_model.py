"""Check cyclic endpoint product identities with exact rational Fourier data.

Run: python work/phase18_crt_endpoint_model.py
Requires only the Python standard library.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod


def multiply(first,second,M):
    out={}
    for u,a in first.items():
        for v,b in second.items():
            j=(u+v)%M
            out[j]=out.get(j,0)+a*b
    return {j:t for j,t in out.items() if t}


def product_weights(M,steps,t):
    # Fourier coefficients of the pointwise Riesz product (1+t phi_i).
    out={0:Q(1)}
    for r in steps:
        poly={0:Q(1)}
        for k in (-2,-1,1,2):
            poly[(r*k)%M]=t
        out=multiply(out,poly,M)
    return out


def verify(M,steps,digits):
    for exps in product(digits,repeat=len(steps)):
        if any(exps): assert sum(a*b for a,b in zip(exps,steps))%M
    d=len(steps)
    m=16
    s,v=Q(1,m),Q(1,8)
    F=product_weights(M,steps,-s)
    G=product_weights(M,steps,v)
    rf={j:t*t for j,t in F.items()}
    rg={j:t*t for j,t in G.items()}
    assert rf==product_weights(M,steps,s*s)
    assert rg==product_weights(M,steps,v*v)
    H={j:t*rg[j] for j,t in rf.items()}
    assert H==product_weights(M,steps,s*s*v*v)
    assert sum(H.values())==(1+4*s*s*v*v)**d
    assert sum(t*t*F.get((-2*j)%M,0) for j,t in F.items())==(1-2*s**3)**d
    assert sum(t*t*F.get((2*j)%M,0) for j,t in F.items())==(1-2*s**3)**d
    rf2=multiply(rf,rf,M)
    moment=sum(t*rg.get((-j)%M,0) for j,t in rf2.items())
    assert moment==(1+8*s*s*v*v+4*s**4+6*s**4*v*v)**d
    # Local mean and variance of phi and mean under the good-set tilt.
    phi={k%M:Q(1) for k in (-2*steps[0],-steps[0],steps[0],2*steps[0])}
    assert multiply(phi,phi,M)[0]==4
    assert multiply(multiply(phi,phi,M),phi,M)[0]==6
    tilt=Q(1,17)
    model=product_weights(M,steps,tilt)
    assert sum(t*t for t in model.values())==(1+4*tilt**2)**d
    for j in steps:
        assert sum(model[(k*j)%M] for k in (-2,-1,1,2))==4*tilt
    print(f"order {M}, frequencies {steps}: resonance, AP, correlation and tilted moments verified")


if __name__=="__main__":
    for primes in [(11,), (13,), (17,), (11,13),(11,13,17)]:
        M=prod(primes)
        verify(M,[M//p for p in primes],range(-8,9))
    M=next(p for p in range(65**2+1,2*65**2) if all(p%k for k in range(2,isqrt(p)+1)))
    verify(M,[1,65],range(-16,17))
    # Use the theorem's exact base at m=16 for a two-coordinate restriction.
    # Lucas-Lehmer checks the ambient prime independently of external packages.
    M=2**61-1
    residue=4
    for _ in range(61-2):
        residue=(residue*residue-2)%M
    assert residue==0
    base=100*16**2
    assert M>base**3
    verify(M,[1,base],range(-16,17))
    print("local second and third Fourier moments of phi equal 4 and 6")
