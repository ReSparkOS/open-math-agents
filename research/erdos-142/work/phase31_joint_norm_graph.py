"""Explicit separable graph checks. No packages required; run with Python 3.10+."""
from itertools import product
from math import isqrt, log2, sqrt
from random import Random


def parameters(p):
    width = (p.bit_length()+3)//4
    radix = 1 << width
    return width, radix


def tag_bound(p, d, split_top):
    """One plus a strict upper bound on twice the largest possible output."""
    _, radix = parameters(p)
    m = radix//2
    count = 5 if split_top else 4
    norm = 4*(m-1)**2 if split_top else 3*(m-1)**2+(radix-1)**2
    return 3**(count*d)*(1+2*d*norm)


def coord(p, x, split_top):
    assert 0 <= x < p
    width,radix = parameters(p)
    bits = [2*x//p]
    norm = 0
    for i in range(4):
        digit = (x >> (i*width)) % radix
        if i < 3 or split_top:
            bit,digit = divmod(digit, radix//2)
            bits.append(bit)
        norm += digit**2
    return sum(bit*3**i for i,bit in enumerate(bits)), norm


def scalar(p, xs, split_top=True):
    base = 3**(5 if split_top else 4)
    stride = base**len(xs)
    out = 0
    for i,x in enumerate(xs):
        tag,norm = coord(p,x,split_top)
        out += base**i*tag + stride*norm
    return out


def next_prime(n):
    while any(n%i==0 for i in range(2,isqrt(n)+1)):
        n += 1
    return n


def scaled(p,d,split_top):
    # Different prime for the output permits exhaustive nontrivial tiny-domain tests.
    P = next_prime(max(3, tag_bound(p,d,split_top)+1))
    xs = list(product(range(p), repeat=d))
    values = {x:scalar(p,x,split_top) for x in xs}
    assert 2*max(values.values()) < P
    checked = 0
    for x in xs:
        for y in xs:
            if x != y:
                z = tuple((2*b-a)%p for a,b in zip(x,y))
                assert (values[x]+values[z]-2*values[y])%P != 0
                checked += 1
    print("  input p",p,"output prime",P,"d",d,"exhaustive ordered proper rows",checked)


def large(split_top):
    # Lucas-Lehmer, exponent 521 is prime.
    exponent=521
    assert next_prime(exponent)==exponent
    p=2**exponent-1
    state=4
    for _ in range(exponent-2):
        state=(state*state-2)%p
    assert state==0
    d=0
    while tag_bound(p,d+1,split_top)<p:
        d+=1
    assert tag_bound(p,d,split_top)<p<=tag_bound(p,d+1,split_top)
    rng=Random(3101)
    _,B=parameters(p)
    extremes=[0,1,B//2-1,B//2,B-1,B,B**2,B**3,(p-1)//2,(p+1)//2,p-2,p-1]
    for i in range(256):
        x=tuple((rng.choice(extremes) if i%2 else rng.randrange(p)) for j in range(d))
        y=tuple((rng.choice(extremes) if i%2 else rng.randrange(p)) for j in range(d))
        z=tuple((2*b-a)%p for a,b in zip(x,y))
        fx,fy,fz=(scalar(p,v,split_top) for v in (x,y,z))
        assert 0<=2*max(fx,fy,fz)<p
        assert x==y or (fx+fz-2*fy)%p
    print("  Mersenne 521 prime verified, w",parameters(p)[0],"certified d",d,
          "bound bit lengths at d,d+1",tag_bound(p,d,split_top).bit_length(),
          tag_bound(p,d+1,split_top).bit_length(),"sampled 256 actual field rows")
    denom = (10 if split_top else 8)*log2(3)
    print("  dimension rate",f"{1/denom:.9f}",
          "integer radix coefficient",f"{sqrt(denom)+1/sqrt(denom):.9f}")
    assert d == (31 if split_top else 39)


if __name__=="__main__":
    for variant in (True,False):
        print("all four digit bits" if variant else "unsplit most significant digit")
        for p,d in ((5,2),(7,2),(17,1),(19,2),(5,3)):
            scaled(p,d,variant)
        large(variant)
