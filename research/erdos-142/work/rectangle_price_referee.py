"""Verify the two levels of dual certificates with standard-library exact arithmetic."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
import sys


def support(rule,q,centres):
    axis=rule["axis"]; fixed=rule["fixed"]
    assert axis in (0,1) and 0<=fixed<q
    indices=set(rule["indices"])
    assert all(type(t) is int and 0<=t<2*q for t in indices)
    coeff=Counter(); rhs=0
    for x,y,z,w in rule["dual"]:
        assert {x,y,z}<=indices and (x+z-2*y)%(2*q)==0
        assert type(w) is int and w>0
        coeff[x]+=w;coeff[z]+=w;coeff[y]-=2*w
        rhs+=w*(x!=z)
    assert rhs>0 and not any(coeff.values()) and set(coeff)==indices
    S={(fixed,t//2) if axis==0 else (t//2,fixed) for t in indices}
    assert S<=centres
    return S


def main(source,certificate):
    obj=json.loads(source.read_bytes())
    cert=json.loads(certificate.read_bytes())
    q=cert["q"]; centres=set(map(tuple,obj["removal_order"]))
    assert (q,obj["q"],obj["d"],len(centres))==(32,32,2,309)
    used=set()
    for rule in cert["packing"]:
        cells=support(rule,q,centres)
        assert not (cells & used)
        used.update(cells)
    N=len(centres); count=len(cert["packing"])
    assert count==cert["count"]
    assert Fraction(4*N-3*count,4*q*q)==Fraction(cert["square_upper"])
    charges=Counter(); weights=Fraction(0)
    for rule in cert["prices"]:
        w=Fraction(rule["weight"])
        assert w>0
        weights+=w
        for p in support(rule,q,centres): charges[p,rule["axis"]]+=w
    for p in centres:
        for v,h in ((0,0),(0,1),(1,0),(1,1)):
            # In quarter-cell units the lost area is at least 2v+2h-vh.
            assert v*charges[p,0]+h*charges[p,1]<=2*v+2*h-v*h
    assert weights==Fraction(cert["total_price"])
    upper=Fraction(4*N-ceil(weights),4*q*q)
    assert upper==Fraction(cert["rectangle_upper"])<Fraction(7,24)
    print("PASS. Pinned point-set SHA256:",sha256(source.read_bytes()).hexdigest())
    print("Points:",N,"disjoint rules:",count,"priced rules:",len(cert["prices"]),
          "exact weight:",weights,"forced integer cost:",ceil(weights))
    print("Rectangle ceiling:",upper,"gap below 7/24:",Fraction(7,24)-upper,
          "square ceiling:",cert["square_upper"])


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
