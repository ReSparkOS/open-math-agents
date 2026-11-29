"""Check the planar area certificate from its expanded 64-by-64 midpoint rows."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys


def main(source,certificate):
    assert sha256(source.read_bytes()).hexdigest()=="a460bd55f880670903366d605823b32e555e483534fbd2d0fdb9869ad57febec"
    original=json.loads(source.read_bytes())
    pts=set(map(tuple,original["removal_order"]))
    allowed={(2*x+a,2*y+b) for x,y in pts for a in (0,1) for b in (0,1)}
    cert=json.loads(certificate.read_bytes())
    assert cert["q"]==original["q"]==32 and len(allowed)==4*309
    toll=Counter(); mass=Fraction(0)
    for r in cert["prices"]:
        price=Fraction(r["weight"])
        assert price>0 and r["axis"] in (0,1)
        for offset in (0,1):
            def point(t):
                pair=(2*r["fixed"]+offset,t)
                return pair if r["axis"]==0 else pair[::-1]
            coeff=Counter(); strict=0
            for a,b,c,w in r["dual"]:
                x,y,z=map(point,(a,b,c))
                assert {x,y,z}<=allowed and type(w) is int and w>0
                assert all((i+k-2*j)%64==0 for i,j,k in zip(x,y,z))
                coeff[x]+=w;coeff[y]-=2*w;coeff[z]+=w
                strict+=w*int(x!=z)
            assert strict>0 and not any(coeff.values())
            for x in coeff:
                toll[x]+=price
            mass+=price
    assert max(toll.values())<=1
    assert mass==2*Fraction(cert["total"])==44
    ceiling=(len(allowed)-mass)/64**2
    assert ceiling==Fraction(cert["area_upper"])==Fraction(149,512)
    print("PASS.",len(cert["prices"]),"base rules,",2*len(cert["prices"]),"embedded cyclic duals,",
          "total forced missing subcells",mass,"of",len(allowed))
    print("At most",len(allowed)-mass,"of 4096 points in every translated section.",
          "Measurable area ceiling:",ceiling,"gap below 7/24:",Fraction(7,24)-ceiling)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
