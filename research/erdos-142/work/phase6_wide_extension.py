"""Reduce the fixed-baseline wide-band probe to individually compatible sites."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path

from phase3_orbit_local import Section,template


def probe(q):
    g=Section(q)
    u,v=Q(1,7),Q(2,11)
    eps=Q(1,10000)
    pts=list(product(range(q),repeat=2))
    base={p for p in pts if template((p[0]+u)/q,(p[1]+v)/q,eps)}
    band={p for p in pts if Q(1,3)<=((sum(p)+u+v)/q)%1<Q(5,6)}
    def bits(p):
        k=q*p[0]+p[1]
        return 1<<k,1<<g.rev[k]
    mask=sum(bits(p)[0] for p in base)
    neg=g.negative(mask)
    assert not g.core(mask,neg)
    allowed=[]
    for p in sorted(band-base):
        b,n=bits(p)
        if not g.core(mask|b,neg|n):
            allowed.append(p)
    combined=mask|sum(bits(p)[0] for p in allowed)
    assert not g.core(combined,g.negative(combined)), "Singleton upper bound not attained"
    ll=[p for p in allowed if p[0]<q//2 and p[1]<q//2]
    print("q",q,"base",len(base),"in band",len(base&band),"free",len(band-base),
          "individually eligible",len(allowed),"eligible 00",ll,"jointly attained",len(allowed),flush=True)
    return dict(q=q,phase=[str(u),str(v)],epsilon=str(eps),base=len(base),
                band_base=len(base&band),eligible=allowed,added=allowed)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out",type=Path)
    parser.add_argument("--q",type=int,default=36)
    args=parser.parse_args()
    record=probe(args.q)
    args.out.write_text(json.dumps(record,separators=(",",":"))+"\n")
