"""Test a triangular rotation of diagonal sections and a boundary-attached insertion."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import sys
from phase3_orbit_local import Section, template
from phase3_patch_coupled import peel

STAGES=[(q,u,v) for q in (24,48,72) for u,v in ((F(1,7),F(2,11)),(F(5,7),F(7,11)))]


def run():
    pending={key for key in product(range(0,8,2),(-2,-1,1,2),(15,16,17),('left','right'))}
    out=[]
    for q,u,v in STAGES:
        if not pending:
            break
        group=Section(q)
        points=[((i+u)/q,(j+v)/q) for i,j in product(range(q),repeat=2)]
        base={}
        for s,m in {key[:2] for key in pending}:
            bits=0
            for k,(x,y) in enumerate(points):
                c=(x+y)%1
                d=m*min(c-F(s,24),F(s+2,24)-c) if s<24*c<s+2 else 0
                if template((x-d)%1,(y+d)%1,F(1,10000)):
                    bits|=1<<k
            base[s,m]=bits
        add={}
        for b,side in {key[2:] for key in pending}:
            bits=0
            for k,(x,y) in enumerate(points):
                c=(x+y)%1
                if not b<24*c<b+1:
                    continue
                if side=='left':
                    start=F(1,2) if b==15 else F(11,24)
                else:
                    start=c-F(1,24) if b==15 else c
                if start<x<start+F(1,24):
                    bits|=1<<k
            assert bits.bit_count()==(q//24)**2
            add[b,side]=bits
        refs=[]
        statuses=[]
        passing=set()
        for key in sorted(pending):
            bits=base[key[:2]]|add[key[2:]]
            assert not base[key[:2]]&add[key[2:]]
            ref=next((i for i,core in enumerate(refs) if (core&bits)==core),None)
            if ref is None:
                bad,layers=peel(group,bits)
                if bad:
                    ref=len(refs)
                    refs.append(bad)
                else:
                    ref=layers
                    passing.add(key)
            statuses.append([key,ref])
        print(q,u,v,'tried',len(pending),'passed',len(passing),'cores',len(refs),flush=True)
        out.append(dict(q=q,u=str(u),v=str(v),answers=statuses,cores=[format(r,'x') for r in refs]))
        pending=passing
    return out


if __name__=='__main__':
    Path(sys.argv[1]).write_text(json.dumps(run(),separators=(',',':'))+'\n',encoding='utf8')
