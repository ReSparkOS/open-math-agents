"""Test prescribed physical rotations and insertions without optimizing over shapes."""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

from phase3_orbit_local import Section, template
from phase3_patch_coupled import peel

DONORS=[(-1,0),*product((0,2,4,6),(-2,-1,1,2))]
RECIPIENTS=list(product((10,15),range(24),(1,2,3)))
STAGES=((24,F(1,7),F(2,11)),(24,F(5,7),F(7,11)),
        (48,F(1,7),F(2,11)),(48,F(5,7),F(7,11)),
        (72,F(1,7),F(2,11)),(72,F(5,7),F(7,11)))


def patterns(group,u,v):
    q=group.q
    shape=set()
    donors={k:0 for k in DONORS}
    rec={k:0 for k in RECIPIENTS}
    for i,j in product(range(q),repeat=2):
        x,y=(i+u)/q,(j+v)/q
        if template(x,y,F(1,10000)):
            shape.add((i,j))
    for i,j in product(range(q),repeat=2):
        c=(i+j+u+v)%q/q
        bit=1<<(q*i+j)
        for key in donors:
            start,shift=key
            moved=start>=0 and start<=24*c<start+2
            oi=(i-shift*(q//24))%q if moved else i
            oj=(j+shift*(q//24))%q if moved else j
            if (oi,oj) in shape:
                donors[key]|=bit
        for band in (10,15):
            if band<=24*c<band+1:
                assert (i,j) not in shape
                for a in range(24):
                    for w in (1,2,3):
                        if ((24*(i+u)/q)-a)%24<w:
                            rec[band,a,w]|=bit
    for (unused,a,w),bits in rec.items():
        assert bits.bit_count()==(q//24)**2*w
    assert all(d.bit_count()==len(shape) for d in donors.values())
    return donors,rec


def run():
    pending={d+r for d,r in product(DONORS,RECIPIENTS)}
    out=[]
    for q,u,v in STAGES:
        if not pending:
            break
        g=Section(q)
        ds,rs=patterns(g,u,v)
        refs=[]
        answers=[]
        survivors=set()
        for d in DONORS:
            todo=sorted(k for k in pending if k[:2]==d)
            if not todo:
                continue
            existing=[]
            base=ds[d]
            bad,order=peel(g,base)
            if bad:
                existing.append((bad,len(refs)))
                refs.append(format(bad,'x'))
            for key in todo:
                mask=base|rs[key[2:]]
                witness=next((k for core,k in existing if core&mask==core),None)
                if witness is None:
                    core,layers=peel(g,mask)
                    if core:
                        witness=len(refs)
                        existing.append((core,witness))
                        refs.append(format(core,'x'))
                    else:
                        survivors.add(key)
                if witness is None:
                    answers.append([list(key),layers])
                else:
                    answers.append([list(key),witness])
        print(q,u,v,'tried',len(pending),'survive',len(survivors),'cores',len(refs),
              'donors surviving',sorted({k[:2] for k in survivors}),flush=True)
        out.append(dict(q=q,u=str(u),v=str(v),cores=refs,answers=answers))
        pending=survivors
    return dict(stages=out,surviving=[list(k) for k in sorted(pending)])


if __name__=='__main__':
    result=run()
    Path(sys.argv[1]).write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='utf8')
