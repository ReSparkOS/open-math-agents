"""Allow a different translated EHPS tile on each of two quotient squares.

Merge shifts inducing identical occupancy on all open q=12 chambers of a
window. These chambers describe entire subpolygons of a physical square,
so equal signatures imply equality almost everywhere for all 0<12e<1.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json,sys

from phase3_orbit_splice import alternatives


def main(out,qs):
    eps=F(1,10000)
    gs={q:alternatives(q,eps) for q in qs}
    limit=alternatives(12,F(0))[1]
    cutoff=alternatives(12,F(1,36))[1]
    masksets=[{} for _ in range(36)]
    baseline={}
    cut_base=F(0)
    for shift in product(range(12),repeat=2):
        if shift==(0,0):continue
        screening={q:mk(*shift) for q,(_,mk) in gs.items()}
        zero=limit(*shift)
        cut=cutoff(*shift)
        cut_base=sum(w*s.bit_count()/144 for w,s,*_ in cut)
        for q,rows in screening.items():
            baseline[q]=[(s,n) for _,s,n,*_ in rows]
        for i,group in enumerate(masksets):
            sig=tuple(f[i] for _,_,_,f,_ in screening[12])
            if sig in group:
                group[sig]['multiplicity']+=1
                continue
            def contribution(rows):
                return sum(w*((s^f[i]).bit_count()-s.bit_count())/144 for w,s,_,f,_ in rows)
            lm=576*contribution(zero)
            assert lm.denominator==1
            group[sig]=dict(shift=shift,multiplicity=1,zero=int(lm),
                            cutoff=contribution(cut),area=contribution(screening[12]),
                            alters={q:[(f[i],nf[i]) for _,_,_,f,nf in rows]
                                    for q,rows in screening.items()})
    cache={q:lru_cache(maxsize=100000)(g.core) for q,(g,_) in gs.items()}
    cnt=Counter()
    distinct=Counter()
    cutmax=F(0)
    survivors=[]
    for i,j in combinations(range(36),2):
        for a,b in product(masksets[i].values(),masksets[j].values()):
            def record(field):
                cnt[field]+=a['multiplicity']*b['multiplicity']
                distinct[field]+=1
            record('total')
            if a['zero']+b['zero']<=0:continue
            record('area_above_limit')
            for q in qs:
                for ((s,n),(f,nf),(v,nv)) in zip(baseline[q],a['alters'][q],b['alters'][q]):
                    if cache[q](s^f^v,n^nf^nv):break
                else:
                    record('q'+str(q))
                    if q==12:cutmax=max(cutmax,cut_base+a['cutoff']+b['cutoff'])
                    continue
                break
            else:
                area=sum(w*s.bit_count()/144 for w,s,*_ in screening[12])+a['area']+b['area']
                survivors.append(dict(win=[i,j],shifts=[a['shift'],b['shift']],area=str(area),
                                      multiplicity=a['multiplicity']*b['multiplicity']))
    print('counts',dict(cnt),'distinct',dict(distinct),'cutoff maximum',cutmax,'survivors',len(survivors))
    if survivors:print('best',max(survivors,key=lambda c:F(c['area'])))
    Path(out).write_text(json.dumps(dict(qs=qs,survivors=survivors,count=cnt,distinct=distinct,
                              maximum_cutoff_area_q12_survivors=str(cutmax)),
                              separators=(',',':'))+'\n',encoding='utf8')


if __name__=='__main__':
    main(sys.argv[1],list(map(int,sys.argv[2:])))
