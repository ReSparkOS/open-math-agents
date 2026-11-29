"""Screen two-tile EHPS splices through all positive-area phase chambers.

The 36 quotient windows are the squares of side 1/12 in [0,1/2)^2.
Use T_epsilon outside one or two windows and one common nontrivial torus
translate inside them. The translation vector is (dx,dy)/12. A positive
score measures area in excess of 7/24 at epsilon=0 in units of 1/576.
Finite feasibility at q=12 or 24 is only a necessary condition. No height
cap is imposed by the finite tests.
"""
import argparse
import json
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

from phase3_orbit_local import Section, chambers, template
from phase3_orbit_family import critical_parameters


def alternatives(q, epsilon):
    g = Section(q)
    cuts = [0] * 36
    ncuts = [0] * 36
    for j, (x, y) in enumerate(g.cs):
        block = (12*x//q)*6 + 12*y//q
        cuts[block] |= g.fs[j]
        ncuts[block] |= g.nfs[j]
    phases = []
    for area,(u,v) in chambers(q,epsilon):
        S = sum(1 << (q*i+j) for i,j in product(range(q),repeat=2)
                if template((i+u)/q,(j+v)/q,epsilon))
        ng = g.negative(S)
        assert not g.core(S,ng)
        phases.append((area,S,ng))
    def translate(s, dx, dy):
        sx,sy = dx*(q//12),dy*(q//12)
        t = ((s << (q*sx)) & g.full) | (s >> (q*(q-sx)))
        mask = g.left[sy]
        return ((t&mask)<<sy) | ((t&~mask)>>(q-sy))
    def make(dx,dy):
        result = []
        for area, ori, neg in phases:
            xor = translate(ori,dx,dy) ^ ori
            nxor = translate(neg,-dx%12,-dy%12) ^ neg
            flips = [xor&f for f in cuts]
            revs = [nxor&f for f in ncuts]
            result.append((area,ori,neg,flips,revs))
        return result
    return g, make


ALL_WINDOWS = [(j,) for j in range(36)] + list(combinations(range(36),2))


def run(qs, outfile):
    # Using one sufficiently small positive epsilon for every section also lets
    # a positive result be followed up on precisely the same geometric object.
    eps = F(1,10000)
    assert critical_parameters()=={0,1}
    zero, zero_make = alternatives(12,F(0))
    _, cutoff_make = alternatives(12,F(1,36))
    stages = []
    for q in qs:
        g,make = alternatives(q,eps)
        stages.append((q,make,lru_cache(maxsize=80000)(g.core)))
    counts=Counter()
    lookup=Counter()
    winners=[]
    cutoff_max=F(0)
    for dx,dy in product(range(12),repeat=2):
        if dx==dy==0: continue
        limiting=zero_make(dx,dy)
        score=[sum(4*area*((s^flips[w]).bit_count()-s.bit_count()) for area,s,_,flips,_ in limiting)
               for w in range(36)]
        assert all(x.denominator==1 for x in score)
        score=list(map(int,score))
        tests=[(q,make(dx,dy),core) for q,make,core in stages]
        cutoff=cutoff_make(dx,dy)
        for windows in ALL_WINDOWS:
            k=len(windows)
            counts[(k,'total')]+=1
            gain=sum(score[w] for w in windows)
            if gain<=0: continue
            counts[(k,'limiting_area_above')]+=1
            for q,phases,core in tests:
                for _,S,N,changes,revs in phases:
                    for w in windows:
                        S ^= changes[w]
                        N ^= revs[w]
                    if core(S,N):break
                else:
                    counts[(k,'pass_q'+str(q))]+=1
                    if q==12:
                        area=F(0)
                        for weight,S,_,changes,_ in cutoff:
                            for w in windows:S ^=changes[w]
                            area+=weight*S.bit_count()/144
                        cutoff_max=max(cutoff_max,area)
                    continue
                break
            else:
                # The exact geometric area at the actual epsilon, including
                # every positive-area chamber; not sampled point density.
                q,phases,_=tests[0]
                area=F(0)
                for weight,S,_,changes,_ in phases:
                    for w in windows:S ^= changes[w]
                    area+=weight*S.bit_count()/q**2
                lookup[(k,str(area))]+=1
                winners.append(dict(shift=[dx,dy],windows=list(windows),
                                    limiting_gain_units=gain,area=str(area)))
    result=dict(qs=qs,epsilon=str(eps),units="1/576",
                maximum_cutoff_area_q12_survivors=str(cutoff_max),
                counts={str(k):dict((name,n) for (j,name),n in counts.items() if j==k) for k in (1,2)},
                areas={str(k):dict((area,n) for (j,area),n in lookup.items() if j==k) for k in (1,2)},
                winners=winners)
    outfile.write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='utf8')
    print('counts',result['counts'],'winners',len(winners))
    print('maximum area among q12 survivors at epsilon=1/36:',cutoff_max)
    if winners:
        best=max(winners,key=lambda r:F(r['area']))
        print('largest surviving area',best)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output',type=Path)
    ap.add_argument('--q',default=[12,24],type=int,nargs='+')
    args=ap.parse_args()
    assert args.q[0]==12 and all(q%12==0 for q in args.q)
    run(args.q,args.output)
