"""Verify the C=9/16 perspective rank and all open planar midpoint branches.

Requires z3-solver. The ratio is checked as a polynomial inequality directly
on every surviving return branch as well as through the auxiliary linear facts.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, lcm
from pathlib import Path
import argparse
import json
import z3
from torus_polygons import rect,cut,area


C,L,N,M=F(9,16),F(1,2),F(1,3),F(7,25)
EPS,ETA=F(1,10**6),F(1,60000)
RATIO=F(22511,22500); K=10000
TAGS={3:(1,0),4:(0,1),5:(0,0)}


def new(i,u):
    wx,wy=[2*v-t for v,t in zip(u,TAGS[i])]
    return wx,wy,1-wx,1-wy,wx+wy-F(3,2)


def walls(i,p):
    x,y=p; s=x+y
    W=[x,y,1-x,1-y]
    if i==0: return W+[x-F(1,2),s-F(2,3),F(7,6)-s]
    if i in (1,2):
        side=[x-F(1,2),F(1,2)-y] if i==1 else [F(1,2)-x,y-F(1,2),2*x+y-F(3,2)-EPS]
        return W+side+[s-F(7,6)-EPS,F(5,4)-s]
    wx,wy,a,b,n=new(i,p)
    extra=[a-F(1,100),n-N+M*a] if i==5 else []
    return W+[wx,wy,a,b,n-ETA,N-n]+extra


def shapes(path=None):
    volumes=[]
    pieces=[]
    for i in range(6):
        rows=[(x-c,y-c,-c) for c,x,y in zip(*(walls(i,p) for p in
              [(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]))]
        p=cut(rect(),rows);volumes.append(area(p))
        normalized=[]
        for a,b,c in rows:
            den=lcm(a.denominator,b.denominator,c.denominator)
            values=[int(t*den) for t in (a,b,c)];g=gcd(*values)
            normalized.append([t//g for t in values])
        pieces.append({'name':('low','right','left','10','01','00')[i],'planes':normalized,
                       'vertices':[[str(x),str(y)] for x,y in p],'area':str(volumes[-1])})
    assert sum(volumes)==F(11866853377853,40500000000000)
    print('areas:',*volumes,'total',sum(volumes),'excess',sum(volumes)-F(7,24),flush=True)
    if path:
        out={'dimension':2,'description':'Open planar tile. Each [a,b,c] means a*x+b*y>c in the ordinary unit square.',
             'parameters':{'epsilon':str(EPS),'eta':str(ETA),'C':str(C),'k':K,'L':str(L),'N':str(N),'slope':str(M)},
             'area':str(sum(volumes)),'pieces':pieces}
        path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    return volumes


def constants():
    c0=(C-L)/6;c1=C-2*L+F(1,6)
    assert c1==-F(13,48) and c0==F(1,96)
    minimum=c0-c1**2/8
    assert minimum==F(23,18432) and minimum/(C/12)==F(23,864)
    assert (C-L)/C==F(1,9)
    assert 1+(F(1,2)-C*M/N)*F(1,100)/C==RATIO
    assert 1+min((C-L)/C,F(23,864))>RATIO
    lower=sum(comb(K,j)*(RATIO-1)**j for j in range(7))
    assert (C-L)/C*lower>F(5,2)


def check():
    U=z3.Reals('ux uy');Z=z3.Reals('zx zy');stats=Counter()
    for i,j in combinations(range(6),2):
        s=z3.SolverFor('QF_LRA');s.add([w>0 for w in walls(i,U)+walls(j,U)])
        assert s.check()==z3.unsat
    for i,k in combinations_with_replacement(range(6),2):
        for j in range(6):
            for c in product((-1,0,1),repeat=2):
                Y=tuple((u+z-v)/2 for u,z,v in zip(U,Z,c))
                conditions=[w>0 for side,p in [(i,U),(j,Y),(k,Z)] for w in walls(side,p)]
                s=z3.SolverFor('QF_LRA');s.add(conditions); result=s.check()
                assert result in (z3.sat,z3.unsat)
                if result==z3.unsat:stats['empty']+=1;continue
                if k<3 and j>=3:raise AssertionError(('old-old to new',i,j,k,c))
                if i>=3 and j>=3:
                    assert TAGS[i]==TAGS[k]
                    w0,w1,w2=[new(side,x)[:2] for side,x in [(i,U),(j,Y),(k,Z)]]
                    s.add(z3.Or([x+z!=2*y for x,y,z in zip(w0,w1,w2)]));assert s.check()==z3.unsat
                    label='new only'
                elif i<3<=j:
                    *_,ar,br,nr=new(j,Y);*_,aq,bq,nq=new(k,Z);d=nq-2*nr
                    nx=z3.SolverFor('QF_NRA');nx.add(conditions)
                    nx.add(nq*(C-ar)<=RATIO*nr*(C-aq))
                    assert nx.check()==z3.unsat,('rank counterexample',i,j,k,c,nx.model())
                    if k==5:
                        s.add(aq<=2*ar);label='00 return'
                    elif i==0:
                        s.add(z3.Or(d<=F(1,6),nr>=F(1,12)));label='odd low return'
                    else:
                        s.add(z3.Or(d<=0,aq>=2*ar,bq>=2*br));label='odd high return'
                    assert s.check()==z3.unsat,('linear predicates',i,j,k,c)
                else:label='old only' if k<3 else 'old middle'
                stats[label]+=1
    assert sum(stats.values())==1134
    print('all possible carries:',dict(stats),flush=True)


def finite96():
    from phase3_orbit_local import Section
    q=96;g=Section(q);mask=0;counts=Counter()
    a=F(1,8)+F(1,3000);n=F(19,60)-F(1,4000)
    root=((1-a)/2,(F(3,2)+n-1+a)/2)
    assert min(walls(5,root))>0
    for i,j in product(range(q),repeat=2):
        p=((root[0]+F(i,q))%1,(root[1]+F(j,q))%1)
        terms=[k for k in range(6) if min(walls(k,p))>0]
        if terms:
            assert len(terms)==1;counts[terms[0]]+=1;mask|=1<<(q*i+j)
    assert counts[5]>0 and not g.core(mask,g.negative(mask))
    print('side 96 anchored at',*root,'all pieces',dict(sorted(counts.items())),
          'total',sum(counts.values()),'core empty',flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('--grid',action='store_true')
    cli.add_argument('--export',type=Path); opts=cli.parse_args()
    shapes(opts.export);constants();check()
    if opts.grid: finite96()
