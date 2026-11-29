"""Independent exact branch, area and finite-section checks for the capped tile.

Install z3-solver. Inputs are defined locally; no candidate files are read.
All claimed infeasibilities are checked in exact strict rational linear arithmetic.
Pass --grids for a check of translated grids that actually hit the small 00 patch.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product


EPS, ETA, C = F(1,10**6), F(1,60000), F(1,2)
TOP=F(17,12)-F(1,120)
BASE=2*TOP-1
L=2-BASE
TAGS={3:(1,0),4:(0,1),5:(0,0)}


def data(j,p):
    """Each returned slack is strictly positive in the specified open piece."""
    x,y=p; s=x+y
    box=[x,1-x,y,1-y]
    if j==0: return box+[x-F(1,2),s-F(2,3),F(7,6)-s]
    if j==1: return box+[x-F(1,2),F(1,2)-y,s-F(7,6)-EPS,TOP-s]
    if j==2: return box+[F(1,2)-x,y-F(1,2),2*x+y-F(3,2)-EPS,s-F(7,6)-EPS,TOP-s]
    w,n,a=upper(j,p)
    shape=[w[0],1-w[0],w[1],1-w[1],n-ETA,F(11,6)-sum(w)]
    if j==5: shape += [a-F(1,12),F(1,8)-a,n-F(1,64),F(1,60)-n]
    return box+shape


def upper(j,p):
    w=tuple(2*v-t for v,t in zip(p,TAGS[j]))
    return w,sum(w)-BASE,1-w[0]


def polygon(j):
    # Reconstruct each affine row by interpolation at three integer points.
    hh=[]
    for z,x,y in zip(data(j,(F(0),F(0))),data(j,(F(1),F(0))),data(j,(F(0),F(1)))):
        hh.append((x-z,y-z,-z))
    pts=set()
    for (a,b,c),(d,e,f) in combinations(hh,2):
        m=a*e-d*b
        if m:
            q=((c*e-f*b)/m,(f*a-c*d)/m)
            if min(data(j,q))>=0: pts.add(q)
    p=sorted(pts)
    def chain(seq):
        a=[]
        for c in seq:
            while len(a)>=2:
                u,v=a[-2:]
                if (v[0]-u[0])*(c[1]-u[1])>(v[1]-u[1])*(c[0]-u[0]):break
                a.pop()
            a.append(c)
        return a
    return chain(p)[:-1]+chain(reversed(p))[:-1]


def area_and_rank():
    areas=[]
    for i in range(6):
        p=polygon(i)
        areas.append(sum(a*d-b*c for (a,b),(c,d) in zip(p,p[1:]+p[:1]))/2)
    assert sum(areas)==F(10500314627527,36000000000000)
    gain=sum(areas)-F(7,24)
    assert gain>0 and areas[5]==F(1,92160)
    print('piece areas',*areas,'total',sum(areas),'gain over 7/24',gain,flush=True)
    assert L==F(11,60) and 2*(C-L)/C==F(19,15)
    assert F(1,64)/F(1,60)*(C-F(1,24))/(C-F(1,12))==F(33,32)
    assert (C-L)/C*F(33,32)**48>F(5,2)


def branches():
    import z3
    x=tuple(z3.Reals('xa xb')); z=tuple(z3.Reals('za zb'))
    def solver(): return z3.SolverFor('QF_LRA')
    for i,j in combinations(range(6),2):
        v=solver();v.add([a>0 for a in data(i,x)+data(j,x)]);assert v.check()==z3.unsat
    stats=Counter()
    for i,k in combinations_with_replacement(range(6),2):
        for j in range(6):
            for carry in product((-1,0,1),repeat=2):
                y=tuple((a+b-c)/2 for a,b,c in zip(x,z,carry))
                s=solver(); s.add([a>0 for a in data(i,x)+data(j,y)+data(k,z)])
                result=s.check()
                assert result in (z3.sat,z3.unsat)
                if result==z3.unsat:
                    stats['empty']+=1;continue
                if k<3 and j>=3:raise AssertionError(('old-old to new',i,j,k,carry))
                if i<3<=j and k>=3:
                    _,nq,aq=upper(k,z); _,nr,ar=upper(j,y)
                    if k==5: s.add(aq<=2*ar); label='00 return'
                    else: s.add(nq<2*nr); label='odd return'
                    assert s.check()==z3.unsat,(label,i,j,k,carry)
                elif i>=3 and j>=3:
                    assert TAGS[i]==TAGS[k],(i,j,k,carry)
                    wx,_,_=upper(i,x); wz,_,_=upper(k,z); wy,_,_=upper(j,y)
                    s.add(z3.Or([a+c!=2*b for a,b,c in zip(wx,wy,wz)]))
                    assert s.check()==z3.unsat
                    label='new ordinary base'
                elif k<3: label='old only'
                else: label='old middle and new endpoint'
                stats[label]+=1
    assert sum(stats.values())==1134
    print('all 1134 carry branches:',dict(stats),flush=True)


def grid(q):
    # Anchor one grid site strictly inside the 00 patch at every resolution.
    # dyadic doubles make occupied equal-double sites share one height level.
    a=F(1,10);n=(F(1,64)+F(1,60))/2
    root=((1-a)/2,(BASE+n-1+a)/2)
    assert min(data(5,root))>0
    from phase3_orbit_local import Section
    g=Section(q);S=0;counts=Counter()
    for i,j in product(range(q),repeat=2):
        p=((root[0]+F(i,q))%1,(root[1]+F(j,q))%1)
        hit=[k for k in range(6) if min(data(k,p))>0]
        if hit:
            assert len(hit)==1; counts[hit[0]]+=1; S|=1<<(q*i+j)
    assert counts[5]>0 and not g.core(S,g.negative(S)),(q,counts)
    print('grid',q,'total',sum(counts.values()),'piece counts',dict(sorted(counts.items())),'core empty',flush=True)


def old_height(path,generate=False):
    """Optional independent direct continuum check of the EHPS constituent."""
    import json
    from phase8_quadratic_transfer import Tile,generate_branch,verify_branch
    A=24/EPS**2; pieces=[]
    for i in range(3):
        const=data(i,(F(0),F(0)));xx=data(i,(F(1),F(0)));yy=data(i,(F(0),F(1)))
        planes=[[x-c,y-c,-c] for c,x,y in zip(const,xx,yy)][4:]  # cube walls supplied by Tile
        pieces.append(dict(planes=planes,linear=[-6*int(i<2),0],constant=F(3,2)*int(i<2)))
    tile=Tile(dict(Q=[[A+6,A],[A,A]],pieces=pieces))
    certs=[] if generate else json.loads(path.read_text());counts=Counter()
    for index,(cells,carry) in enumerate(tile.branches()):
        if generate: certs.append(generate_branch(tile,cells,carry))
        counts[verify_branch(tile,cells,carry,certs[index])]+=1
    assert sum(counts.values())==len(certs)==162
    if generate:path.write_text(json.dumps(certs,separators=(',',':'))+'\n')
    print('old EHPS height, all 162 continuum branches:',dict(counts),flush=True)


if __name__=='__main__':
    from pathlib import Path
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--grids',action='store_true')
    parser.add_argument('--old-certificate',type=Path);parser.add_argument('--generate-old',action='store_true')
    opts=parser.parse_args();area_and_rank();branches()
    if opts.old_certificate:old_height(opts.old_certificate,opts.generate_old)
    if opts.grids:
        for q in (36,60,96):grid(q)
