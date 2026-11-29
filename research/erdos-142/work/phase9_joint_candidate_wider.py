"""Independent larger-cap planar test. EPS and the verified baseline are untouched.

python work/phase9_joint_candidate_wider.py [--rectangle]  (z3-solver)
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
import z3
from torus_polygons import cut,rect,area


E=F(1,10**6); ETA=F(1,60000); TOP=F(5,4); L=F(1,2); H=F(1,3); C=F(21,20)
tags=((1,0),(0,1),(0,0))


def coords(x,i):
    w=tuple(2*v-t for v,t in zip(x,tags[i-3]));n=sum(w)-F(3,2);a=1-w[0]
    return w,n,a


def slack(i,x,rectangle):
    a,b=x;s=a+b;walls=[a,b,1-a,1-b]
    if i==0:return walls+[a-F(1,2),s-F(2,3),F(7,6)-s]
    if i==1:return walls+[a-F(1,2),F(1,2)-b,s-F(7,6)-E,TOP-s]
    if i==2:return walls+[F(1,2)-a,b-F(1,2),s+a-F(3,2)-E,s-F(7,6)-E,TOP-s]
    w,n,a=coords(x,i);ans=walls+list(w)+[1-t for t in w]+[n-ETA,H-n]
    if i==5:
        if rectangle:ans.extend([a-F(1,8),F(1,6)-a,n-F(19,60)])
        else:ans.extend([a-F(1,100),n-H+F(3,20)*a])
    return ans


def check(rectangle):
    polys=[]
    for i in range(6):
        rows=[(x-c,y-c,-c) for c,x,y in zip(*(slack(i,p,rectangle) for p in
              [(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]))]
        polys.append(cut(rect(),rows))
    mu=sum(map(area,polys)); print('piece areas',*map(area,polys),'total',mu,'excess',mu-F(7,24),flush=True)
    assert mu>F(10500314627527,36000000000000)
    odd=2*(C-L)/C;assert odd==F(22,21)
    if rectangle:
        a=F(1,8); ratio=F(19,60)/H*(C-a/2)/(C-a); k=160
        assert ratio==F(1501,1480)
    else:
        # (1 - m a/H)(C-a/2) - (C-a) = (1/2-Cm/H)a + (m/2H)a².
        m=F(3,20);lo=F(1,100);assert F(1,2)-C*m/H>0
        ratio=1+(F(1,2)-C*m/H)*lo/C;k=10000
    assert (C-L)/C*min(ratio,odd)**k>F(5,2)
    print('odd/00 ratio and exponent:',odd,ratio,k,flush=True)
    U=z3.Reals('x1 x2');Z=z3.Reals('z1 z2');stats=Counter()
    for first,last in combinations(range(6),2):
        w=z3.SolverFor('QF_LRA');w.add([v>0 for v in slack(first,U,rectangle)+slack(last,U,rectangle)])
        assert w.check()==z3.unsat
    for first,last in combinations_with_replacement(range(6),2):
        for mid in range(6):
            for carry in product((-1,0,1),repeat=2):
                Y=tuple((x+z-t)/2 for x,z,t in zip(U,Z,carry));s=z3.SolverFor('QF_LRA')
                s.add([v>0 for idx,p in [(first,U),(mid,Y),(last,Z)] for v in slack(idx,p,rectangle)])
                status=s.check();assert status in (z3.sat,z3.unsat)
                if status==z3.unsat:stats['empty']+=1;continue
                if last<3 and mid>=3:raise AssertionError(('old endpoints/new middle',first,mid,last,carry))
                if first>=3 and mid>=3:
                    assert tags[first-3]==tags[last-3]
                    wx=coords(U,first)[0];wz=coords(Z,last)[0];wy=coords(Y,mid)[0]
                    s.add(z3.Or([x+z!=2*y for x,z,y in zip(wx,wz,wy)]));assert s.check()==z3.unsat
                    label='new only'
                elif first<3<=mid:
                    _,nr,ar=coords(Y,mid);_,nq,aq=coords(Z,last)
                    s.add(aq<=2*ar if last==5 else nq<2*nr);assert s.check()==z3.unsat
                    label='00 return' if last==5 else 'odd return'
                else:label='old only' if last<3 else 'old middle'
                stats[label]+=1
    assert sum(stats.values())==1134; print(dict(stats),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--rectangle',action='store_true')
    check(parser.parse_args().rectangle)
