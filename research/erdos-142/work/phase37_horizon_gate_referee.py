"""Independently check the continuous mixed conditions and bound the unused area."""
from fractions import Fraction as F
from itertools import product
from phase37_horizon_gate import b,c,t,pole,rho,theta0,roi,l,s,cells
from phase37_rising_perspective_referee import z3 as z,halfplanes
from phase36_joint_ridge import data
from phase37_horizon_check import L,d,h,D
from torus_polygons import rect,cut,area,scale

def old_hulls():
    first,_,zero,_,_,corner,_=data(L,d,h,D)
    first=first+[scale(corner,F(1,2),(F(i,2),F(j,2))) for i,j in ((0,0),(0,1),(1,0))]
    for left,right,roof,shift,line,offset,v,p in zero:
        f=lambda x:line*x+offset-v/(x+p)
        slope=(f(right)-f(left))/(right-left)
        q=cut(rect(left,right,0,1),[(-slope,1,f(left)-slope*left),(roof,-1,-shift)])
        if q:first.append(q)
    return [p for q in first if (p:=cut(q,[(-t,1,-t*c)]))]

def mixed(with_guard):
    x,y,u,v=z.Reals('x y u v')
    n=lambda a:z.RealVal(str(a))
    def site(q,X,Y):
        return z.And([n(a)*X+n(b)*Y+n(c)>0 for a,b,c in halfplanes(q)])
    old=old_hulls()
    count=0
    for i,j in ((0,0),(1,1),(0,1)):
        for a,bcarry in product((-1,0,1),repeat=2):
            p=(2*x-u+i)/2+a
            q=(2*y-v+j)/2+bcarry
            solver=z.SolverFor('QF_NRA')
            solver.add(site(roi,x,y),site(roi,u,v),z.Or([site(hl,p,q) for hl in old]),
                v*(x-n(pole)) < n(rho)*y*(u-n(pole)))
            if (i,j)==(0,1) and with_guard:
                solver.add(v>n(s)-u,
                    v*((1+u)/2-n(pole))>n(rho)*(n(l)-u)*(u-n(pole)))
            stat=solver.check()
            if stat==z.sat:
                print('counterexample tag',i,j,'carry',a,bcarry,solver.model(),flush=True)
                return False
            assert stat==z.unsat
            count+=1
    print('exact nonlinear mixed problems UNSAT',count,flush=True)
    return True

def bracket(n):
    # At the left end the multiplier gives a lower barrier, hence an upper area bound.
    edge=[F(1,2)+(l-F(1,2))*i/n for i in range(n+1)]
    upper=area(cut(roi,[(1,0,l),(1,1,s)]))
    for x,r in zip(edge,edge[1:]):
        q=rho*(x-pole)/((1+x)/2-pole)
        upper+=area(cut(roi,[(1,0,x),(-1,0,-r),(1,1,s),(q,1,q*l)]))
    lower=sum(area(q) for q,_,_ in cells(n))
    filled=sum(area(q) for q,_,_ in cells(16))
    assert filled<=lower<=upper
    # Round outward for human inspection, retain exact rationals in all operations.
    z0=F(((lower-filled)*10**12/4).__floor__(),10**12)
    z1=F(((upper-filled)*10**12/4).__ceil__(),10**12)
    return z0,z1

if __name__=='__main__':
    assert mixed(True)
    assert not mixed(False)
    lo,hi=bracket(256)
    print('remaining physical third-lift area over 16-slab certificate in [',lo,',',hi,']',flush=True)
    assert hi<F(1,100000)

