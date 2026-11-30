"""Exact boundary triangle with a constant old wall and no lower rank guard.
python work/phase27_joint_simple.py [delta], e.g. 3/67 or 1/22.
Requires the two neighboring project verifier modules and z3-solver.
"""
from fractions import Fraction as F
from math import isqrt
import sys
from phase23_slant_parameter_certificate import check_rows,logrange,z3
from phase23_piecewise_slant import Slants

class Simple:
    d=F(1,3); L=F(7,12); eps=F(1,10**9); xi=2*eps
    lam=F(1); mu=F(0)
    def __init__(self,delta):
        self.delta=delta
    def derive(self):
        return F(7,12),F(13,12),F(29,24),F(1,4),F(1,12),F(1,4),F(3,8),F(1,16),F(1),F(1,12)+self.xi-self.delta,self.L-self.xi

class ConstantWall(Slants):
    def __init__(self,tile):
        self.tile=tile
        self.L,self.xi=tile.L,tile.xi
        A,B,self.c,self.h,self.T,self.D,self.H,K,g,start,C0=tile.derive()
        self.old_gap=tile.eps;self.old_gap_factor=1
        self.tangents=[(F(1),F(0))];self.slants=[(start,F(1))]

def area(t,profile):
    A,B,c,h,T,D,H,K,g,start,C0=t.derive()
    C=C0+t.eps
    roof=[(F(0),start,F(0),h),(start,start+F(1,8),F(1),h-start),
          (start+F(1,8),F(5,24),F(0),H),(F(5,24),F(1,2),F(-1),t.L)]
    assert 0<start<start+F(1,8)<F(5,24)<F(1,2) and 0<t.delta<A-F(1,2)
    assert roof==profile.roof_intervals()
    # Zero lower boundary is positive and lies below U at t=0. Its clipped
    # finite-safety-width correction to the joint area is at most eps*H/8.
    assert all(b+s*C>=0 for _,_,s,b in roof)
    integral=sum((r-l)*(b+s*(r+l)/2) for l,r,s,b in roof)
    jl=jh=F(0)
    for x,y,s,b in roof:
        l,r,s=2*x,min(2*y,F(1,2)),s/2
        if r<=l:continue
        poly=(r-l)*(2*(b+s*C)+s*(r+l))
        z=2*C*(b+2*s*C)
        a,v=logrange((C-l/2)/(C-r/2))
        jl+=poly-max(z*a,z*v);jh+=poly-min(z*a,z*v)
    old=(F(1,4)-(A-F(1,2))**2)/2+(c-1)/2-t.eps/2-t.eps*(c-B-t.eps)-t.delta**2/2
    odd=integral-t.eps/2
    zl=integral-(1+t.eps)*jh
    zh=integral-(1+t.eps)*jl+t.eps*H/2
    return old+(2*odd+zl)/4,old+(2*odd+zh)/4

def check(delta):
    t=Simple(delta); profile=ConstantWall(t);profile.verify_old_width()
    A,B,c,h,T,D,H,K,g,start,C0=t.derive()
    assert h==D and K==(H-D)/2 and 0<delta<F(1,12)
    q=lambda n: 2*n**2-(F(1,3)+delta)*n+F(1,48)-t.xi/4
    assert 4*K<F(1,3)+delta and q(K)==F(1,128)-delta/16-t.xi/4 and q(K)>0
    counts=check_rows(t,profile,lambda x,s:x-F(1,2)+(s-A)>delta)
    assert sum(counts.values())==211
    # Check the advertised removal of the lower guard against its exact negation.
    m,a=z3.Reals('m a')
    z=D+2*m
    no_guard=z3.SolverFor('QF_NRA')
    no_guard.add(m>t.eps,m<H,0<a,a<F(1,2),a+m<t.L,
        z3.Not(z3.Or(m>K, m*C0<z*(C0-a),z3.And(z>h,m*(C0-profile.left(z))<z*(C0-a)))))
    assert no_guard.check()==z3.unsat
    print("Redundancy of the lower guard: UNSAT. Unrestricted strips + two odd sheets.")
    lo,hi=area(t,profile)
    unit=10**12
    l,u=F((lo*unit).__floor__(),unit),F((hi*unit).__ceil__(),unit)
    coefflo=isqrt((unit**2*4*logrange(1/u)[0]/logrange(F(2))[1]).__floor__())
    coeffhi=1+isqrt((unit**2*4*logrange(1/l)[1]/logrange(F(2))[0]).__floor__())
    k=1+((F(5,2)* (C0+t.eps)/(C0+t.eps-F(1,2))-1)//t.eps)
    assert (1+k*t.eps)*(C0+t.eps-F(1,2))/(C0+t.eps)>F(5,2)
    assert l>F('0.29696594')
    print("delta",delta,"old constant wall",t.xi,"root C0",C0,"finite C",C0+t.eps)
    print("positive-trim area",int(l*unit),int(u*unit),"over",unit)
    print("coefficient",coefflo,coeffhi,"over",unit,"fixed power",k)
    return l,u
if __name__=='__main__': check(F(sys.argv[1]) if len(sys.argv)>1 else F(3,67))
