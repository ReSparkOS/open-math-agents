"""The guard-free ridge with A=L, d=3/2−2L and a flat old wall.
Check the better nearby rational 18/31,2/43 without changing the fixed Lean target.
"""
from fractions import Fraction as F
from math import isqrt
from phase27_joint_simple import Simple,ConstantWall,check_rows,z3,logrange

class Ridge(Simple):
    def __init__(self,L,delta):
        super().__init__(delta);self.L=L;self.d=F(3,2)-2*L
    def derive(self):
        L=self.L
        A=L;B=L+F(1,2);c=(3-L)/2;h=3*L-F(3,2);T=L-F(1,2)
        D=F(1,2)-h;H=h+D/2;K=(H-D)/2;g=F(1)
        return A,B,c,h,T,D,H,K,g,T+self.xi-self.delta,L-self.xi

def run(L,delta):
    t=Ridge(L,delta);p=ConstantWall(t);p.verify_old_width()
    A,B,c,h,T,D,H,K,g,start,C0=t.derive()
    assert 0<h<=D and 0<K<L-F(1,2) and 0<delta<T
    assert h==A+B-(2-L) and H==h+c-B
    C=C0+t.eps
    def q(n): return (C0-F(1,2))*(D+2*n)-n*(C0-start-D-2*n+h)
    assert 2*(C0-F(1,2))-C0+start+D-h+4*K<0 and q(K)>0
    solution=check_rows(t,p,lambda x,s:x-F(1,2)+s-A>delta)
    assert sum(solution.values())==211
    m,a=z3.Reals('m a');z=D+2*m
    sol=z3.SolverFor('QF_NRA')
    sol.add(m>t.eps,m<H,0<a,a<F(1,2),a+m<L,z3.Not(z3.Or(
        m>K,m*C0<z*(C0-a),z3.And(z>h,m*(C0-p.left(z))<z*(C0-a)))))
    assert sol.check()==z3.unsat
    roof=[(F(0),start,F(0),h),(start,start+H-h,F(1),h-start),
          (start+H-h,L-H,F(0),H),(L-H,F(1,2),F(-1),L)]
    assert roof==p.roof_intervals() and all(b+s*C>=0 for _,_,s,b in roof)
    I=sum((r-l)*(b+s*(r+l)/2) for l,r,s,b in roof)
    jl=jh=F(0)
    for x,y,s,b in roof:
        l,r,s=2*x,min(2*y,F(1,2)),s/2
        if l>=r:continue
        poly=(r-l)*(2*(b+s*C)+s*(r+l))
        coeff=2*C*(b+2*s*C);low,high=logrange((C-l/2)/(C-r/2))
        jl+=poly-max(coeff*low,coeff*high);jh+=poly-min(coeff*low,coeff*high)
    old=(F(1,4)-(A-F(1,2))**2)/2+(c-1)/2-t.eps/2-t.eps*(c-B-t.eps)-delta**2/2
    lo=old+(3*I-t.eps-(1+t.eps)*jh)/4
    hi=old+(3*I-t.eps-(1+t.eps)*jl+t.eps*H/2)/4
    unit=10**12
    lb=F((lo*unit).__floor__(),unit);ub=F((hi*unit).__ceil__(),unit)
    print('L,d,delta',L,t.d,delta,'exact guard minimum',q(K))
    print('area at positive trim',int(lb*unit),int(ub*unit),'over',unit)
    print('coefficient upper',isqrt((unit**2*4*logrange(1/lb)[1]/logrange(F(2))[0]).__floor__())+1,'over',unit)
    return lb,ub
if __name__=='__main__':run(F(18,31),F(2,43))
