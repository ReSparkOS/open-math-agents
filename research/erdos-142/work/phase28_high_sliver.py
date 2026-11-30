"""A verified high-abscissa addition and exact maximal cap scale for the flat tile."""
from fractions import Fraction as F
from phase27_joint_simple import Simple, ConstantWall, check_rows, logrange
from phase23_piecewise_slant import extreme
from phase23_slant_parameter_certificate import z3
from itertools import product
import inspect

class Raised(Simple):
    def __init__(self, delta, raise_by):
        super().__init__(delta)
        self.raise_by = raise_by

    def derive(self):
        A, B, c, h, T, D, H, K, g, start, C0 = super().derive()
        return A, B, c, h, T, D, H+self.raise_by, K+self.raise_by/2, g, start, C0

class Sliver(ConstantWall):
    def __init__(self,t):
        super().__init__(t);self.H0=F(3,8);self.B=F(1,4)-t.delta
    def left(self,n):
        base=self.slants[0][0]+(n-self.h)
        hi=extreme([base,self.B+n-self.H0],False)
        return z3.If(n<=self.H0,base,hi) if isinstance(n,z3.ArithRef) else (base if n<=self.H0 else hi)
    def roof(self,a):
        slope=self.h+a-self.slants[0][0]
        low=extreme([self.H0,extreme([self.h,slope],False)],True)
        extra=extreme([slope,self.H0+a-self.B,self.H],True)
        return extreme([self.L-a,extreme([low,extra],False)],True)

def verify():
    delta=F(3,67)
    t=Raised(delta,(delta-F(1,24))/2)
    P=Sliver(t);A=t.derive()[0]
    # Specialize the reference systems at the zero endpoint's actual membership.
    # The reference's deliberately stronger endpoint test would cover nonexistent rows.
    old_query='no("zero abscissa",*geom,2*b>=a)'
    impl=inspect.getsource(check_rows)
    assert impl.count(old_query)==1
    impl=impl.replace(old_query,'no("zero abscissa",*geom,score(a,n),2*b>=a)')
    ds={};exec(impl,dict(globals(),Q=F),ds)
    counts=ds['check_rows'](t,P,lambda x,s:x-F(1,2)+(s-A)>delta)
    assert sum(counts.values())==211
    _,_,_,h,_,D,H,K,_,_,C0 = t.derive()
    a,m=z3.Reals("unguarded_a unguarded_m")
    z=D+2*m
    no_guard=z3.SolverFor("QF_NRA")
    no_guard.add(m>t.eps,m<H,0<a,a<F(1,2),a+m<t.L,
                 z3.Or(m<h,a>P.left(m)),
                 z3.Not(z3.Or(m>K,m*C0<z*(C0-a),
                              z3.And(z>h,m*(C0-P.left(z))<z*(C0-a)))))
    assert no_guard.check()==z3.unsat
    print("212th query: lower guard redundant on the raised strip, UNSAT.")
    first=F(1,4)-delta;last=t.L-F(3,8);mid=(first+last)/2
    assert P.roof(first)==P.roof(last)==F(3,8)
    assert P.roof(mid)==F(3,8)+t.raise_by
    sliver=(last-first)**2/4
    print("base sliver area",sliver,float(sliver),"odd physical gain",float(sliver/2))
    # Additional pruning of the zero sheet required by the raised root roof.
    # Integrate the full change in the zero threshold, an upper bound on losses.
    # Across the newly added interval all high points qualify for the zero tag.
    assert last/2<first and (1+t.eps)*P.roof(last/2)<P.H0
    C=t.L-t.eps
    zl=zh=F(0)
    for x,y,s,b in ((first,mid,F(1),-first),(mid,last,F(-1),last)):
        l,r,s=2*x,2*y,s/2
        poly=(r-l)*(2*(b+s*C)+s*(r+l))
        coeff=2*C*(b+2*s*C)
        low,high=logrange((C-l/2)/(C-r/2))
        zl+=poly-max(coeff*low,coeff*high);zh+=poly-min(coeff*low,coeff*high)
    # Charging the total threshold increase gives a rigorous lower bound
    # without needing any clipping identity to retain preexisting zero points.
    den=10**12
    for k in (2,3):
        raw=k*sliver
        lower=(raw-(1+t.eps)*zh)/4
        print("at least physical gain with",k,"high tags",int(lower*den),"over",den)
    return sliver
if __name__=='__main__':verify()
