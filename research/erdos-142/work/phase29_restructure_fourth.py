"""One physical reflection separates the fourth sheet from the old lower polygon.
The counterexample queries use real algebra, over every base in the entire flat strip.
"""
from fractions import Fraction as F
from phase23_slant_parameter_certificate import z3

L=F(7,12);h=F(1,4);H=F(3,8);T=F(1,12);eps=F(1,10**9)
C=L-eps; delta=F(3,67)
a,r,b,z=z3.Reals('endpoint_a endpoint_r middle_a middle_r')
n=L-a-r
m=L-b-z
region=[a>0,a<F(1,2),r>2*eps,n>eps,n<H,z3.Or(n<h,a>T+2*eps-delta+n-h),
        b>=F(1,3),b<=F(17,48),z>=eps/2,z<=eps]
def exclude(name,target):
    solver=z3.SolverFor('QF_NRA')
    solver.add(*region,target)
    assert solver.check()==z3.unsat
    print(name,'UNSAT')
def verify():
    x=1-b+a/2
    y=r/2-z
    s=x+y
    exclude("old physical partner",z3.Not(z3.And(0<x,x<1,0<y,y<1,x>F(1,2),
            s>L,s<L+F(1,2),x-F(1,2)+s-L>delta)))
    exclude("probe middle inside original odd strip",z3.Not(z3.And(0<b,b<F(1,2),
            0<z,eps<m,m<H,z3.Or(m<h,b>T+2*eps-delta+m-h))))
    # m/(C-b) >= (1+eps)*n/(C-a), with positive denominators.
    exclude("rank ratio of probe versus fourth endpoint",
            m*(C-a)<(1+eps)*n*(C-b))
    exclude("modular row",z3.Or((1-a/2)+x!=2-b,(1-r/2)+y!=1-z))
    print("Physical gain after arbitrary original deletions, if one probe survives,",
          "at most eps/4 =",eps/4)
if __name__=='__main__': verify()
