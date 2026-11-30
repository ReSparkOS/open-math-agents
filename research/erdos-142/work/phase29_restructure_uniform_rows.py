"""Exact simultaneous row referee around both optimizing displacements.
Only the solver factory is specialized: every original counterexample query
receives the same rational parameter box before the asserted offending row.
"""
from fractions import Fraction as F
from types import FunctionType
from phase27_joint_ridge_referee import Ridge,ConstantWall,check_rows,z3

class Restricted:
    def __init__(self, constraints):
        self.constraints=constraints
    def __getattr__(self,name):
        return getattr(z3,name)
    def SolverFor(self,kind):
        sol=z3.SolverFor(kind)
        sol.add(*self.constraints)
        return sol

def verify(L, dlo,dhi):
    eps,delta=z3.Reals("trim displacement")
    tile=Ridge(L,delta)
    tile.eps=eps
    tile.xi=2*eps
    profile=ConstantWall(tile)
    ref=Restricted([0<eps,eps<=F(1,10**9),dlo<=delta,delta<=dhi])
    local=FunctionType(check_rows.__code__,dict(check_rows.__globals__,z3=ref),
                       check_rows.__name__,check_rows.__defaults__,check_rows.__closure__)
    A,B,c,h,T,D,H,K,g,start,C0=tile.derive()
    assert sum(local(tile,profile,lambda x,s:x-F(1,2)+s-A>delta).values())==211
    m,a=z3.Reals("mid_level mid_abscissa")
    z=D+2*m
    sol=ref.SolverFor('QF_NRA')
    sol.add(m>eps,m<H,0<a,a<F(1,2),a+m<L,z3.Not(z3.Or(
        m>K,m*C0<z*(C0-a),z3.And(z>h,m*(C0-profile.left(z))<z*(C0-a)))))
    assert sol.check()==z3.unsat
    print('All 212 queries UNSAT for L =',L,'and displacement in',dlo,dhi,flush=True)

if __name__=='__main__':
    verify(F(7,12),F(4477,10**5),F(4478,10**5))
    verify(F(18,31),F(46,1000),F(461,10**4))
