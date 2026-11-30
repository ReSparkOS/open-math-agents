"""An exact continuum referee for the fourth tag on a narrowed capped corner.

Run in work/ with Python, fractions and z3-solver. Reads the earlier Lean
geometry through the already independent phase35_capped_referee parser.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys
import phase35_capped_referee as old
from phase36_fourth_scout import polycut, area, mass_base

D=F(53,12500)
CAP=F(2869,500000)
ETA=F(1,10**8)
MARGIN=F(1,10**9)
LAM=F(13,25)
GAMMA=(2*LAM+1)/4
T=LAM*D+(1-LAM)*CAP/4
OLD_TARGET=F(297138235128103,10**15)
try:
    import z3 as z
except ImportError:
    sys.path.insert(0,str(Path(__file__).resolve().parent/'board-0086-review'/'lib'))
    import z3 as z


def polygons():
    p=[(F(0),F(0)),(D,F(0)),(D,D),(F(0),D)]
    for a,b,c in [(0,1,ETA),(1,-1,0),(-1,-1,-CAP)]:
        p=polycut(p,a,b,c)
    q=p
    for a,b,c in [(LAM,1-LAM,T+MARGIN),(GAMMA,1-GAMMA,CAP/2+MARGIN)]:
        q=polycut(q,a,b,c)
    return p,q


def fourth_checks(cells=None):
    Z=lambda r:z.RealVal(str(r))
    s,v,S,V,x,y=z.Reals('s v S V x y')
    def patch(s,v):
        return z.And(s<Z(D),v>Z(ETA),v<s,v+s<Z(CAP))
    def f(s,v):
        return Z(LAM)*s+(1-Z(LAM))*v-Z(T)
    def b(s,v):
        return z.If(f(s,v)>0,f(s,v),0)
    def add(s,v):
        return z.And(patch(s,v),f(s,v)>Z(MARGIN),
                     Z(GAMMA)*s+(1-Z(GAMMA))*v>Z(CAP/2+MARGIN))
    def unsat(label, *conditions):
        sol=z.SolverFor('QF_LRA')
        sol.add(*conditions)
        result=sol.check()
        assert result==z.unsat,(label,result,sol.model())
    base,zero=cells if cells is not None else old.read_cells()
    for i,(l,r,m,bb,mm,ub) in enumerate(base):
        unsat(('old affine hull',i),x>Z(l),x<Z(r),y>Z(m)*x+Z(bb),
              y<Z(mm)*x+Z(ub),z.Or(x<=0,x>=1,y<=0,y>=1,x+y>F(3,2)))
    # Every retained curved piece is inside x,y<1/2. The verified Lean inclusion
    # gives strict positivity as well; only upper sum and coordinate bounds enter.
    for i,(l,r,u,c,m,bb,g,pole) in enumerate(zero):
        assert 0<l<r<F(1,2) and max(u*l+c,u*r+c)<=F(1,2)
        assert min(m*l+bb,m*r+bb)-g/(l+pole)>0
    A=Z(old.A)
    oldbox=z.And(x>0,x<1,y>0,y<1,x+y<=Z(F(3,2)))
    # The fourth physical site is already above the entire old hull.
    unsat('11 disjoint',add(s,v),oldbox,2*x==1+A+s,2*y==2-(s-v))
    for k,l in product((0,1),repeat=2):
        # Endpoint 11 at (s,v), middle at (S,V) with any tag,
        # p + ((u_e+(1,1))/2) == u_m +(k,l).
        return_row=z.And(2*x+1+A+s==2*(A+S+k),
                         2*y+2-(s-v)==2*(1-S+V+l))
        unsat(('11 label must wrap',k,l),patch(s,v),patch(S,V),oldbox,return_row,
              s-v<=2*(S-V))
    unsat('old-three mixed mids have zero hinge',patch(s,v),patch(S,V),v>=2*V,b(S,V)>0)
    unsat('11 mixed endpoints pay a full hinge margin',add(s,v),patch(S,V),
          s-v>2*(S-V),b(s,v)<b(S,V)+Z(MARGIN))
    unsat('global hinge range',patch(s,v),z.Or(b(s,v)<0,b(s,v)>1))
    # All-new same-endpoint-tag lemma, checked for the 4th tag too.
    a,aa=z.Reals('third_s third_v')
    for (i,j),(k,l),(m,n) in product(product((0,1),repeat=2),repeat=3):
        dx=s+S-2*a
        dy=(v-s)+(V-S)-2*(aa-a)
        row=z.Or([z.And(dx+i+k-2*m==2*p,dy+j+l-2*n==2*q)
                  for p,q in product(range(-2,3),repeat=2)])
        unsat(('all-new labels',i,j,k,l,m,n),patch(s,v),patch(S,V),patch(a,aa),row,
              z.Or(i!=k,j!=l,dx!=0,dy!=0))
    print('exact rank/disjointness and 64 all-new label tests passed')


if __name__=='__main__':
    old.D=D
    old.check_geometry(*old.read_cells(),2,True)
    fourth_checks()
    p,q=polygons()
    oldmass=mass_base(D)
    qmass=area(q)/4
    three=oldmass+3*area(p)/4
    four=three+qmass
    target=F(297138236686954,10**15)
    assert four>target>OLD_TARGET
    unit=10**15
    print('D',D,'lambda',LAM,'T',T,'margin',MARGIN)
    print('extra polygon in s,v:',[(str(x),str(y)) for x,y in q])
    print('fourth sheet area',qmass,'=',float(qmass))
    print('three lower floor',F((three*unit).__floor__(),unit))
    print('four lower floor',F((four*unit).__floor__(),unit))


