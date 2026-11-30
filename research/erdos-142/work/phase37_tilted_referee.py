"""Rational polygon and independent mixed-row feasibility checks for a sloping seam.

Run with z3-solver on the Python path. Decimal strings for parameters are exact.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from pathlib import Path
import argparse
import sys
try:
    import z3 as z
except ImportError:
    sys.path.insert(0,str(Path(__file__).resolve().parent/'board-0086-review'/'lib'))
    import z3 as z
from phase37_seams_bottom import outer_sites
from phase37_seams import L,A,R
from torus_polygons import rect, cut, area, scale, add
from phase9_three_lift_certificate import interiors_overlap

def solve(a,b,c,t,start,eta=F(1,10**8),verbose=False):
    W=cut(rect(), [(1,0,a),(-2,-1,-2*b),(0,1,eta),(t,-1,t*(2*c-1))])
    tail=cut(W,[(1,0,start)])
    tags=[(0,0,W),(1,1,W),(0,1,tail)]
    old=[cut(p,[(-t,1,-t*c)]) for p in outer_sites()]
    old=[q for q in old if q]
    charge=t*(1-c)**2/2
    confidence=F(2971430496001119,10**16) + (2*area(W)+area(tail))/4 - charge
    if not W or not tail:
        return False,confidence,"empty"
    for i,j in combinations_with_replacement(range(len(old)),2):
        pp=add(old[i],old[j])
        if any(interiors_overlap(W,scale(pp,1,(-u,-v))) for u,v in product((0,1),repeat=2)):
            return False,confidence,("old+old",i,j)
    for i,j,q in tags:
        pp=scale(q,F(1,2),(F(i,2),F(j,2)))
        if any(interiors_overlap(pp,part) for part in old):
            return False,confidence,("intersection",i,j)
    def inside(poly,x,y):
        return z.And(*[(q[0]-p[0])*(y-p[1])>(q[1]-p[1])*(x-p[0])
                       for p,q in zip(poly,poly[1:]+poly[:1])])
    xm,ym,xe,ye=z.Reals("xm ym xe ye")
    for i,j,q in tags:
        solver=z.SolverFor('QF_LRA')
        solver.add(inside(W,xm,ym),inside(q,xe,ye),ye<=2*ym)
        partners=[]
        for k,l in product((-1,0,1),repeat=2):
            px=xm-(xe+i)/2+k
            py=ym-(ye+j)/2+l
            partners.append(z.Or(*(inside(part,px,py) for part in old)))
        solver.add(z.Or(*partners))
        if solver.check()!=z.unsat:
            return False,confidence,("mixed endpoint",i,j,str(solver.model()))
    if verbose:
        print("whole base area",area(W),"conditional third area",area(tail))
        print("tilted triangle charge",charge,"resulting lower area before conservative rounding",confidence,float(confidence))
        print("interior hull checks: old+old, intersection and all three mixed endpoint cases clear")
    return True,confidence,'passed'


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    for key,default in [('a','1/2'),('b','79/100'),('c','129/200'),('t','1/25'),('tail','29/50')]:
        ap.add_argument('--'+key,type=F,default=F(default))
    args=ap.parse_args()
    good,value,reason=solve(args.a,args.b,args.c,args.t,args.tail,verbose=True)
    if not good: print(reason);sys.exit(1)

