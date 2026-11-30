"""Direct polynomial check of the perspective gain on rows into a new wedge."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

try:
    import z3
except ImportError:
    sys.path.insert(0,str(Path(__file__).resolve().parent/'board-0086-review'/'lib'))
    import z3
from phase37_seams import halfplanes

def verify(roi,forms,old,pole,rho,only=None):
    z=z3; mx,my,ex,ey=z.Reals('mx my ex ey')
    def num(v):return z.RealVal(str(v))
    def site(p, x,y):
        return z.And([num(a)*x+num(b)*y+num(c)>0 for a,b,c in halfplanes(p)])
    tags=((0,0),(1,1),(0,1))
    cases=0
    for end,(i,j) in zip(forms,tags):
        for a,b in product((-1,0,1),repeat=2):
            px=(2*mx-ex+i)/2+a;py=(2*my-ey+j)/2+b
            allowed=old if only is None else [old[only]]
            s=z.SolverFor('QF_NRA')
            s.add(site(roi,mx,my),site(end,ex,ey),z.Or([site(p,px,py) for p in allowed if p]),
                  ey*(mx-num(pole)) < num(rho)*my*(ex-num(pole)))
            stat=s.check()
            if stat!=z.unsat:return False,(i,j,a,b),s.model()
            cases+=1
    return True,cases
