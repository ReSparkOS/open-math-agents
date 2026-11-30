"""Exact modular-row feasibility tests on vertically translated old sum cuts."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

try:
    import z3
except ImportError:
    sys.path.insert(0, str(Path(__file__).parent / "board-0086-review/lib"))
    import z3


def row(t, eps, conditions=(), slant=F(3,2)):
    sol = z3.Solver()
    sol.add(*conditions)
    px, py, qx, qy, rx, ry = z3.Reals("px py qx qy rx ry")
    k, j = z3.Ints("k j")
    pts = [(px, py), (qx, qy), (rx, ry)]
    lev = [x+y for x,y in pts]
    for (x,y), s in zip(pts,lev):
        sol.add(x>0,y>0,x<1,y<1,s<F(31,24)+t,
                z3.Or(z3.And(x>F(1,2),s>F(2,3)+t,s<F(7,6)+t),
                      z3.And(x>F(1,2),y<F(1,2),s>F(7,6)+t+eps),
                      z3.And(x<F(1,2),y>F(1,2),s>F(7,6)+t+eps,s+x>slant+eps)))
    sol.add(px+rx==2*qx+k,py+ry==2*qy+j,k>=-1,k<=1,j>=-1,j<=1)
    s,u,v=lev
    def result(test):
        sol.push()
        sol.add(test)
        status=sol.check()
        witness=None if status != z3.sat else tuple(str(sol.model().eval(a)) for a in (px,py,qx,qy,rx,ry,k,j))
        sol.pop()
        return status,witness
    primary=result(k+j<0)
    secondary=[]
    for cx,cy,cz,kk in product(range(2),range(2),range(2),(-1,0,1)):
        d,e,f=[F(a,2) for a in (cx,cy,cz)]
        tags=[(x>F(1,2) if tag else x<F(1,2)) for (x,_),tag in zip(pts,(cx,cy,cz))]
        residual=2*kk*qx+F(kk*kk,2)-2*d*px-2*f*rx+4*e*qx+d*d+f*f-2*e*e
        status,witness=result(z3.And(*tags,k==kk,j==-kk,s-v<eps,v-s<eps,residual<0))
        if witness:
            secondary.append(witness)
    return primary,secondary

if __name__ == "__main__":
    for t in [F(0),-F(1,64),-F(1,200),F(1,200)]:
        print("t",t,row(t,F(1,10000)))
    t,eps=z3.Reals("t eps")
    print("range",row(t,eps,(t>=-F(1,32),t<=F(1,32),eps>0,eps<F(1,120))))
