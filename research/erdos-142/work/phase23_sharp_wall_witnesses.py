"""Symbolic exact checks for extremal upper-right rows of the paired slant."""

from fractions import Fraction as F
from phase23_signed_wall_capped import tile,L,C0,h,H,K,D,c,B,half,z3,SharpSupports


xi=tile.xi
ell=L-half
M=C0-half
r,u,w,n,b,S=z3.Reals("r sharp_first wall middle_n middle_b split")
roots=[r>0,r<D,u>=xi/2,u<xi,-2*u*u+(r+2*ell+xi)*u==xi*(r+ell)]
v=(xi+r)/2-r*M/(H-r)
standard=(F(27,50),F(13,20),F(18,25))
signed=(F(47,250),F(19,100),F(24,125),F(97,500))
profile=SharpSupports(tile,standard,signed)
checks=0


def check(premises, condition):
    global checks
    s=z3.SolverFor("QF_NRA")
    s.add(*premises,z3.Not(condition))
    res=s.check()
    assert res==z3.unsat,(res,s.model() if res==z3.sat else s.reason_unknown())
    checks+=1


def main():
    # Algebraic sufficiency for *any* upper row obeying the displayed box.
    geom=[*roots,n>=0,2*n+r<=H,n+b>=ell,2*b>=S]
    residual=r*(b-xi)+n*(S-xi)
    check(geom+[S>=2*u],residual>=0)
    check(geom+[S>=2*v],residual>=0)
    check(roots,z3.And(v>0,u>xi/2,u<ell))
    check(roots,(u<=v)==(2*(ell-u)+r<=H))
    # All contact sites lie above the corner trims. The worst top abscissa is
    # separated from the rising shoulder, and both abscissae avoid the cap.
    plateau=profile.left(H)
    for first in (True,False):
        eq=roots+([u<=v] if first else [v<=u])
        contact=u if first else v
        nm=ell-u if first else (H-r)/2
        ne=2*nm+r
        bm=ell-nm
        be=2*(bm-contact)
        ae=L-ne-be
        check(eq,z3.And(nm>K,ne>K,nm<h,ne<=H,bm>0,be>=0,ae>plateau,ae<half))
        check(eq,r*(bm-xi)+nm*(2*contact-xi)==0)
    # For the first branch a slight reduction of virtual clearance makes the
    # rank margin strictly negative. For the second branch the residual is
    # exactly 2*nm*(w-v) at its top endpoint. Open rows follow by continuity.
    check(roots+[w>=0,w<u], r*(w-xi)+(ell-w)*(2*w-xi)<0)
    check(roots+[w<v], r*(ell-(H-r)/2-xi)+(H-r)/2*(2*w-xi)<0)
    print(checks,"universal rational-polynomial tests of both sharp contacts: all UNSAT")
    print("Plateau starts at", plateau, "; signed-contact limiting endpoint is at least",
          1-L+xi-2*D*M/(H-D))


if __name__=="__main__":
    main()
