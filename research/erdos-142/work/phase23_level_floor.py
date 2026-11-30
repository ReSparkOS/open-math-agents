"""Add a third convex perspective depending only on the level. Fixed positive trims."""

from fractions import Fraction as F
from phase23_signed_wall_capped import (
    C,C0,D,H,h,K,L,area,score_checks,round_result,tile,SharpSupports,eps,half,z3)
from phase23_slant_parameter_certificate import check_rows
from phase23_clipped_pole import integrated_corner


first=tuple(map(F,("51/100","27/50","57/100","3/5","63/100","33/50","69/100","18/25","73/100")))
top=tuple(map(F,("187/1000","189/1000","191/1000","193/1000","97/500")))
profile=SharpSupports(tile,first,top)
level_b=F(1,10**6)
stop=(h-D)/2-F(1,10**5)


def floor_gain(x):
    gamma=(C-x)/h
    # Add this guard only below stop. Its endpoint floor beats the old maximum
    # flat denominator even at z=D+2*stop, so the two partial guard charges
    # can be compared exactly. Here z<h and the shoulder is absent.
    assert (1+eps)*(level_b+gamma*(D+2*stop)) < C0-x
    assert 0<eps<stop<(h-D)/2<K
    old_lo,old_hi=integrated_corner(eps,stop,x,F(0))
    # Deficit for the replacement guard:
    # 1/2 - C0 + (1+eps)*n*(b+gamma*(D+2n))/(D+2n).
    base=C0-(1+eps)*(level_b+gamma*D)
    growth=-2*(1+eps)*gamma
    # The integrator can charge any root uncertainty by the interval width:
    # on the entire interval this absolute positive deficit is less than 1.
    assert half-C0+(1+eps)*stop*(level_b+gamma*(D+2*stop))/D<1
    new_lo,new_hi=integrated_corner(eps,stop,base,growth)
    return (old_lo-new_hi)/2, (old_hi-new_lo)/2


def extra_checks(cap):
    gamma=(C-cap)/h
    a,n,b,m=z3.Reals("a n b m")
    def phi(t): return C-z3.If(t>cap,t,cap)
    def lev(t): return level_b+gamma*t
    def box(a,n): return z3.And(a>0,a<half,n>eps,n<H,a+n<L)
    def no(*conditions):
        s=z3.SolverFor("QF_NRA")
        s.add(*conditions)
        result=s.check()
        assert result==z3.unsat,(result,s.model() if result==z3.sat else s.reason_unknown())
    z=D+2*m
    # Direct level advance on every odd return.
    no(box(a,n),box(b,m),n>2*m,n*lev(m)<(1+eps)*m*lev(n))
    # For the additional eligible middles, level score at the lower endpoint
    # pays the old abscissa-dependent score at the middle, with positive slack.
    no(box(a,n),box(b,m),n>z,m<stop,
       (1+eps)*m*lev(z)<z*(C0-z3.If(b>cap,b,cap)),n*phi(b)<(1+eps)*m*lev(n))
    # A retained zero endpoint pays ALL level-only middles by its original
    # score, including those on which the level score is larger.
    no(box(a,n),box(b,m),(1+eps)*profile.roof(a/2)*phi(a)<n*phi(a/2),
       n*lev(m)<(1+eps)*m*phi(a))
    assert level_b>0 and C0>half>=cap and level_b+gamma*H<1 and C<1
    # (1+eps)^(1/eps)>=2 via Bernoulli, then exponentiate this forty times.
    assert 10**9*eps==1 and min(level_b,C-half)*2**40 > F(5,2)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--cap",type=F,default=F(1,560))
    args=parser.parse_args()
    cap=args.cap
    profile.verify_old_width()
    assert sum(check_rows(tile,profile).values())==211
    score_checks(profile,cap)
    extra_checks(cap)
    lo,hi=area(profile,cap)
    gainlo,gainhi=floor_gain(cap)
    assert F(0)<gainlo<=gainhi
    print("Three additional mixed-return systems UNSAT. Gain in 10^-12 units:",
          (gainlo*10**12).__floor__(),(gainhi*10**12).__ceil__())
    print("Positive-trim area and coefficient in 10^-12 units:",round_result(lo+gainlo,hi+gainhi))
