"""Positive-trim signed-wall audit. Optional extra upper-height anchors are rational."""

import argparse
from fractions import Fraction as F
from math import isqrt
from phase23_piecewise_capped import tile, cells
from phase23_piecewise_slant import Slants
from phase23_slant_parameter_certificate import check_rows, logrange, z3
from phase23_clipped_pole import integrated_corner


A,B,c,h,T,D,H,K,_,_,C0 = tile.derive()
L,eps,C = tile.L,tile.eps,C0+tile.eps
half = F(1,2)


class SharpSupports(Slants):
    """Use rational contacts on the sharp radical wall via its inverse equation."""
    def __init__(self,tile,fractions,top):
        super().__init__(tile,(),top,old_gap_factor=2)
        ell=tile.L-half
        self.contacts=[]
        for frac in fractions:
            u=tile.xi*frac
            assert tile.xi/2<u<tile.xi<ell
            r=(2*ell*u+tile.xi*u-2*u*u-tile.xi*ell)/(tile.xi-u)
            derivative=(tile.xi-u)/(r+2*ell+tile.xi-4*u)
            assert 0<r<self.D and 0<derivative<half
            intercept=u-r*derivative
            self.tangents.append((intercept/tile.xi,derivative/tile.xi))
            self.slants.append((self.T+intercept+derivative*self.D,1-2*derivative))
            self.contacts.append((r,u))


def old_width(profile):
    gap=profile.old_gap
    lines=[(tile.xi*(lam+2*mu*c),-2*tile.xi*mu) for lam,mu in profile.tangents]
    slopes=[]
    for l,r,(p,q) in cells(lines,B+eps,c):
        for y in (l,r):
            tau=p+q*y
            assert tau==profile.displacement(y)>=0
            left=F(3,2)+gap-tau-y
            right=y-half+tau
            assert max(0,y-1)<left<min(half,y-half)
            assert max(half,y-1)<right<min(y,1)
            assert 1-right+half-left==half-gap
        assert abs(1+q)<=gap/eps
        slopes.append(1+q)
    return max(slopes), (F(1,4)-(A-half)**2)/2+(c-1)/2-eps/2-gap*(c-B-eps)


def area(profile, cap):
    _, old=old_width(profile)
    D0=(h-D)/2
    seg=profile.roof_intervals()
    assert seg[0][1]>2*cap and 0<eps<D0<K<L-half
    uncut=sum((r-l)*(b+s*(l+r)/2) for l,r,s,b in seg)
    zl=zu=F(0)
    for l,r,s,b in seg:
        p,q=2*l,min(half,2*r)
        if q<=p:
            continue
        s/=2
        ratio=2*C*(b+2*s*C)
        rat=(q-p)*(2*(b+s*C)+s*(q+p))
        lo,hi=logrange((C-p/2)/(C-q/2))
        zl+=rat-max(ratio*lo,ratio*hi)
        zu+=rat-min(ratio*lo,ratio*hi)
    # The two zero-sheet recipes agree off [0,2*cap], where R(a)=h.
    lq,uq=logrange(C/(C-cap))
    zl+=h*(2*C*lq-2*cap-cap*cap/(2*(C-cap)))
    zu+=h*(2*C*uq-2*cap-cap*cap/(2*(C-cap)))
    assert all(s>=0 or s*C+b>=0 for l,r,s,b in seg)
    zero=uncut-(1+eps)*zu, uncut-(1+eps)*zl+eps*H/2
    cutlo,cuthi=integrated_corner(eps,D0,cap,F(0))
    E=[(b+g*(D-h),2*g) for b,g in profile.slants]
    for l,r,(b,s) in cells(E,D0,K):
        assert s>0 and b+s*l>cap
        assert b+s*l==profile.left(D+2*l) and b+s*r==profile.left(D+2*r)
        lo,hi=integrated_corner(l,r,b,s)
        cutlo+=lo; cuthi+=hi
    return old+(2*(uncut-eps/2-cuthi)+zero[0])/4,old+(2*(uncut-eps/2-cutlo)+zero[1])/4


def score_checks(profile, cap):
    a,n,b,m=z3.Reals("endpoint_a endpoint_n middle_a middle_n")
    def phi(x,C):
        return C-z3.If(x>cap,x,cap)
    def box(x,y):
        return z3.And(x>0,x<half,y>eps,y<H,x+y<L)
    def linroof(x,y):
        return z3.Or(y<h,x>profile.left(y))
    G=[box(a,n),box(b,m)]
    def no(*terms):
        s=z3.SolverFor("QF_NRA")
        s.add(*terms)
        res=s.check()
        assert res==z3.unsat,(res,s.model() if res==z3.sat else s.reason_unknown())
    no(*G,n>2*m,n*(C0-b)>=m*(C0-a),n*phi(b,C0)<m*phi(a,C0))
    z=D+2*m
    no(*G,linroof(a,n),n>z,m<K,z3.Or(m*(C0-cap)<z*phi(b,C0),
       z3.And(z>h,m*phi(profile.left(z),C0)<z*phi(b,C0))),n*phi(b,C0)<m*phi(a,C0))
    no(*G,n>2*m,n*phi(b,C0)>=m*phi(a,C0),n*phi(b,C)<(1+eps)*m*phi(a,C))
    score=(1+eps)*profile.roof(a/2)*phi(a,C)<n*phi(a/2,C)
    no(*G,linroof(b,m),2*b<a,score,n*phi(b,C)<(1+eps)*m*phi(a,C))
    no(box(a,n),score,n<=K)
    assert C0>half>cap>0 and (1+20_000_000_000*eps)*(C-half)/(C-cap)>F(5,2)


def round_result(lo,hi):
    U=10**12
    i,j=(lo*U).__floor__(),(hi*U).__ceil__()
    p,q=F(i,U),F(j,U)
    ln2l,ln2u=logrange(F(2))
    kl=isqrt((U**2*4*logrange(1/q)[0]/ln2u).__floor__())
    ku=isqrt((U**2*4*logrange(1/p)[1]/ln2l).__floor__())+1
    return i,j,kl,ku


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--top",nargs="+",type=F,default=[F(19,100)])
    parser.add_argument("--cap",type=F,default=F(1,384))
    parser.add_argument("--implicit",nargs="+",type=F,help="contact values u/xi on the sharp wall")
    args=parser.parse_args()
    if args.implicit:
        profile=SharpSupports(tile,args.implicit,args.top)
    else:
        profile=Slants(tile,(F(1,48),F(3,32),F(1,6)),args.top,old_gap_factor=2)
    print("Top anchors",args.top,"cap",args.cap,"old separator",profile.old_gap,flush=True)
    print("Largest absolute upper-level slope of s+tau(s):",old_width(profile)[0],flush=True)
    profile.verify_old_width()
    rows=check_rows(tile,profile)
    assert sum(rows.values())==211
    score_checks(profile,args.cap)
    result=round_result(*area(profile,args.cap))
    assert result[3]<2649522256447
    print("216 UNSAT. With outward rounding and unit 10^-12, area and coefficient are",result)
