"""Independent referee of the cropped ridge plus a three-lift capped corner layer.

Reads the checked Lean polygonal witness, never the construction's Python code.
The optional row checks use Z3. The area proof uses Fractions only.
"""
import argparse
import re
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/'outputs'
L=F(371,639)
H=(3*L-1)/2
A=1-L+H
X=A-F(1,2)
D=F(1,220)
cap=F(2869,500000)
eta=F(1,10**8)
tags=((0,0),(0,1),(1,0))


def read_cells():
    pat=r'\((-?\d+(?:/\d+)?)\)'
    base_txt=(OUT/'RetunedRidgeBase.lean').read_text('utf-8-sig')
    zero_txt=(OUT/'RetunedRidgeCurves.lean').read_text('utf-8-sig')
    base=[tuple(map(F,re.findall(pat,line))) for line in base_txt.splitlines()
          if 'Cell.mk' in line and line.lstrip().startswith('Cell.mk')]
    zero=[tuple(map(F,re.findall(pat,line))) for line in zero_txt.splitlines()
          if re.match(r'def c[1-6] : Cell := ',line)]
    assert len(base)==17 and len(zero)==6
    assert {len(c) for c in base}=={6} and {len(c) for c in zero}=={8}
    return base,[(max(l,X+D),r,*c) for l,r,*c in zero if max(l,X+D)<r]


def lin_integral(m,b,l,r):
    return (r-l)*(b+m*(r+l)/2)


def area_bound(base,zero):
    J=sum(lin_integral(t-m,v-b,l,r) for l,r,m,b,t,v in base)
    old=J
    for l,r,t,v,m,b,g,p in zero:
        assert 0 < l+p < r+p and g>=0
        u=(r-l)/(r+l+2*p)
        # log((r+p)/(l+p)) >= 2*(u+u^3/3+...).
        loglo=2*sum(u**(2*i+1)/(2*i+1) for i in range(9))
        old += max(F(0),lin_integral(t-m,v-b,l,r)+g*loglo)
    assert eta < cap/2 < D and eta < cap-D
    new=3*(D-eta)**2/8-3*(D-cap/2)**2/4
    unit=10**15
    print('base area',J)
    print('six cropped old sectors plus base, lower floor',F((old*unit).__floor__(),unit))
    print('new capped-patch mass (all three tags)',new)
    print('combined area, lower floor',F(((old+new)*unit).__floor__(),unit))
    target=F(297138235128103,10**15)
    assert old+new>target
    print('verified target',target)
    return old+new


def check_geometry(base,zero,bins,exact):
    try:
        import z3 as z
    except ImportError:
        # Optional bundled solver for an existing checkout; external users may pip install z3-solver.
        sys.path.insert(0,str(ROOT/'work'/'board-0086-review'/'lib'))
        import z3 as z
    def num(x):
        return z.RealVal(str(x))
    def old(x,y):
        body=[z.And(num(l)<x,x<=num(r),num(m)*x+num(b)<y,y<num(t)*x+num(v))
              for l,r,m,b,t,v in base]
        for l,r,t,v,m,b,g,p in zero:
            if exact:
                body.append(z.And(num(l)<x,x<=num(r),y<num(t)*x+num(v),
                                  (y-num(m)*x-num(b))*(x+num(p)) > -num(g)))
                continue
            # The true floor mx+b-g/(x+p) is concave: each local secant is below it.
            def low(q):
                return m*q+b-g/(q+p)
            for i in range(bins):
                l0=l+(r-l)*F(i,bins)
                r0=l+(r-l)*F(i+1,bins)
                slope=(low(r0)-low(l0))/(r0-l0)
                body.append(z.And(num(l0)<x,x<=num(r0),y<num(t)*x+num(v),
                                  num(slope)*x+num(low(l0)-slope*l0)<y))
        return z.Or(body)
    def tri(x,y):
        return z.And(x<num(A+D), y<1, x+y>num(1+A+eta), 2*x+y<num(1+2*A+cap))
    def v(x,y):
        return x+y-num(1+A)
    x,y,a,b=z.Reals('x y a b')
    checks={}
    def run(label,f):
        solver=z.SolverFor('QF_NRA' if exact else 'QF_LRA')
        solver.add(f)
        r=solver.check()
        assert r==z.unsat,(label,r,str(solver.model()) if r==z.sat else '')
        checks[label]=checks.get(label,0)+1
    # If old1+old2 meets a double of a new physical midpoint, its base is in T.
    for u,t in product((0,1),repeat=2):
        run('old+old -> new',z.And(old(x,y),old(a,b),tri(x+a-u,y+b-t)))
    # All 3 physical charts are disjoint from the old witness.
    for i,j in tags:
        run('old/new disjoint',z.And(tri(x,y),old((x+i)/2,(y+j)/2)))
    # Parametrize physical old endpoint with the new middle/end BASES as variables.
    # p=(2m-e+2tm-te)/2 modulo 1. Try every parity by testing both signs and
    # the bounded integer translates explicitly, without assuming that p is inside a unit box.
    for i,j in tags:
        for u,t in product((-1,0,1),repeat=2):
            px=(2*x-a-i)/2+u
            py=(2*y-b-j)/2+t
            run('one old -> new with bad rank',
                z.And(tri(x,y),tri(a,b),2*v(x,y)>v(a,b),old(px,py)))
    # All-new: coordinate carries force matching endpoint tags; even integer shift
    # cannot mask a nonzero ordinary base discrepancy. Check each tag choice symbolically.
    d,e=z.Reals('d e')
    for (i,j),(k,l),(s,t) in product(tags,repeat=3):
        diffs=(x+a-2*d,y+b-2*e)
        # Absolute range of every base discrepancy is <1; explicit carries -2..2 suffice.
        pre=z.And(tri(x,y),tri(a,b),tri(d,e))
        branch=z.Or([z.And(diffs[0]+i+k-2*s==2*u,diffs[1]+j+l-2*t==2*w)
                     for u,w in product(range(-2,3),repeat=2)])
        run('all new, bad tags or nonordinary base',
            z.And(pre,branch,z.Or(i!=k,j!=l,diffs[0]!=0,diffs[1]!=0)))
    print('solver',z.get_version_string(),'exact nonlinear' if exact else f'concave secants/{bins}',
          'UNSAT',checks,flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--exact',action='store_true')
    cli.add_argument('--area-only',action='store_true')
    cli.add_argument('--bins',type=int,default=2)
    args=cli.parse_args()
    base,zero=read_cells()
    area_bound(base,zero)
    if not args.area_only:
        check_geometry(base,zero,args.bins,args.exact)

