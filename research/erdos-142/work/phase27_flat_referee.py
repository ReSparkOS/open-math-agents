"""Independent rational quadrature and reflected-row tests for the flat tile.

Requires Python 3.10+; --rows optionally requires z3-solver. No project imports.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product, combinations_with_replacement
from math import isqrt

eps=F(1,10**9)
xi=2*eps
delta=F(3,67)
A,L=F(7,12),F(7,12)
B,cap=F(13,12),F(29,24)
h,H=F(1,4),F(3,8)
half=F(1,2)
C=L-eps
C0=L-xi
a0=F(1,12)+xi-delta
beta=F(1,4)-delta
turn=(L-H+beta)/2
tags=((0,0),(0,1),(1,0))


def f(line,t):
    return line[0]+line[1]*t


def linear_int(line,l,r):
    return (r-l)*f(line,(r+l)/2)


def old_section(slo,shi,lower,upper):
    lines=lower+upper
    cuts={slo,shi}
    for p,q in combinations(lines,2):
        if p[1]!=q[1]:
            x=F(p[0]-q[0],q[1]-p[1])
            if slo<x<shi:
                cuts.add(x)
    area=F(0)
    for l,r in zip(sorted(cuts),sorted(cuts)[1:]):
        mid=(l+r)/2
        width=min(f(v,mid) for v in upper)-max(f(v,mid) for v in lower)
        area+=(r-l)*max(0,width)
    return area


def log_interval(x):
    assert 1<=x<=4
    y=(x-1)/(x+1)
    terms=105
    z=y
    result=F(0)
    for i in range(terms):
        result+=2*z/(2*i+1)
        z*=y*y
    return result,result+2*z/((2*terms+1)*(1-y*y))


def shape(x,extended=False):
    # Active branch of min(h+max(0,x-a0),H,L-x).
    if x<a0:
        return h,0
    if x<a0+H-h:
        return h-a0,1
    if extended and beta<x:
        if x<turn:
            return H-beta,1
        return L,-1
    if x<L-H:
        return H,0
    return L,-1


def positive_pieces(pol,l,r):
    def val(x):
        return pol[0]+x*(pol[1]+x*pol[2])
    cuts={l,r}
    if pol[2]:
        t=-pol[1]/(2*pol[2])
        if l<t<r:
            cuts.add(t)
    for v,w in zip(sorted(cuts),sorted(cuts)[1:]):
        if min(val(v),val(w))>=0:
            yield v,w,True
        elif max(val(v),val(w))<=0:
            continue
        else:
            x,y=v,w
            left_positive=val(x)>0
            for _ in range(90):
                m=(x+y)/2
                if (val(m)>0)==left_positive:
                    x=m
                else:
                    y=m
            if left_positive:
                yield v,x,True
            yield x,y,False
            if not left_positive:
                yield y,w,True


def area(extended=False):
    # Horizontal levels use physical (s,x)=(x+y,x), determinant one.
    left=[(0,0),(-1,1)]
    right=[(1,0),(0,1)]
    lo=old_section(A,B,left+[(half,0),(half+delta+A,-1)],right)
    ur=old_section(B+eps,cap,left+[(half,0),(xi-half,1)],right)
    ul=old_section(B+eps,cap,left+[(F(3,2)+eps-xi,-1)],right+[(half,0),(-half,1)])
    stops={0,half}
    breaks=(a0,a0+H-h,L-H,beta,turn) if extended else (a0,a0+H-h,L-H)
    for x in breaks:
        for y in (x,2*x):
            if 0<y<half:
                stops.add(y)
    odd=zero_lo=zero_hi=F(0)
    for l,r in zip(sorted(stops),sorted(stops)[1:]):
        mid=(l+r)/2
        u,v=shape(mid,extended)
        b,s=shape(mid/2,extended)
        m=F(s,2)
        # Whole odd sections assume no supplementary low guard. The zero
        # score floor is above eps throughout, by the weaker displayed bound.
        assert h*(C-half)/C > eps
        odd+=linear_int((u-eps,v),l,r)
        pol=(C*(u-(1+eps)*b),
             v*C-u/2-(1+eps)*(m*C-b),
             -F(v,2)+(1+eps)*m)
        k0=2*(C*m+b)
        k1=2*m
        rem=C*(b-k0)
        for p,q,sure in positive_pieces(pol,l,r):
            if not sure:
                zero_hi+=half*(q-p)
                continue
            if p==q:
                continue
            logs=log_interval((C-p/2)/(C-q/2))
            correction=[2*(1+eps)*rem*lx for lx in logs]
            base=linear_int((u-(1+eps)*k0,v-(1+eps)*k1),p,q)
            zero_lo+=base-max(correction)
            zero_hi+=base-min(correction)
    theta_lo=lo+ur+ul+(2*odd+zero_lo)/4
    theta_hi=lo+ur+ul+(2*odd+zero_hi)/4
    return (lo,ur,ul),odd,(zero_lo,zero_hi),(theta_lo,theta_hi)


def decimal_interval(l,r,precision):
    den=10**precision
    return (l*den).__floor__(),(r*den).__ceil__()


def check_physical_rows(extended=False,window_file=None):
    try:
        import z3
    except ImportError:
        import sys
        from pathlib import Path
        sys.path.insert(0,str(Path(__file__).parent/'board-0086-review/lib'))
        import z3
    print('z3-solver',z3.get_version_string(),flush=True)
    def top_cap(a):
        return z3.If(a>beta,H+a-beta,H) if extended else H
    def roof(a):
        wall=z3.If(a>a0,h+a-a0,h)
        top=z3.If(wall<top_cap(a),wall,top_cap(a))
        return z3.If(L-a<top,L-a,top)
    def strip(a,n):
        return z3.And(a>0,a<half,n>eps,n<top_cap(a),a+n<L,z3.Or(n<h,a>n-h+a0))
    def zero(a,n):
        return (1+eps)*roof(a/2)*(C-a)<n*(C-a/2)
    def old(x,y):
        s=x+y
        return z3.And(x>0,x<1,y>0,y<1,s<cap,z3.Or(
            z3.And(x>half,s>A,s<B,x-half+s-A>delta),
            z3.And(x>half,s>B+eps,y<half-xi),
            z3.And(x<half,y>half,s>B+eps,x+s>1+half+eps-xi)))
    def coords(a,n,tag):
        return (1-a+tag[0])/2,(1-L+a+n+tag[1])/2
    def height(x,y):
        fx=z3.If(x<half,x,x-half)
        return (24/eps**2)*(x+y)**2+6*fx**2
    counts=Counter()
    def no(name,clauses):
        s=z3.SolverFor('QF_NRA')
        s.set(timeout=20000)
        s.add(*clauses)
        res=s.check()
        if res!=z3.unsat:
            raise ValueError(name,res,s.model() if res==z3.sat else s.reason_unknown())
        counts[name]+=1

    x,y,xx,yy=z3.Reals('x y X Y')
    a,n,b,m,t,v=z3.Reals('a n b m t v')
    for i,j in product((-1,0,1),repeat=2):
        # Reflect about the physical midpoint. Both equations are ordinary
        # real equalities after the two explicitly enumerated integer carries.
        rx,ry=1-b+i,1-L+b+m+j
        no('two old to new',[strip(b,m),old(x,y),old(rx-x,ry-y)])
        for tag in tags:
            ex,ey=coords(a,n,tag)
            ret=[strip(a,n),strip(b,m),old(rx-ex,ry-ey)]
            if tag==(0,0):
                ret.append(zero(a,n))
            no('actual mixed score ratio',ret+[n*(C-b)<(1+eps)*m*(C-a)])
        for first,last in combinations_with_replacement(tags,2):
            ex,ey=coords(a,n,first)
            tx,ty=coords(t,v,last)
            no('new midpoint and tag lifting',[strip(a,n),strip(t,v),strip(b,m),
               ex+tx==rx,ey+ty==ry,z3.Or(first!=last,a+t!=2*b,n+v!=2*m)])
        mx,my=(x+xx+i)/2,(y+yy+j)/2
        no('ordinary chord on old points',[old(x,y),old(xx,yy),old(mx,my),
           height(x,y)+height(xx,yy)-2*height(mx,my)<(x-xx)**2+(y-yy)**2])
    for tag in tags:
        ex,ey=coords(a,n,tag)
        no('old and new disjoint',[strip(a,n),old(ex,ey)])
    if window_file is not None:
        import re
        from pathlib import Path
        source=Path(window_file).read_text(encoding='utf8')
        cells=[list(map(F,re.findall(r'\(([^()]+)\)',line)))
               for line in source.splitlines() if line.strip().startswith('Cell.mk ')]
        assert len(cells)==49
        physical=[old(x,y)]
        for i,j in tags:
            ax=1-2*x+i
            nx=2*(x+y)-i-j-2+L
            physical.append(z3.And(strip(ax,nx),True if i+j else zero(ax,nx)))
        total=F(0)
        for l,r,m,b,M,B in cells:
            assert l<r and all((M-m)*v+B-b>=0 for v in [l,r])
            total+=(r-l)*((M-m)*(r+l)/2+B-b)
            no('actual inner cell inclusion',[l<x,x<r,m*x+b<y,y<M*x+B,z3.Not(z3.Or(*physical))])
        for c,d in combinations(cells,2):
            v,w=max(c[0],d[0]),min(c[1],d[1])
            assert v>=w or any(all(a[4]*t+a[5]<=b[2]*t+b[3] for t in (v,w))
                               for a,b in ((c,d),(d,c)))
        assert total==F(re.search(r'def area : ℝ := (\d+/\d+)',source)[1])
        print('independently integrated inner window',total)
    print('UNSAT exact physical queries',dict(counts),'; total',sum(counts.values()),flush=True)


def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--rows',action='store_true')
    args.add_argument('--extension',action='store_true',help='apply the selective roof extension')
    args.add_argument('--window',help='optionally verify an emitted FlatCornerWindow.lean against this tile')
    options=args.parse_args()
    old,odd,zero,theta=area(options.extension)
    print('old incl. diagonal cut, per piece',*old)
    print('one odd sheet in base coordinates',odd)
    print('zero sheet, base trillionths',*decimal_interval(*zero,12))
    units=10**15
    tl,th=decimal_interval(*theta,15)
    print('full physical area / 10^15',tl,th)
    l2,u2=log_interval(F(2))
    cl=4*log_interval(units/F(th))[0]/u2
    ch=4*log_interval(units/F(tl))[1]/l2
    coefunits=10**12
    print('full area coefficient / 10^12',isqrt((cl*coefunits**2).__floor__()),1+isqrt((ch*coefunits**2).__floor__()))
    lower_poly=lambda m:(h+2*m)*(C0-half)-m*(C0-a0-2*m)
    minimum=lower_poly((H-h)/2)
    assert 4*((H-h)/2)+C0-1+a0 < 0 and minimum>F(1,200)
    print('lower old mixed rank surplus >',minimum)
    if options.rows or options.window:
        check_physical_rows(options.extension,options.window)


if __name__=='__main__':
    main()
