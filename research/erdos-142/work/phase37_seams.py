"""Exact complement on the doubled torus at the joint capped-ridge point."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from phase36_joint_ridge import data, E, ETA, TAGS
from torus_polygons import area, add, scale, hull, rect, cut, subtract, restrict

L,d,h,D=F(153,265),F(35,702),F(1,365),F(9,848)
polys,base,zero,A,R,corner,_ = data(L,d,h,D)
lifted=[scale(corner,F(1,2),(F(i,2),F(j,2))) for i,j in TAGS]

def box(poly):
    return tuple(f(p[i] for p in poly) for i in (0,1) for f in (min,max))

def boxes_overlap(a,b):
    return a[0]<b[1] and b[0]<a[1] and a[2]<b[3] and b[2]<a[3]

def subtract_wrapped(rem,step):
    for u,v in product((0,-1),repeat=2):
        obstacle=scale(step,1,(u,v))
        bb=box(obstacle)
        rem=[r for q in rem for r in (subtract(q,obstacle) if boxes_overlap(box(q),bb) else [q])]
        if not rem:break
    return rem

def zero_inside(cells,n=1):
    # The lower reciprocal boundary mx+b-g/(x+p) is concave.
    # Its tangent at the midpoint lies ABOVE it throughout each subinterval.
    for l,r,t,v,m,b,g,p in cells:
        for j in range(n):
            al=l+(r-l)*F(j,n); ar=l+(r-l)*F(j+1,n)
            mid=(al+ar)/2
            w=m+g/(mid+p)**2
            z=m*mid+b-g/(mid+p)-w*mid
            q=cut(rect(al,ar,0,1),[(-w,1,z),(t,-1,-v)])
            if q:yield q

def cut_pairs(rem, pairs):
    for p,q in pairs:
        rem=subtract_wrapped(rem,add(p,q))
        if not rem:break
    return rem

def main():
    rem=cut_pairs([rect()],combinations_with_replacement(polys,2))
    print('after affine old cells',len(rem),float(sum(map(area,rem))),flush=True)
    rem=cut_pairs(rem,((p,q) for p in lifted for q in polys+lifted))
    print('after top-layer additions',len(rem),float(sum(map(area,rem))),flush=True)
    zlist=list(zero_inside(zero,1))
    for k,z in enumerate(zlist):
        rem=cut_pairs(rem,((z,p) for p in polys+lifted+[z]+zlist[:k]))
    print('after inscribed zero sectors',len(rem),float(sum(map(area,rem))),flush=True)
    assert not rem


def inside_wrapped_polygons(shapes):
    """Potential sum regions in a fixed copy of the unit square."""
    result=[]
    for p,q in combinations_with_replacement(shapes,2):
        both=add(p,q)
        for u,v in product((0,-1),repeat=2):
            shape=scale(both,1,(u,v))
            bb=box(shape)
            if bb[1]<0 or bb[0]>1 or bb[3]<0 or bb[2]>1:continue
            result.append(shape)
    return result

def halfplanes(pp):
    for (a,b),(c,d) in zip(pp,pp[1:]+pp[:1]):
        yield b-d,c-a,(d-b)*a-(c-a)*b

def open_cover_on_line(shapes,domain,y_at_zero,slope):
    lo,hi=domain
    # Track only uncovered CLOSED segments of t on (t,y_at_zero+slope*t).
    gaps=[(lo,hi)]
    for pp in shapes:
        a,b=None,None
        for u,v,w in halfplanes(pp):
            coeff=u+v*slope
            const=v*y_at_zero+w
            if not coeff and const<=0:break
            if coeff>0:
                t=-const/coeff
                a=t if a is None else max(t,a)
            elif coeff<0:
                t=-const/coeff
                b=t if b is None else min(t,b)
        else:
            if a is None:a=lo-1
            if b is None:b=hi+1
            if a>=b:continue
            left=[(l,min(r,a)) for l,r in gaps if l<=a]
            right=[(max(l,b),r) for l,r in gaps if r>=b]
            gaps=left+right
    return sorted(gaps)

def precise():
    import sys
    from pathlib import Path
    try:import z3 as z
    except ImportError:
        sys.path.insert(0,str(Path(__file__).resolve().parent/'board-0086-review'/'lib'))
        import z3 as z
    shapes=inside_wrapped_polygons(polys+lifted+list(zero_inside(zero)))
    slope_const=1+2*A+R
    ranges=(open_cover_on_line(shapes,(F(0),F(1)),F(0),F(0)),
            open_cover_on_line(shapes,((slope_const-1)/2,F(1)),slope_const,F(-2)))
    trans=[[(y,x) for x,y in reversed(P)] for P in shapes]
    vertical=open_cover_on_line(trans,(F(0),F(1)),F(1,2),F(0))
    assert vertical==[(0,0),(1-2*E,1)]
    assert ranges==([(F(1,2),A+R/2)],[(A+R/2,A+3*R/4)])
    print('vertical exception y intervals',vertical)
    print('open polygon sums:',len(shapes))
    for ranges1 in ranges:
        print('residual x-interval(s)',ranges1, [tuple(map(float,row)) for row in ranges1])
    nu=lambda t:z.RealVal(str(t))
    x,y=z.Reals('x y')
    def inside(pp):
        return z.And([nu(u)*x+nu(v)*y+nu(w)>0 for u,v,w in halfplanes(pp)])
    sl=z.SolverFor('QF_LRA')
    sl.add(x>=0,x<1,y>=0,y<1,y!=0,2*x+y!=nu(slope_const),x!=nu(F(1,2)))
    for pp in shapes:sl.add(z.Not(inside(pp)))
    test=sl.check()
    print('uncovered base point off all three supporting lines:',test)
    if test==z.sat: print(sl.model())
    assert test==z.unsat
    return ranges

def excluded_segments():
    """Exact actual reciprocal floors, and slightly enlarged open affine polygons."""
    import sys
    from pathlib import Path
    try: import z3 as z
    except ImportError:
        sys.path.insert(0,str(Path(__file__).resolve().parent/'board-0086-review'/'lib'))
        import z3 as z
    nu=lambda q:z.RealVal(str(q))
    def physical(x,y):
        affine=[z.And([nu(u)*x+nu(v)*y+nu(w)>0 for u,v,w in halfplanes(q)])
                for q in polys+lifted]
        nonlinear=[z.And(nu(l)<x,x<=nu(r),y<nu(t)*x+nu(v),
                         (y-nu(m)*x-nu(b))*(x+nu(p)) > -nu(g))
                   for l,r,t,v,m,b,g,p in zero]
        return z.Or(affine+nonlinear)
    x,y,a,b=z.Reals('rx ry ra rb')
    start=A+R/2
    end=A+3*R/4
    k=1+2*A+R
    hits=[]
    for u,v in product((0,1),repeat=2):
        X,Y=x+a-u,y+b-v
        for i,seg in enumerate([z.And(Y==0, X>=nu(F(1,2)),X<=nu(start)),
                       z.And(X==nu(F(1,2)),Y>=nu(1-2*E),Y<1),
                       z.And(2*X+Y==nu(k),X>=nu(start),X<=nu(end),Y<1)]):
            sl=z.SolverFor('QF_NRA')
            sl.add(physical(x,y),physical(a,b),seg)
            r=sl.check()
            if r!=z.unsat:
                print('seam-image',u,v,i,r,sl.model() if r==z.sat else '')
                hits.append((u,v,i))
    assert not hits
    print('actual-site sum on the three seams: 12 nonlinear cases UNSAT',flush=True)
if __name__=='__main__':
    main()
    precise()
    excluded_segments()
