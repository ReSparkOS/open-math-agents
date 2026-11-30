"""All-carry checks above L=1/2, with one or both new-base coordinates truncated.

The first calculation is exact on the entire indicated polytope. The area
calculation uses numerical integration independently in ordinary old levels
and doubled new levels. Individual decimals are exploratory.
"""
from fractions import Fraction as Q
from math import isqrt, sqrt
from phase19_old_level_rows import z3


def all_rows(also_cap_b):
    d,L,eps,v=z3.Reals("d L eps v")
    A,B,c=Q(3,4)-d/2,Q(5,4)-d/2,(3-L)/2
    T=B-1
    h=L-d
    D=Q(1,2)-h
    domain=[d>=Q(1,6), d<=Q(1,2), L>=Q(1,2), v>=0, 2*v<=d-T,
            h+2*v<=Q(1,2), eps>=0]
    tags=((0,0),(1,0),(0,1))
    counts={}

    def exclude(name,*constraints):
        s=z3.Solver()
        s.add(*domain,*constraints)
        status=s.check()
        assert status==z3.unsat,(name,status,s.model() if status==z3.sat else "")
        counts[name]=counts.get(name,0)+1

    def pair(name): return z3.Reals(name+"x "+name+"y")
    p,q,e,m,f=map(pair,("p","q","e","m","f"))

    def old(p):
        x,y=p
        s=x+y
        return z3.And(x>0,x<1,y>0,y<1,s<c,z3.Or(
            z3.And(x>Q(1,2),s>A,s<B),
            z3.And(x>Q(1,2),y<Q(1,2),s>B+eps),
            z3.And(x<Q(1,2),y>Q(1,2),s>B+eps,s+x>Q(3,2)+eps)))

    def n(p): return L-p[0]-p[1]
    def box(p):
        a,b=p
        return z3.And(a>0,a<Q(1,2),b>0,b<Q(1,2) if also_cap_b else True,n(p)>0,n(p)<h+v)
    def strip(p): return z3.And(box(p),z3.Or(n(p)<=h,n(p)<=h+p[0]-T))
    def lift(p,t): return tuple((1-x+i)/2 for x,i in zip(p,t))
    def row(x,y,z):
        k,j=z3.Ints("kx ky")
        return z3.And(x[0]+z[0]==2*y[0]+k,x[1]+z[1]==2*y[1]+j)

    for mt in tags:
        y=lift(m,mt)
        exclude("disjoint",old(p),box(m),p[0]==y[0],p[1]==y[1])
        exclude("old-old",old(p),old(q),strip(m),row(p,y,q))
        for et in tags:
            end=lift(e,et)
            mixed=(old(p),strip(e),strip(m),row(p,y,end))
            if et==(0,0):
                exclude("zero",*mixed,z3.Or(2*m[0]>=e[0],sum(p)>=B))
                exclude("variable roof",*mixed,n(m)>h,n(m)>=h+e[0]/2-T)
            else:
                exclude("odd upper",*mixed,sum(p)>B,
                        z3.Or(n(e)<=2*n(m),e[1]>=2*m[1]))
                exclude("odd lower",*mixed,sum(p)<B,
                        z3.Or(n(e)<=D+2*n(m),2*n(m)>=h+v-D))
            for ft in tags:
                exclude("all new",box(e),box(m),box(f),row(end,y,lift(f,ft)),
                        z3.Or(et!=ft,e[0]+f[0]!=2*m[0],e[1]+f[1]!=2*m[1]))
    print("Every real 1/6<=d<=1/2, L>=1/2, 0<=2v<=d-T, h+2v<=1/2, eps>=0;",
          "b<1/2" if also_cap_b else "no cap on b", counts)


def limiting_area(d,L,also_cap_b=False):
    """Doubled diagonal sections of the exact shoulder, zero patch and lower trim."""
    from scipy.integrate import quad
    T=.25-d/2
    h=L-d
    v=min((d-T)/2,(.5-h)/2)
    D=.5-h
    H=h+v
    corner=max(0.,(H-D)/2)
    A=.75-d/2
    c=(3-L)/2
    assert .5<=L<1 and 0<T<d and h>0 and H<2*h and 1<c<=1.25
    old=(.25-(A-.5)**2)/2+(c-1)/2

    def width(n):
        low=max(0.,L-n-.5 if also_cap_b else 0.,T+n-h if n>h else 0.)
        bmin=0.
        if 0<n<corner:
            z=D+2*n
            # Every lower-return endpoint has en>z. When z>=h the shoulder
            # forces ae>T+z-h, increasing its root score strictly.
            endpoint_a=max(0.,T+z-h) if z>=h else 0.
            bmin=max(0.,n*((L-endpoint_a)/z-1))
        high=min(.5,L-n-bmin)
        if high<=low: return 0.
        odd=high-low
        # Split only at every possible equality of the two zero inequalities.
        roots=[low,high]
        for roof in (h,H):
            first=L*(roof-n)/(roof-n/2)
            if low<first<high: roots.append(first)
        mid=h-T-(n+L)/2
        disc=mid**2-2*L*(n-h+T)
        if disc>0:
            for val in (-mid-sqrt(disc),-mid+sqrt(disc)):
                if low<val<high: roots.append(val)
        roots.sort()
        zero=0.
        for left,right in zip(roots,roots[1:]):
            a=(left+right)/2
            if n*(L-a/2)>(h+min(v,max(0.,a/2-T)))*(L-a):
                zero+=right-left
        return (2*odd+zero)/4

    cuts=sorted({0.,H,*[x for x in (h,corner,(h-D)/2,L-.5) if 0<x<H]})
    base=sum(quad(width,l,r,epsabs=1e-12,epsrel=1e-11,limit=250)[0]
             for l,r in zip(cuts,cuts[1:]))
    return old+base


def exact_thirds():
    from phase19_slide_optimum import log_bounds
    L,h,d,T,D=Q(3,5),Q(3,10),Q(3,10),Q(1,10),Q(1,5)
    n=z3.Real("middle_n")
    z=D+2*n
    for premise,failure in (([0<n,n<=Q(1,20)], Q(1,10)*z<n*L),
                            ([Q(1,20)<=n,n<Q(1,10)], Q(1,10)*z<n*(L-2*n))):
        s=z3.Solver()
        s.add(*premise,failure)
        assert s.check()==z3.unsat
    A=Q(3,4)-d/2
    c=(3-L)/2
    old=(Q(1,4)-(A-Q(1,2))**2)/2+(c-1)/2
    # Roof values at a=0,1/10,1/5,1/2; integrate its three linear pieces.
    odd=(h*T+T*(h+Q(2,5))/2+Q(3,10)*(Q(2,5)+Q(1,10))/2)/2
    assert old==Q(11,50) and odd==Q(7,100)
    # The zero site is possible precisely when a lies between 0 and 2/5,
    # with the same roof and lower boundary
    # max(3/10,1/5+a/2)*(3/5-a)/(3/5-a/2).
    # Its roof integrates to 1/8. The two successive lower integrals are
    # 3/25 - (9/25)*log(6/5) and 13/50 - (24/25)*log(5/4).
    constant=old+odd+(Q(1,8)-Q(3,25)-Q(13,50))/4
    assert constant==Q(181,800)
    lo1,hi1=log_bounds(Q(6,5))
    lo2,hi2=log_bounds(Q(5,4))
    lo=constant+Q(9,100)*lo1+Q(6,25)*lo2
    hi=constant+Q(9,100)*hi1+Q(6,25)*hi2
    assert Q("0.29621339242686")<lo<hi<Q("0.29621339242688")
    print("Exact three-fifths interval: 0.29621339242686 < area < 0.29621339242688.")


def lower_area(d,L,bins=16000):
    """A rational inner Riemann bound, including low-corner/zero-sheet overlap."""
    half=Q(1,2)
    h,T=L-d,Q(1,4)-d/2
    D=half-h
    v=min((d-T)/2,D/2)
    H=h+v
    assert 0<v and H<2*h and D>0 and L>=half
    corner=(H-D)/2
    A,c=Q(3,4)-d/2,(3-L)/2
    old=(Q(1,4)-(A-half)**2)/2+(c-1)/2
    assert 1<c<=Q(5,4)
    cuts=sorted({Q(0),H,*[x for x in (h,corner,(h-D)/2) if 0<x<H]})
    scale=10**12
    rounded_area=0
    for start,end in zip(cuts,cuts[1:]):
        count=max(1,int(bins*(end-start)/H))
        width=(end-start)/count
        for i in range(count):
            l=start+i*width
            r=l+width
            low=max(Q(0),T+r-h) if l>=h else Q(0)
            hi=min(half,L-r)
            if r<=corner:
                z=D+2*l
                ae=max(Q(0),T+z-h) if z>=h else Q(0)
                hi=min(hi,L-r*(L-ae)/z)
            if hi<=low:
                continue
            odd=hi-low
            # On each a interval the required roof for the zero score is constant
            # or affine. Using n=l gives a subset of every n-section in this bin.
            zero=Q(0)
            for p0,p1,kind in ((low,min(hi,2*T),"low"),(max(low,2*T),min(hi,2*(T+v)),"slope"),
                               (max(low,2*(T+v)),hi,"high")):
                if p1<=p0:
                    continue
                if kind!="slope":
                    roof=h if kind=="low" else H
                    boundary=(roof-l)*L/(roof-l/2)
                    zero+=max(Q(0),p1-max(p0,boundary))
                else:
                    m=h-T-(l+L)/2
                    disc=m*m-2*L*(l-h+T)
                    if disc<=0:
                        zero+=p1-p0
                    else:
                        upper_root=Q(isqrt(disc.numerator*scale**2//disc.denominator)+1,scale)
                        zero+=max(Q(0),min(p1,-m-upper_root)-p0)
                        zero+=max(Q(0),p1-max(p0,-m+upper_root))
            value=width*(2*odd+zero)/4
            rounded_area+=value.numerator*scale**2//value.denominator
    return old+Q(rounded_area,scale**2)


if __name__=="__main__":
    all_rows(True)
    all_rows(False)
    exact_thirds()
    improved=lower_area(Q(17,56),Q(49,80))
    assert improved>Q('0.29623')
    print('Beyond the original wall, d=17/56, L=49/80, exact limiting-area lower bound:',improved)
    for d,L in ((.25,.5),(.28,.52),(.30,.54),(.32,.56),(.34,.58)):
        print(f"d={d:.3f} L={L:.3f}  limiting area (numerical, a cap only) {limiting_area(d,L):.11f}")
