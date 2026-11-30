"""Certify a rational paired-slant tile at positive trim.

python work/phase23_slant_parameter_certificate.py
python work/phase23_slant_parameter_certificate.py --d 13/42 --L 8/13 --xi 1/98 --lam 23/42 --mu 33/29
Requires Python and z3-solver. All inputs and integration bounds are rational.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt
from itertools import product
from pathlib import Path
import sys
try:
    import z3
except ImportError:
    sys.path.insert(0,str(Path(__file__).parent/"board-0086-review/lib"))
    import z3


@dataclass(frozen=True)
class Tile:
    d: Q
    L: Q
    xi: Q
    lam: Q
    mu: Q
    eps: Q
    v: Q | None = None

    def derive(self):
        d,L,xi,lam,mu,e=self.d,self.L,self.xi,self.lam,self.mu,self.eps
        A=Q(3,4)-d/2
        B=A+Q(1,2)
        c=(3-L)/2
        h,T=L-d,B-1
        D=Q(1,2)-h
        v=min((d-T)/2,D/2) if self.v is None else self.v
        H=h+v
        K=(H-D)/2
        slope=1-2*xi*mu
        b0=T+xi*(lam+2*mu*(c-B))
        C0=L-xi
        assert Q(1,6)<=d<Q(1,2) and Q(1,2)<L<1 and 0<v<=min((d-T)/2,D/2)
        assert 0<e<Q(1,48) and 0<xi and 0<lam and 0<mu and Q(1,2)<C0<=C0+e<1
        assert 0<slope<1 and 0<b0<b0+slope*v<L-H<Q(1,4)
        assert 0<e<(h-D)/2<K<L-Q(1,2) and 0<h<H<Q(1,2) and A<B+e<c
        assert 0<=b0+slope*(H-h)<C0 and C0+e<Q(1)
        # EHPS upper-right and upper-left sections span total width 1/2-e.
        for s in (B+e,c):
            tau=xi*(lam+2*mu*(c-s))
            right=s-Q(1,2)+tau
            left=Q(3,2)+e-tau-s
            assert max(Q(1,2),s-1)<right<min(s,1)
            assert max(0,s-1)<left<min(Q(1,2),s-Q(1,2))
            assert s>1 and 1-right+Q(1,2)-left==Q(1,2)-e
        assert Q(1,2)<A<1<B and c< Q(3,2)
        return A,B,c,h,T,D,H,K,slope,b0,C0


def check_rows(tile,profile=None,low_keep=None):
    A,B,c,h,T,D,H,K,slope,b0,C0=tile.derive()
    X,lam,mu,eps,L=tile.xi,tile.lam,tile.mu,tile.eps,tile.L
    C=C0+eps
    tags=((0,0),(1,0),(0,1))
    tau=profile.displacement if profile else lambda s:X*(lam+2*mu*(c-s))
    gap=getattr(profile,"old_gap",eps)
    edge=profile.left if profile else lambda y:b0+slope*(y-h)
    def linroof(a,n):
        return z3.Or(n<h,a>edge(n))


    def old(x,y):
        s=x+y
        return z3.And(x>0,x<1,y>0,y<1,s<c,z3.Or(
            z3.And(x>Q(1,2),s>A,s<B,True if low_keep is None else low_keep(x,s)),
            z3.And(x>Q(1,2),s>B+eps,y<Q(1,2)-tau(s)),
            z3.And(x<Q(1,2),y>Q(1,2),s>B+eps,s+x>Q(3,2)+gap-tau(s))))


    def box(a,n):
        return z3.And(a>0,a<Q(1,2),n>eps,n<H,a+n<L)


    def roof(x):
        if profile:
            return profile.roof(x)
        maximum=z3.If(x>b0,h+(x-b0)/slope,h)
        clipped=z3.If(maximum<H,maximum,H)
        return z3.If(clipped<L-x,clipped,L-x)


    def guard(a,m):
        z=D+2*m
        return z3.Or(m>K,m*C0<z*(C0-a),
                     z3.And(z>h,m*(C0-edge(z))<z*(C0-a)))


    def score(a,n):
        return (1+eps)*roof(a/2)*(C-a)<n*(C-a/2)


    def lift(a,n,tag):
        return (1-a+tag[0])/2,(1-L+a+n+tag[1])/2


    counts={}
    def no(name,*conditions):
        solver=z3.SolverFor("QF_NRA")
        solver.add(*conditions)
        status=solver.check()
        if status!=z3.unsat:
            raise AssertionError((name,status,solver.model() if status==z3.sat else solver.reason_unknown()))
        counts[name]=counts.get(name,0)+1


    def enumerate_rows():
        a,n,b,m,z,q=z3.Reals("endpoint_a endpoint_n middle_a middle_n other_a other_n")
        x,y,u,v=z3.Reals("first_x first_y other_x other_y")
        # Repeated-endpoint effects and the ordinary midpoint identity for all-new rows.
        for k,j in product((-1,0,1),repeat=2):
            p,q2=1-b-u+k,1-L+b+m-v+j
            no("old pairs never have new middles",box(b,m),linroof(b,m),old(u,v),old(p,q2))
            middle=(1-b,1-L+b+m)
            for tag in tags:
                end=lift(a,n,tag)
                no("disjoint",old(*end),box(a,n))
                p=middle[0]-end[0]+k
                py=middle[1]-end[1]+j
                geom=[box(a,n),linroof(a,n),box(b,m),linroof(b,m),old(p,py)]
                if tag==(0,0):
                    no("zero abscissa",*geom,2*b>=a)
                else:
                    no("odd level doubling",*geom,n<=2*m)
                    no("upper sum return root at C0",*geom,p+py>B,n*(C0-b)<m*(C0-a))
                    no("lower sum margin on level and cap",*geom,p+py<B,z3.Or(n<=D+2*m,m>=K))
                for last in tags:
                    other=lift(z,q,last)
                    no("three new sites",box(a,n),box(b,m),box(z,q),
                       end[0]+other[0]==middle[0]+k,end[1]+other[1]==middle[1]+j,
                       z3.Or(tag!=last,a+z!=2*b,n+q!=2*m))
        # Checks on reduced (a,n) rows. The low and zero inequalities only use
        # the domain and monotone envelope; geometry tests above recover those
        # hypotheses from actual physical rows.
        no("lower guard at C0",box(a,n),linroof(a,n),box(b,m),guard(b,m),
           n>D+2*m,m<K,n*(C0-b)<m*(C0-a))
        no("positive-trim odd root ratio",box(a,n),box(b,m),n>2*m,
           n*(C0-b)>=m*(C0-a), n*(C-b)<(1+eps)*m*(C-a))
        no("positive-trim zero root ratio",box(a,n),score(a,n),box(b,m),linroof(b,m),
           2*b<a,n*(C-b)<(1+eps)*m*(C-a))
        no("zero points miss low guard",box(a,n),score(a,n),n<=K)
        # Primary and secondary old-height inequalities, with all integer carries
        # explicit and the physical folded-coordinate residual restored exactly.
        for k,j in product((-1,0,1),repeat=2):
            mx,my=(x+u-k)/2,(y+v-j)/2
            geom=[old(x,y),old(u,v),old(mx,my)]
            if k+j<0:
                no("old primary",*geom)
            if k+j:
                continue
            for i,t,l in product((0,1),repeat=3):
                sx,sm,sz=Q(i,2),Q(t,2),Q(l,2)
                fold=lambda t,k:t>Q(1,2) if k else t<Q(1,2)
                residual=2*k*mx+Q(k*k,2)-2*sx*x-2*sz*u+4*sm*mx+sx*sx+sz*sz-2*sm*sm
                no("old secondary",*geom,fold(x,i),fold(mx,t),fold(u,l),
                   x+y-u-v<eps,u+v-x-y<eps,residual<0)
        if profile:
            print("xi =",X,"profile tangents =",getattr(profile,"tangents",None),"old separator =",gap)
        else:
            print("xi =",X,"slant =",lam,"+",mu,"* 2(c-s); C0 =",C0,"all trims =",eps)
        for k,v in counts.items():
            print(k,v,"UNSAT")


    enumerate_rows()
    print('Total unsatisfiable counterexample queries:',sum(counts.values()))
    return counts

def logrange(x):
    assert x>=1
    y=(x-1)/(x+1)
    p=y
    total=0
    for i in range(75):
        total+=2*p/(2*i+1)
        p*=y*y
    return total,total+2*p/(151*(1-y*y))


def measure(tile,mesh,profile=None):
    A,B,c,h,T,D,H,K,slope,b0,C0=tile.derive()
    e,L=tile.eps,tile.L
    C=C0+e
    tau_B=b0-T
    start=T+tau_B; stop=start+slope*(H-h); turn=L-H
    assert 0<start<stop<turn<Q(1,4)
    assert K<L-Q(1,2) and e<(h-D)/2<K
    roof=[(0,start,0,h),(start,stop,1/slope,h-start/slope),
          (stop,turn,0,H),(turn,Q(1,2),-1,L)]
    if profile:
        roof=profile.roof_intervals()
        if hasattr(profile,"verify_old_width"):
            profile.verify_old_width()
    def area_line(p,q,m,b):
        return (q-p)*(b+m*(p+q)/2)
    uncut=sum(area_line(p,q,m,b) for p,q,m,b in roof)
    # Integrate U(a/2)*(C-a)/(C-a/2) by exact elementary primitives.
    zlo=zhi=0
    for p,q,m,b in roof:
        l,r=2*p,min(2*q,Q(1,2))
        if l>=r: continue
        m=Q(m)/2
        rat=(r-l)*(2*(b+m*C)+m*(r+l))
        coeff=2*C*(b+2*m*C)
        v,w=logrange((C-Q(l)/2)/(C-Q(r)/2))
        zlo+=rat-max(coeff*v,coeff*w)
        zhi+=rat-min(coeff*v,coeff*w)
    # In each subinterval n/(D+2n) increases while C0-E(n) decreases.
    # Bounds are rounded outwards to avoid accumulating large denominators.
    # E has a jump right after the first range; the endpoint has zero area.
    unit=10**19
    lo_n=hi_n=0
    mid=(h-D)/2
    for l,r,tall in ((e,mid,False),(mid,K,True)):
        w=(r-l)/mesh
        for i in range(mesh):
            a=l+w*i
            b=a+w
            z=D+2*a
            Z=D+2*b
            E=lambda y: (profile.left(y) if profile else start+slope*(y-h)) if tall else Q(0)
            bottom=Q(1,2)-C0+a*(C0-E(Z))/z
            top=Q(1,2)-C0+b*(C0-E(z))/Z
            lo_n+=(max(0,bottom)*w*unit).__floor__()
            hi_n+=(max(0,top)*w*unit).__ceil__()
    cut_lo,cut_hi=Q(lo_n,unit),Q(hi_n,unit)
    assert 0<cut_lo<cut_hi
    # Both old upper intervals have combined width 1/2-gap; the paired
    # wall movement cancels. The horizontal exclusion at B is still e.
    gap=getattr(profile,"old_gap",e)
    old=(Q(1,4)-(A-Q(1,2))**2)/2+(c-1)/2-e/2-gap*(c-B-e)
    odd_lo,odd_hi=uncut-e/2-cut_hi,uncut-e/2-cut_lo
    # The score test excludes a possible interval where its lower boundary
    # exceeds U. Counting negative widths is a lower bound. At t=0 this
    # cannot happen since U(a)/(C-a) is increasing on all four segments.
    # The lower guard and eta never meet candidate zeros (separate referee).
    zero_lo=uncut-(1+e)*zhi
    zero_hi=uncut-(1+e)*zlo+e*H/2
    lo=old+(2*odd_lo+zero_lo)/4
    hi=old+(2*odd_hi+zero_hi)/4
    lower=Q((lo*10**11).__floor__(),10**11)
    upper=Q((hi*10**11).__ceil__(),10**11)

    # Bernoulli gives (1+e)^k >= 1+ke. This is a fixed exponent independent of grid size.
    k=((Q(5,2)*C/(C-Q(1,2))-1)//e)+1
    assert (1+k*e)*(C-Q(1,2))/C>Q(5,2)
    scale=10**10
    low_k=isqrt((scale**2*4*logrange(1/upper)[0]/logrange(Q(2))[1]).__floor__())
    hi_k=1+isqrt((scale**2*4*logrange(1/lower)[1]/logrange(Q(2))[0]).__floor__())
    print("Area interval",str(lower),str(upper),f"({float(lower):.11f}, {float(upper):.11f})")
    print("Coefficient bracket",f"{low_k}/{scale}",f"{hi_k}/{scale}","perspective exponent",k)
    return lower,upper,low_k,hi_k,k


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    for flag,default in (("d","13/42"),("L","8/13"),("xi","1/98"),("lam","23/42"),
                         ("mu","33/29"),("eps","1/1000000000"),("v",None)):
        parser.add_argument("--"+flag,type=Q,default=default)
    parser.add_argument("--mesh",type=int,default=16384)
    args=parser.parse_args()
    assert args.mesh>=1
    tile=Tile(args.d,args.L,args.xi,args.lam,args.mu,args.eps,args.v)
    check_rows(tile)
    measure(tile,args.mesh)
