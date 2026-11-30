"""Exact real-arithmetic rejection of all geometric counterexamples for the slant tile."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
try:
    import z3
except ImportError:
    sys.path.insert(0,str(Path(__file__).parent/"board-0086-review/lib"))
    import z3

D0,L,h,T,D,H,K=map(Q,("17/56","49/80","173/560","11/112","107/560","453/1120","239/2240"))
A,B,c=map(Q,("67/112","123/112","191/160"))
X,lam,mu,eps=Q(1,256),Q(11,20),Q(9,8),Q(1,10**9)
C0,C=L-X,L-X+eps
tags=((0,0),(1,0),(0,1))
tau=lambda s:X*(lam+2*mu*(c-s))
b0=T+tau(B)
slope=1-2*mu*X


def linroof(a,n):
    return z3.Or(n<h,a>b0+slope*(n-h))


def old(x,y):
    s=x+y
    return z3.And(x>0,x<1,y>0,y<1,s<c,z3.Or(
        z3.And(x>Q(1,2),s>A,s<B),
        z3.And(x>Q(1,2),s>B+eps,y<Q(1,2)-tau(s)),
        z3.And(x<Q(1,2),y>Q(1,2),s>B+eps,s+x>Q(3,2)+eps-tau(s))))


def box(a,n):
    return z3.And(a>0,a<Q(1,2),n>eps,n<H,a+n<L)


def roof(x):
    maximum=z3.If(x>b0,h+(x-b0)/slope,h)
    clipped=z3.If(maximum<H,maximum,H)
    return z3.If(clipped<L-x,clipped,L-x)


def guard(a,m):
    z=D+2*m
    return z3.Or(m>K,m*C0<z*(C0-a),
                 z3.And(z>h,m*(C0-b0-slope*(z-h))<z*(C0-a)))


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


def run():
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
    print("xi =",X,"slant =",lam,"+",mu,"* 2(c-s); C0 =",C0,"all trims =",eps)
    for k,v in counts.items():
        print(k,v,"UNSAT")


if __name__=="__main__":
    run()
