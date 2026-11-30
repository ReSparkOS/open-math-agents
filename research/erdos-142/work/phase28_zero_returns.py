"""Check every physical row used by the ordered-height zero-sheet obstruction."""
from fractions import Fraction as F
import z3

eps = F(1,10**9)
L, h, H, delta = F(7,12), F(1,4), F(3,8), F(3,67)
xi, C, K = 2*eps, L-eps, L-4*eps
half = F(1,2)
start = F(1,12)+xi-delta
base_sum = 2-L


def minimum(x,y):
    return z3.If(x<y,x,y)


def roof(x):
    return minimum(L-x,minimum(H,z3.If(x<start,h,h+x-start)))


def strip(x,m):
    return z3.And(0<x,x<half,eps<m,m<H,x+m<L,
                  z3.Or(m<h,start+m-h<x))


def physical(x,m,tag):
    i,j=tag
    return ((1-x+i)/2,(1-L+x+m+j)/2)


def old(p, upper):
    x,y=p
    unit = z3.And(0<x,x<1,0<y,y<1,x+y<F(29,24))
    if upper:
        return z3.And(unit,x>half,y<half-xi,x+y>F(13,12)+eps)
    return z3.And(unit,x>half,L<x+y,x+y<F(13,12),delta<x-half+x+y-L)


def partner(e,r,odd):
    x,y=e; X,Y=r
    if odd:
        # Tag 10 endpoint and tag 10 middle; wrapped first coordinate only.
        return 1-X+x/2, (1-L)/2+X+Y-(x+y)/2
    return half-X+x/2, (1-L)/2+X+Y-(x+y)/2


def verify():
    a,n,t=z3.Reals("a n t")
    q=(a,n)
    s=a/2; m=roof(s)
    near=[strip(a,n),t>0,t<a/100,t<(n-eps)/10,t<eps/10]
    counts=[]
    def check(label,conditions,statement):
        sol=z3.SolverFor("QF_NRA")
        sol.add(*conditions,z3.Not(statement))
        result=sol.check()
        assert result==z3.unsat,(label,result,sol.model() if result==z3.sat else None)
        counts.append(label)
    def row(label,source,middle,odd,upper):
        p=partner(source,middle,odd)
        x=physical(*source,(1,0) if odd else (0,0))
        y=physical(*middle,(1,0))
        # Twice the physical middle differs from the two endpoints by
        # an integer vector. These particular old and new sheets are disjoint.
        check(label, near, z3.And(strip(*middle),old(p,upper),
              p[0]+x[0]+(0 if odd else 1)==2*y[0],
              p[1]+x[1]==2*y[1],
              z3.Abs(p[0]-x[0])>minimum(a/4,F(1,16))))
    U=(s-t,m-2*t)
    def upper_child(x):
        return ((K+x[0])/2,x[1]/2-t)
    V=upper_child(U); W=upper_child(V)
    E=(s-t,h-t)
    B=(a,eps+t)
    row("zero to near-top odd",q,U,False,False)
    row("top to first upper child",U,V,True,True)
    row("first to second upper child",V,W,True,True)
    row("zero to near-quarter odd",q,E,False,False)
    row("near-quarter odd to bottom at original abscissa",E,B,True,True)
    interior=near+[7*a<6*K,t<(6*K-7*a)/100]
    check("bracketing and descending genuine vertices",interior,
          z3.And(U[0]<a,a<W[0],B[1]<n,W[1]<U[1],B[1]<U[1]))
    # No actual return exceeds the indicated root at the top corner:
    # x<a/2 from the existing modular row theorem and roof(x)/(C-x)
    # is nondecreasing; this checks the latter independently.
    x,y=z3.Reals("x y")
    check("ordered roof root on full half-width", [0<=x,x<=y,y<=half],
          roof(x)*(C-y)<=roof(y)*(C-x))
    # Area of the strip between the two zero floors.
    check("floor discrepancy below three trims", [0<=a,a<=half],z3.And(
        C-s>F(33,100),K-s>F(33,100),
        (1+eps)*m*(C-a)*(K-s)-m*(K-a)*(C-s) < 3*eps*(C-s)*(K-s)))
    exceptional=half-6*K/7
    price=(half*3*eps+exceptional*H)/4
    assert exceptional==24*eps/7 and price==F(39,56)*eps and price<F(7,10**10)
    print("All",len(counts),"exact universal checks passed")
    for label in counts:
        print("  "+label)
    print("Each of the five strict physical rows has horizontal endpoint separation > min(a/4,1/16).")
    print("Post-exception possible additional physical area <",price,"< 7e-10")


if __name__=='__main__':
    verify()
