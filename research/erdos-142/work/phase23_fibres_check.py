"""Exact midpoint rows and dual coefficients for the vertical-fibre jump test.

Run with python work/phase23_fibres_check.py; no third-party packages.
"""
from fractions import Fraction as Q

HALF, A, SEAM, END = Q(1,2), Q(3,5), Q(11,20), Q(23,40)
EPSILON = Q(1,10**8)


def bottom(x,t):
    return A-x+(t if SEAM<x<END else 0)


def old_height(p):
    x,y = p
    return 24*(x+y)**2/EPSILON**2 + 6*(x-HALF)**2


def original_failure(t):
    h = Q(1,3200)
    x,z = (SEAM-h,SEAM+3*h) if t>0 else (SEAM-3*h,SEAM+h)
    m = (x+z)/2
    y1,y2 = bottom(x,t)+abs(t)/4,bottom(z,t)+abs(t)/4
    ym=(y1+y2+1)/2
    endpoints=(x,y1),(z,y2)
    mid=m,ym
    assert all(Q(1,2)<u<Q(3,5) and 0<v<1 and bottom(u,t)<v<bottom(u,t)+HALF
               for u,v in (*endpoints,mid))
    assert x+z==2*m and y1+y2-2*ym==-1
    deficit=old_height(mid)*2-old_height(endpoints[0])-old_height(endpoints[1])
    assert deficit>0
    # All sample offsets, including the particular returned midpoint rotate
    # by a fixed amount. Using half-offset cells avoids the open boundaries.
    shift=(bottom(x,t)+bottom(z,t))/2-bottom(m,t)
    bins=4000
    grid={HALF*Q(2*j+1,2*bins) for j in range(bins)}
    rotated={(u+shift)%HALF for u in grid}
    assert grid==rotated
    return endpoints,mid


def dual(N,t):
    rad=Q(1,100)
    h=rad/N
    xs={i: SEAM+(i+Q(1,4))*h for i in range(-N,N+1)}
    coeff={i:0 for i in xs}
    rhs=Q(0)
    for i in range(1-N,N):
        w=N-abs(i)
        for k,v in ((i-1,w),(i,-2*w),(i+1,w)):
            coeff[k]+=v
        rhs+=w*((2*h)**2+(bottom(xs[i+1],t)-bottom(xs[i-1],t))**2)
    assert coeff[0]==-2 and coeff[-N]==1 and coeff[N]==1
    assert all(c==0 for i,c in coeff.items() if i not in (-N,0,N))
    assert abs(bottom(xs[1],t)-bottom(xs[-1],t))>=abs(t)-2*h>0
    assert rhs >= 4*rad**2+N*(abs(t)-2*h)**2
    return rhs/2


def smooth_example():
    # On [.1,.4], f=1/5+(x-1/4)^2 has L=3/10 and K=2.
    def f(x): return Q(1,5)+(x-Q(1,4))**2
    def height(x,y):
        return 4*((y-f(x))%HALF-Q(1,4))**2 + (4+4*Q(3,10)**2)*x**2
    count=0
    for i in range(2,9):
        for j in range(i,9):
            x,z=Q(i,20),Q(j,20)
            m=(x+z)/2
            for a in range(1,10):
                for b in range(1,10):
                    p,q=f(x)+Q(a,20),f(z)+Q(b,20)
                    middle=f(m)+((p+q)/2-f(m))%HALF
                    assert ((p+q-2*middle)%1)==0
                    if middle==f(m):
                        continue
                    assert height(x,p)+height(z,q)-2*height(m,middle)>=(x-z)**2+(p-q)**2
                    count+=1
    return count


if __name__=="__main__":
    print("Curved-strip rational rows checked:",smooth_example())
    for t in (Q(1,200),-Q(1,200),Q(1,400),-Q(1,400)):
        endpoints,mid=original_failure(t)
        bounds=[dual(N,t) for N in (200,400,800,1600)]
        print("shift",t,"negative-carry row",endpoints,"middle",mid)
        print("forced oscillation lower bounds at N=200,400,800,1600:",*bounds)
        assert all(a<b for a,b in zip(bounds,bounds[1:]))
