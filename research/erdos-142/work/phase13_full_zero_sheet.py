"""Certified area enclosures for the entire 5/2-return zero sheet.

Use --den 24000 for a quick run, or 240000 for tighter enclosures. Each
column is bracketed by monotonicity. Float logs only locate the last failing
height on the vertical grid; integer inequalities certify both its neighbours.
"""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import isqrt, log

K = 10000
LAMBDA_NUM = 7
LAMBDA_DEN = 50
Q = 1 << 55


def power_compare(x,y, d,e):
    """Exact decision 2*d*(x/y)^K >= 5*e, with fast dyadic enclosures."""
    if x == 0: return False
    if x >= y and 2*d*(y+K*(x-y)) >= 5*e*y:
        return True
    if x <= y and 2*d*x < 5*e*(x+K*(y-x)):
        return False
    # All target ratios are < 1000. Clipping from above at 1000 preserves
    # comparison for x/y>=1 (the case x/y<1 never hits that cap).
    assert 0 < 5*e < 2000*d
    cap=1000*Q
    lower=x*Q//y; upper=(x*Q+y-1)//y
    low=high=Q; n=K
    while n:
        if n&1:
            low=min(cap,low*lower//Q)
            high=min(cap,(high*upper+Q-1)//Q)
        lower=min(cap,lower*lower//Q)
        upper=min(cap,(upper*upper+Q-1)//Q)
        n//=2
    if 2*d*low >= 5*e*Q: return True
    if 2*d*high < 5*e*Q: return False
    return 2*d*x**K >= 5*e*y**K


def enclosure(D, finite):
    assert D%1200==0
    # Distances and denominators are measured in units of 1/(2D).
    L,h,C,t = D,2*D//3,9*D//8,D//25
    single = lambda a,n: ((50*n,C-a),(7*n,max(t,t+L-a-n)))
    def middle(a):
        return single(min(a//2,L-h),h)

    def first_safe(a,other,cap):
        # Compare endpoint at a against middle for a possibly different end.
        # The clipped second denominator gives a monotone upper extension
        # when an upper-bound rectangle extends just beyond the open triangle.
        ref=middle(other)
        def valid(j):
            def pays(n,d):
                return all(power_compare(n*e,m*d,d,e) if finite else n*e>=m*d
                           for m,e in ref)
            return any(pays(n,d) for n,d in single(a,2*j))
        if not valid(cap):
            return cap+1
        if finite:
            target=max(log(n/d)+log(d)/K for n,d in ref)+log(2.5)/K
            def approx(j):
                return max(log(n/d)+log(d)/K for n,d in single(a,2*j))>=target
        else:
            target=max(n/d for n,d in ref)
            def approx(j):
                return max(n/d for n,d in single(a,2*j))>=target
        lo=0; hi=cap
        while hi>lo+1:
            mid=(lo+hi)//2
            if approx(mid): hi=mid
            else: lo=mid
        while hi>0 and valid(hi-1): hi-=1
        while not valid(hi): hi+=1
        assert hi<=cap
        return hi

    lower=upper=0
    for i in range(D//3):
        right=2*i+2; left=2*i
        mincap=min(h,L-right)//2
        maxcap=min(h,L-left)//2
        lo=first_safe(left,right,mincap)
        hi=first_safe(right,left,maxcap)
        # Lower length starts at a passing grid point and a ceiling for eta.
        # Upper length starts at a strictly failing grid point or floor eta.
        lower+=max(0,mincap-max(lo,(D+59999)//60000))
        upper+=max(0,maxcap-max(hi-1,D//60000))
    return F(lower,4*D*D),F(upper,4*D*D)


def limit_integral():
    """Independent closed-form calculation; the returned decimal is rounded."""
    with localcontext() as ctx:
        ctx.prec=60
        d=Decimal
        C=d(9)/16; t=d(1)/50; h=d(1)/3; L=d(1)/2; lam=d(7)/50
        x=(1781-d(766369).sqrt())/4128
        y=d(259)/1032
        z=(131-d(1561).sqrt())/300
        def quotient(B,A,D,C,l,r):
            # Integral of (B+A*a)/(D+C*a).
            return (A/C)*(r-l)+(B*C-A*D)/(C*C)*((D+C*r)/(D+C*l)).ln()
        cap=h*(L-h)+L*(z-(L-h))-(z*z-(L-h)**2)/2
        cuts=(quotient(h*C,-h,C,-d(1)/2,0,x)
              +quotient(h*(t+L),-h,h+lam*C,-lam/2,x,y)
              +quotient(h*(t+L),-h,t+L,-d(1)/2,y,z))
        return (cap-cuts)/4


def log_bounds(x,n=40):
    """Exact log enclosure from the geometric tail of 2 atanh((x-1)/(x+1))."""
    if x<1:
        lo,hi=log_bounds(1/x,n)
        return -hi,-lo
    y=(x-1)/(x+1)
    partial=2*sum(y**(2*i+1)/(2*i+1) for i in range(n))
    return partial,partial+2*y**(2*n+1)/((2*n+1)*(1-y*y))


def limit_certificate(base):
    C,t,h,L,lam=F(9,16),F(1,50),F(1,3),F(1,2),F(7,50)
    scale=10**32
    def lower_sqrt(n): return F(isqrt(n*scale*scale),scale)
    # Each displayed rational endpoint has error < 1/scale.
    x=(1781-lower_sqrt(766369))/4128
    y=F(259,1032)
    z=(131-lower_sqrt(1561))/300
    def integral(B,A,D,E,l,r):
        lo,hi=log_bounds((D+E*r)/(D+E*l))
        c=(B*E-A*D)/E**2
        parts=sorted((c*lo,c*hi))
        return tuple(A/E*(r-l)+v for v in parts)
    integrals=[integral(h*C,-h,C,F(-1,2),0,x),
               integral(h*(t+L),-h,h+lam*C,-lam/2,x,y),
               integral(h*(t+L),-h,t+L,F(-1,2),y,z)]
    cap=h*(L-h)+L*(z-(L-h))-(z*z-(L-h)**2)/2
    # Moving x affects 2 cut integrals, moving z one cut integral and the
    # upper cap. Each of the integrands is between zero and one near its cut.
    lo=base+(cap-sum(q[1] for q in integrals)-F(4,scale))/4
    hi=base+(cap-sum(q[0] for q in integrals)+F(4,scale))/4
    precision=10**20
    # Use a short decimal-rational enclosure before taking the second log.
    il=int(lo*precision); ih=int(hi*precision)+1
    log_lo,_=log_bounds(F(precision,ih),n=65)
    _,log_hi=log_bounds(F(precision,il),n=65)
    two_lo,two_hi=log_bounds(F(2),n=65)
    def floor_scaled_sqrt(q):
        return isqrt(q.numerator*precision**2//q.denominator)
    cl=floor_scaled_sqrt(4*log_lo/two_hi)
    ch=floor_scaled_sqrt(4*log_hi/two_lo)+1
    print('limiting area and coefficient rigorous integer endpoints over',precision,
          '(area)',il,ih,'(coefficient)',cl,ch)
    return F(il,precision),F(ih,precision)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--den',type=int,default=24000)
    args=p.parse_args()
    # Exact five fixed polygon areas from the original construction.
    fixed=F(7,36)+F(437494000009,18000000000000)+F(312495500009,18000000000000)+2*F(266646667,9600000000)
    closed_lo,closed_hi=limit_certificate(fixed)
    for finite in (True,False):
        lo,hi=enclosure(args.den,finite)
        if not finite:
            val=limit_integral()
            assert lo < F(val) < hi
            assert lo+fixed < closed_lo <= closed_hi < hi+fixed
            print('closed-form limiting zero-sheet area, rounded',val)
        print('power',K if finite else 'limit','physical zero sheet',lo,hi)
        print('whole tile',fixed+lo,fixed+hi)
        with localcontext() as ctx:
            ctx.prec=25
            def decimal(f): return Decimal(f.numerator)/Decimal(f.denominator)
            def coeff(t): return 2*((-decimal(t).ln())/Decimal(2).ln()).sqrt()
            print('area decimals',decimal(fixed+lo),decimal(fixed+hi),
                  'coefficient decimals',coeff(fixed+hi),coeff(fixed+lo))
