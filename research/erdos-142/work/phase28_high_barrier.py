"""Exact arithmetic for Above-the-flat-shoulder.md. Run with Python 3."""
from fractions import Fraction as F
from collections import Counter
from math import ceil, floor

L, h, H = F(7,12), F(1,4), F(3,8)
delta, eps = F(3,67), F(1,10**9)
xi, C = 2*eps, L-eps
U, beta = L-H, F(1,4)-delta
Tmax = (delta-xi)/2

def lift(a, n, i, j):
    return ((1-a+i)/2, (1-L+a+n+j)/2)

def original_roof(a):
    return min(L-a, H, max(h, h+a-(F(1,12)+xi-delta)))

def low_point(p):
    x,y = p
    return (0<x<1 and 0<y<1 and x>F(1,2) and L<x+y<L+F(1,2)
            and x-F(1,2)+x+y-L>delta)

def check():
    a, n, b, m = F(15,32), F(1,1024), F(3,16), F(1539,4096)
    end = lift(a,n,0,1)
    w = lift(b,m,0,0)
    p = tuple((2*z-e)%1 for z,e in zip(w,end))
    assert p==(F(35,64), F(451,12288)) and low_point(p)
    assert eps<n<original_roof(a) and 0<a<F(1,2)
    assert H<m<H+F(1,1024) and U+xi-delta+(m-H)<b<U-(m-H)
    assert all((x+z-2*y).denominator==1 for x,y,z in zip(p,w,end))
    print("First lift row:",p,"and",end,"with doubled midpoint",tuple(2*z for z in w))

    # Compare the vertical original witness G(y) against both endpoints of each
    # mixed row uniformly in the nominal wedge and 0<t<=Tmax.
    bmin=U+xi-delta
    assert 2*Tmax<F(1,12) and H-3*Tmax/2>F(1,3)
    assert (1+eps)*H*(C-bmin)/(C-bmin/2)<H-3*Tmax/2
    assert ((C-F(1,2))/(3*delta*C))**20>2
    print("All three tags have both original vertical witnesses.",
          "High/low rank ratio exceeds two for k>=20.")

    # Normalize by T. Since T>=1/1024, (T-eps/2)/T>=1-512eps.
    # The resulting two lower bounds minus gross gain are affine, so their
    # four endpoint signs certify the comparison throughout the interval.
    margins=[]
    for t in [F(1,1024),Tmax]:
        for cost in [F(1,12)-delta, F(1,24)-xi-t]:
            margins.append((1-512*eps)*cost-F(3,4)*(delta-xi-t))
    assert min(margins)>0
    print("Uniform height raises: lower bound on (required cost - gross gain) / T:",
          min(margins))

    # Thin bottom layer 0<t<eps/2 has width at most delta. Above it integrate
    # max(0,U-beta+eps/2-2*t), deliberately starting from t=0.
    potential=delta*eps/2+(U-beta+eps/2)**2/4
    assert U-beta==F(5,1608)
    assert potential/2<F(122,10**8) and 3*potential/4<F(182,10**8)
    orig_upper=F('0.297131806386')
    ridge_lower=F('0.297134758996')
    assert orig_upper+3*potential/4<ridge_lower
    print("Gross three-tag increment under no baseline deletions <",F(182,10**8))
    print("Flat point plus this payment-free increment remains below",ridge_lower)

    # Arbitrary measurable high subsets: a cell receiving any addition must
    # satisfy its own necessary bound on total old+low deletion area.
    R=10000
    width=ceil((delta-xi)*R)
    beta_gap=ceil((U-beta)*R)
    old_width=floor((F(1,12)-delta)*R)
    by_price=Counter()
    for i in range((width+1)//2):
        for j in range(i,width-i):
            price=max(0,i-1)*min(old_width,max(0,j-beta_gap))
            by_price[price]+=1
    seen=0
    upper=0
    for price,count in sorted(by_price.items()):
        seen+=count
        upper=max(upper,3*seen-4*price)
    bound=F(upper,4*R**2)
    assert bound<F(75,10**6)
    print("Every measurable high subset with arbitrary old/low deletions:",
          "net gain <=",bound,float(bound))

if __name__=='__main__':
    check()
