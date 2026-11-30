"""Globally optimize nonuniform right-complete shoulder additions on two flat tiles.
All enclosures use fractions and rational log bounds from the existing tile referee.
"""
from fractions import Fraction as F
from phase23_slant_parameter_certificate import logrange

def check(L):
    T=L-F(1,2); h=3*L-F(3,2); v=1-3*L/2; H=h+v
    U=L-H
    c=(3-L)/2
    assert T+v==U and 0<T<U<F(1,4) and T<F(1,8)
    def price_rate(y):
        l,r=logrange((L-T+y)/(L-T-v+y))
        return L*l/2-v/4, L*r/2-v/4
    assert 0<price_rate(0)[0]<=price_rate(0)[1]<T
    lo,hi=F(0),T
    for _ in range(47):
        m=(lo+hi)/2
        l,r=price_rate(m)
        if l>m:lo=m
        else:
            assert r<m
            hi=m
    def new_area(y):
        roof=[(0,T-y,F(0),h),(T-y,U-y,F(1),h-T+y),
              (U-y,U,F(0),H),(U,F(1,2),F(-1),L)]
        # Integral of omega(a) * (s*a+b); zero envelope has already
        # been subtracted; omega=-1/4+L/(2*(L-a)) below 1/4.
        out=[F(0),F(0)]
        for x,z,s,b in roof:
            for l,r,left in [(x,min(F(1,4),z),True),(max(x,F(1,4)),z,False)]:
                if r<=l:continue
                integral=(r-l)*(b+s*(r+l)/2)
                if not left:
                    out=[z+3*integral/4 for z in out]
                    continue
                c0=-integral/4-(r-l)*s*L/2
                c1=L*(b+s*L)/2
                ll,lr=logrange((L-l)/(L-r))
                out=[out[0]+c0+min(c1*ll,c1*lr),out[1]+c0+max(c1*ll,c1*lr)]
        return out
    old=(F(1,4)-T**2)/2+(c-1)/2
    lb=old-hi**2/2+new_area(lo)[0]
    ub=old-lo**2/2+new_area(hi)[1]
    K=10**12
    assert ub-lb<F(1,10**12)
    print('L',L,'optimal shift in', (lo*K).__floor__(),(hi*K).__ceil__(),'over',K)
    print('limiting area in', (lb*K).__floor__(),(ub*K).__ceil__(),'over',K)
    assert ub<F('0.297134905')
    # Positive-trim comparison for eps = 10^-9, C = L-eps.
    # Lipschitz constant of the zero-boundary multiplier on the full interval.
    eps=F(1,10**9)
    Wdiff=(F(1,4))/((L-F(1,4)-eps)*(L-F(1,4)))
    allowance=eps*(U+F(1,8)*H*Wdiff+1)
    assert allowance<2*eps and ub+allowance<F('0.29713491')
    return lb,ub

if __name__=='__main__':
    for L in [F(7,12),F(18,31)]:
        check(L)
    # Actual point near the second global optimum, not just an area upper bound.
    from phase27_joint_ridge_referee import run
    lo,hi=run(F(18,31),F(23,500))
    assert lo>F('0.297134903') and hi<F('0.297134905')
