"""Two-row obstructions to any profitable three-fixed-tag rectangle on the long seam.

All numeric tests are rational. The retained old rows are affine in t, so
checking closed inequalities at both endpoints proves them on the whole range.
"""
from fractions import Fraction as F
from itertools import combinations
from phase37_seams import L, d, E, ETA, A, R

left, right = F(1,2), A+R/2
width_required = 2*(1-L)/3
assert right-width_required < F(52,100) < F(70,100) < F(77,100) < left+width_required

tag01,tag10,tag11=(0,1),(1,0),(1,1)
small,big=F(1,4),F(7,4)
cycs=[
    (tag01,tag11, F(52,100),small,F(77,100),big, 'old0','right'),
    (tag01,tag10, F(52,100),big,  F(77,100),small,'old0','old0'),
    (tag10,tag11, F(52,100),small,F(70,100),big, 'old0','right'),
]
assert {frozenset([a,b]) for a,b,*_ in cycs}==set(map(frozenset,combinations((tag01,tag10,tag11),2)))

def lift(base,tag):
    return tuple((x+i)/2 for x,i in zip(base,tag))

def row_partner(m,e):
    return tuple((2*x-y)%1 for x,y in zip(m,e))

def slacks(p,t,branch):
    x,y=p
    nonneg=[x,1-x,y,1-y,(3-L)/2-x-y,x-F(1,2)]
    if branch=='old0':
        return nonneg+[x+y-L,L+F(1,2)-x-y,2*x+y-F(1,2)-L-d,y-t]
    assert branch=='right'
    return nonneg+[F(1,2)-2*E-y,x+y-L-F(1,2)-E]

def main():
    # The trim introduced by the old upper-right wall is 2e; t/4 must also
    # be above the optional fixed new trim eta.
    tmin,tmax=5*ETA,F(1,100)
    for ta,tb,xa,ya,xb,yb,branch1,branch2 in cycs:
        for t in (tmin,tmax):
            low,high=lift((xa,ya*t),ta),lift((xb,yb*t),tb)
            p1,p2=row_partner(high,low),row_partner(low,high)
            assert all(q>0 for q in slacks(p1,t,branch1)+slacks(p2,t,branch2))
            # The same coordinate wrap works at both endpoints and in between.
            ks=tuple(2*m-e-p for m,e,p in zip(high,low,p1))
            ls=tuple(2*m-e-p for m,e,p in zip(low,high,p2))
            assert all(k.denominator==1 for k in ks+ls)
            if t==tmin: wraps=ks,ls
            else: assert wraps==(ks,ls)
        print('two-row cycle',ta,tb,'x coordinates',xa,xb,'relative y',ya,yb)
    # Exact area of P0 intersection 0<y<t. Horizontal section is (L-y,1).
    # The most restrictive lower slant at its left edge has slack
    # L-1/2-d-y. The upper s<B holds at x=1 for y<t<L-1/2.
    assert tmax<L-F(1,2)-d and tmax<L-F(1,2)
    print('whole t range',tmin,tmax,'width necessary for gain exceeds',width_required)
    print('all four choices of three fixed tags excluded by two-row cycles')

if __name__=='__main__':main()
