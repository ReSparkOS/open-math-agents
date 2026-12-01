"""Rational bounds for the missing patch around the 0363 physical test point."""
from fractions import Fraction as F
import re
from seam_seven_point_referee import ROOT, read_trapezoids


def check():
    x,y = F(3,10),F(83,160)
    radius = F(1,4000)
    X=(x-radius,x+radius)
    Y=(y-radius,y+radius)
    tables = [read_trapezoids(name) for name in ('HorizonCornerBase.lean','SeamPoleMass.lean')]
    for cells in tables:
        for l,r,m,b,M,B in cells:
            p,q=max(l,X[0]),min(r,X[1])
            if p<=q:
                assert min(m*p+b,m*q+b)>Y[1] or max(M*p+B,M*q+B)<Y[0]
    # The triangle, even before its horizontal shift, starts to the right.
    assert X[1] < (F(15,19)+F(1,10**8))/2
    src=(ROOT/'HorizonCornerCurves.lean').read_text(encoding='utf8')
    curves=[tuple(map(F,re.findall(r'\(([-\d/]+)\)',line)))
            for line in src.splitlines() if re.match(r'def c[1-6] : Cell',line)]
    assert len(curves)==6
    for l,r,*_ in curves:
        assert X[1]<l
        # Right-edge exception in the half-open curved cells is absent on
        # both nested grid sequences through x.
        denominator=(r-x).denominator
        assert denominator%5==0
    l,r,m,b,M,B=tables[1][0]
    assert l<X[0] and X[1]<r
    assert max(m*p+b for p in X)<Y[0]-F(1,2)
    assert Y[1]-F(1,2)<min(M*p+B for p in X)
    print('empty closed square and retained half-period twins, radius',radius)
    print('half-radius open patch area',radius**2,'mixed chord floor', (radius/2)**2)


def check_strip():
    x0,y0=F(3,10),F(83,160)
    left,right=F(37,125),F(38,125)
    slope,half,collar=-F(5,8),F(1,8000),F(1,10000)
    line=lambda x:y0+slope*(x-x0)
    width=half+(1+abs(slope))*collar
    X=left-collar,right+collar
    inner=read_trapezoids('HorizonCornerBase.lean')
    outer=read_trapezoids('SeamPoleMass.lean')
    for l,r,m,b,M,B in inner+outer:
        ends=max(l,X[0]),min(r,X[1])
        if ends[0]<=ends[1]:
            assert (all(m*x+b>line(x)+width for x in ends) or
                    all(M*x+B<line(x)-width for x in ends))
    assert X[1] < (F(15,19)+F(1,10**8))/2
    src=(ROOT/'HorizonCornerCurves.lean').read_text(encoding='utf8')
    ls=[F(re.findall(r'\(([-\d/]+)\)',row)[0]) for row in src.splitlines()
        if re.match(r'def c[1-6] : Cell',row)]
    assert len(ls)==6 and X[1]<min(ls)
    l,r,m,b,M,B=outer[0]
    assert l<X[0] and X[1]<r
    for x in X:
        assert m*x+b<line(x)-width-F(1,2) and line(x)+width-F(1,2)<M*x+B
    l,r,m,b,M,B=outer[2]
    assert l<X[0]+F(1,2) and X[1]+F(1,2)<r
    for x in X:
        xx=x+F(1,2)
        assert m*xx+b<line(x)-width and line(x)+width<M*xx+B
    area=2*half*(right-left)
    print('strip area',area,'mixed chord floor',collar**2,'conditional area floor',
          F(29894431539,10**11)+area)


if __name__=='__main__':
    check()
    check_strip()
