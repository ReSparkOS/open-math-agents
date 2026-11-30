"""Exact bounds for the sharp-corner limiting area at the fixed old sum levels."""
from fractions import Fraction as F
from phase19_slide_optimum import log_bounds


L0,H,d=F(43,96),F(1,4),F(19,96)


def evaluate(delta):
    L,h,D=L0+delta,H+delta,H-delta
    assert 0<delta<=F(1,64) and L>=2*d
    zlo,zhi=log_bounds(L/h)
    clo,chi=log_bounds(h/D)
    constant=F(7,24)-F(3,8192)-L*d/2+3*d*d/8-L*delta/4+delta**2/4
    area=(constant+L*h*zlo/2+L*D*clo/8,
          constant+L*h*zhi/2+L*D*chi/8)
    deriv_const=-d-d*delta/(4*h)
    slope=(deriv_const+(2*L-d)*zlo/2-(L-D)*chi/8,
           deriv_const+(2*L-d)*zhi/2-(L-D)*clo/8)
    return area,slope


if __name__=="__main__":
    left,right=F(1257,100000),F(1258,100000)
    a,sl=evaluate(left)
    _,sr=evaluate(right)
    assert sl[0]>0>sr[1]
    v,_=evaluate(F(1,80))
    assert F("0.29435006134811")<v[0]<v[1]<F("0.29435006134813")
    # Concavity puts the graph below its tangent at the left bracket.
    assert a[1]+sl[1]*(right-left)<F("0.2943500627")
    assert a[0]>F("0.2943500626")
    print("unique optimum in (0.01257,0.01258), area in (0.2943500626,0.2943500627)")
    print("limiting area at 1/80 in (0.29435006134811,0.29435006134813)")
