"""Arithmetic replay for the anisotropic integer bound, using Python 3."""
from fractions import Fraction as F
from itertools import product
from math import factorial


def tile_heights(side, inverse_epsilon):
    # Use the original closed/open EHPS conventions on a cell-centre grid.
    # The denominator for physical coordinates is twice the side length.
    den = 2*side
    e = inverse_epsilon
    heights = {}
    for i,j in product(range(side), repeat=2):
        x,y = 2*i+1,2*j+1
        s = x+y
        low = x>=side and 3*s>2*den and 6*s<=7*den
        band = 6*e*s>=(7*e+6)*den and 12*s<=17*den
        right = x>=side and y<side
        left = x<side<=y and 2*e*(2*x+y)>=(3*e+2)*den
        if low or (band and (right or left)):
            heights[i,j] = 24*e**2*s**2+6*(x%side)**2
    return heights


def check_grid(side, e):
    heights = tile_heights(side,e)
    rows = repeated = 0
    for (i,j),hy in heights.items():
        for (u,v),hx in heights.items():
            z = ((2*i-u)%side,(2*j-v)%side)
            if z not in heights:
                continue
            a,b = 2*(u-z[0]),2*(v-z[1])
            rhs = a*a+b*b+6*e**2*(a+b)**2
            assert hx+heights[z]-2*hy >= rhs
            rows += 1
            repeated += (u,v)==z and (i,j)!=z
    return len(heights), rows, repeated


if __name__=='__main__':
    assert __debug__, 'Run with assertions enabled.'
    assert F(3,808*72)==F(1,19392)
    assert 2*F(22,7)*F(11,4)<18  # pi<22/7 and e<11/4.
    assert F(24,7)<4 and F(11,4)**4<64
    assert 19392*2*4*64==9928704<10**7
    for a,b in product(range(-3,4),repeat=2):
        assert 2*(a+b)**2+2*a*a-b*b == (2*a+b)**2
    for n in range(8,82,2):
        k=n//2
        assert (1+6*n*n)**2-(6*n*n)**2==1+12*n*n
        assert F(24,7*n)<=F(1,2)
        assert F(n*n,4*(1+12*n*n))<1
        # Bound the unit-ball volume using a rational upper bound on pi.
        assert F(22,7)**k/factorial(k)<=F(18,n)**k
    for side in (23,24):
        print('side, points, ordered rows, repeated-endpoint nontrivial rows:',
              side,*check_grid(side,60))
    print('Verified shell fraction 1/19392, block determinant 1+12 n^2,')
    print('and anisotropic union-bound and roundoff estimates.')
