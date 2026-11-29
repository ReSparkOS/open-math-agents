"""Arithmetic replay for the anisotropic integer bound, using Python 3."""
from fractions import Fraction as F
from itertools import product
from math import factorial, lcm


def tile_heights(side, inverse_epsilon, phase):
    # Use the original closed/open EHPS conventions on a translated grid.
    scale = lcm(2, *(offset.denominator for offset in phase))
    den = scale*side
    e = inverse_epsilon
    heights = {}
    for i,j in product(range(side), repeat=2):
        x,y = scale*i+int(scale*phase[0]),scale*j+int(scale*phase[1])
        s = x+y
        low = 2*x>=den and 3*s>2*den and 6*s<=7*den
        band = 6*e*s>=(7*e+6)*den and 12*s<=17*den
        right = 2*x>=den and 2*y<den
        left = 2*x<den<=2*y and 2*e*(2*x+y)>=(3*e+2)*den
        if low or (band and (right or left)):
            heights[i,j] = 24*e**2*s**2+6*(x%(den//2))**2
    return heights, scale


def check_grid(side, e, phase=(F(1,2),F(1,2))):
    heights, scale = tile_heights(side,e,phase)
    rows = repeated = 0
    for (i,j),hy in heights.items():
        for (u,v),hx in heights.items():
            z = ((2*i-u)%side,(2*j-v)%side)
            if z not in heights:
                continue
            a,b = scale*(u-z[0]),scale*(v-z[1])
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
    assert 4*32>(32-22)**2 and 2**22<10**7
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
    for e,side,expected in ((8,24,2096),(8,36,10181),(12,24,2403),(12,36,12308)):
        sites, ordered, repeated = check_grid(side,e,(F(1,7),F(2,11)))
        assert (ordered-sites+repeated)==2*expected
        print("Independent replay, reciprocal epsilon, side, unordered nontrivial rows:",
              e,side,expected)
    print('Verified shell fraction 1/19392, block determinant 1+12 n^2,')
    print('and anisotropic union-bound and roundoff estimates.')
