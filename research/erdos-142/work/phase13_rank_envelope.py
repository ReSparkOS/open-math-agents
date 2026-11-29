"""Rational rectangular certificates for the two-score zero-tag envelope.

Run with Python 3, using only its standard library. No real powers or
logarithms participate in any certificate. The output specifies the open
rectangles by formula, so a certificate does not require a list of vertices.
"""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import ceil, comb, floor


L, H, C, T, E, ETA = map(F, ('1/2', '1/3', '9/16', '1/50', '7/50', '1/60000'))
K, PAY = 10000, F(5, 2)
RHI, RLO = F(100043, 100000), F(99975, 100000)
FIXED = F(7, 36) + F(437494000009, 18000000000000) + F(312495500009, 18000000000000) + 2*F(266646667, 9600000000)
EIGHT = F(6937277575883, 23625000000000)


def binomial_lower(x):
    assert x >= 1
    return sum(comb(K, i)*(x-1)**i for i in range(17))


def middle_ratio(a):
    u = min(a/2, L-H)
    return max(H/(C-u), E*H/(T+L-u-H))


def level(a, ratio):
    # Least n at which max(n/(C-a), En/(T+L-a-n)) reaches ratio.
    # This formula is used only for testing n within the physical domain.
    return min(ratio*(C-a), ratio*(T+L-a)/(E+ratio))


def enclose(bins, resolution):
    assert bins > 0 and resolution > 0
    assert binomial_lower(RHI) >= PAY*C/T
    assert binomial_lower(1/RLO) > C/(PAY*T)
    lower = upper = occupied = 0
    for i in range(bins):
        left, right = L*i/bins, L*(i+1)/bins
        lower_cap = floor(resolution*min(H, L-right))
        upper_cap = ceil(resolution*min(H, L-left))
        passing = ceil(resolution*max(ETA, level(left, RHI*middle_ratio(right))))
        necessary = floor(resolution*max(ETA, level(right, RLO*middle_ratio(left))))
        lower += max(0, lower_cap-passing)
        upper += max(0, upper_cap-necessary)
        occupied += int(lower_cap > passing)
    weight = L/(4*bins*resolution)
    return FIXED + weight*lower, FIXED + weight*upper, occupied


def affine_bounds(form, left, right):
    """Upper and lower affine bounds on a fractional-linear function."""
    A,B,D,E0 = form
    def val(x):
        return (A+B*x)/(D+E0*x)
    assert min(D+E0*left,D+E0*right)>0
    slope = (val(right)-val(left))/(right-left)
    secant = (val(left)-slope*left,slope)
    mid = (left+right)/2
    deriv = (B*D-A*E0)/(D+E0*mid)**2
    tangent = (val(mid)-deriv*mid,deriv)
    convex = -E0*(B*D-A*E0)>=0
    return (secant,tangent) if convex else (tangent,secant)


def affine_cells(parts, inner):
    """Verified rational trapezoids; a tuple gives x-ends and vertical thicknesses."""
    assert binomial_lower(RHI)>=PAY*C/T and binomial_lower(1/RLO)>C/(PAY*T)
    switch = 2*(T+L-H-E*C)/(1-E)
    cuts = (F(0),L-H,switch,2*(L-H),L)
    assert all(x<y for x,y in zip(cuts,cuts[1:]))
    cells = []
    scale = RHI if inner else RLO
    for start,stop in zip(cuts,cuts[1:]):
        for j in range(parts):
            l,r = (start+(stop-start)*i/parts for i in (j,j+1))
            # Write the largest middle ratio as p/(d+e*a) on this interval.
            if r<=switch:
                p,d,e = H,C,F(-1,2)
            elif r<=2*(L-H):
                p,d,e = E*H,T+L-H,F(-1,2)
            else:
                p,d,e = E*H,T,F(0)
            for x in (l,r):
                assert p/(d+e*x)==middle_ratio(x)
            # Solve each endpoint ratio's inequality for n.
            g1 = (scale*p*C,-scale*p,d,e)
            g2 = (scale*p*(T+L),-scale*p,E*d+scale*p,E*e)
            g1 = affine_bounds(g1,l,r)[0 if inner else 1]
            g2 = affine_bounds(g2,l,r)[0 if inner else 1]
            lines = [g1,g2,(ETA,0),(H,0),(L,-1)]
            corners = {l,r}
            for k,(u,v) in enumerate(lines):
                for w,x in lines[:k]:
                    if v!=x:
                        cut = (w-u)/(v-x)
                        if l<cut<r:
                            corners.add(cut)
            def boundaries(a):
                low = max(ETA,min(g1[0]+g1[1]*a,g2[0]+g2[1]*a))
                return low,min(H,L-a)
            xs = sorted(corners)
            for x,y in zip(xs,xs[1:]):
                bottom_x,top_x = boundaries(x)
                bottom_y,top_y = boundaries(y)
                if (top_x-bottom_x)+(top_y-bottom_y)>0:
                    assert bottom_x<=top_x and bottom_y<=top_y
                    cells.append((x,y,bottom_x,bottom_y,top_x,top_y))
    return cells


def cell_area(cells):
    return sum((b-a)*(s+t-u-v)/8 for a,b,u,v,s,t in cells)


def log_bounds(x, count=40):
    assert x >= 1
    z = (x-1)/(x+1)
    subtotal = 2*sum(z**(2*i+1)/(2*i+1) for i in range(count))
    tail = 2*z**(2*count+1)/((2*count+1)*(1-z*z))
    return subtotal, subtotal+tail


def coefficient_upper(theta, denominator):
    with localcontext() as ctx:
        ctx.prec = 35
        x = Decimal(theta.denominator)/theta.numerator
        approx = 2*(x.ln()/Decimal(2).ln()).sqrt()
        value = F(ceil(denominator*approx), denominator)
    assert value**2*log_bounds(F(2))[0] > 4*log_bounds(1/theta)[1]
    return value


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bins', type=int, nargs='+', default=[24, 96, 3072])
    parser.add_argument('--resolution', type=int, default=12000000)
    parser.add_argument('--parts', type=int, nargs='+', default=[1, 2, 8])
    options = parser.parse_args()
    for count in options.bins:
        inner, outer, rectangles = enclose(count, options.resolution)
        assert inner <= outer
        coefficient = coefficient_upper(inner, 10**7)
        print(f'{count} bins; {rectangles} nonempty rectangles; vertical grid {options.resolution}')
        print(f'certified areas [{inner},{outer}] = [{float(inner):.10f},{float(outer):.10f}]')
        print(f'inner excess over eight {inner-EIGHT}; certified coefficient < {coefficient} = {float(coefficient):.7f}')
    for pieces in options.parts:
        assert pieces>0
        cells = affine_cells(pieces,True)
        inner = FIXED+cell_area(cells)
        outer = FIXED+cell_area(affine_cells(pieces,False))
        scale = 10**10
        lo,hi = F(floor(scale*inner),scale),F(ceil(scale*outer),scale)
        assert lo<=inner<=outer<=hi
        coefficient = coefficient_upper(lo,10**7)
        print(f'{pieces} tangent/secant subdivisions of each chamber; {len(cells)} nonempty cells')
        print(f'certified rational enclosure [{lo},{hi}] = [{float(lo):.10f},{float(hi):.10f}]')
        print(f'inner excess over eight > {lo-EIGHT}; certified coefficient < {coefficient} = {float(coefficient):.7f}')
