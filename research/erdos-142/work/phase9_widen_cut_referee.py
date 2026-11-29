"""Independent exact feasibility and area referee for the cut-and-refill tile.

All geometric tests use strict rational linear inequalities and integer
Fourier--Motzkin elimination. No external libraries or geometry code.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm


TRIM = F(1,10**6)
CAP = F(169,120)
BOTTOM = 2*CAP-1
LENGTH = 2-BOTTOM
DEPTH = F(11,6)-BOTTOM
ETA = F(1,60000)


class Aff(tuple):
    """Four coefficients, then the constant term."""
    def __add__(self, rhs):
        if not isinstance(rhs, Aff):
            rhs = Aff((0,0,0,0,rhs))
        return Aff(x+y for x,y in zip(self,rhs))
    __radd__ = __add__

    def __neg__(self):
        return Aff(-x for x in self)

    def __sub__(self, rhs):
        return self + (-rhs)

    def __rsub__(self, lhs):
        return -self + lhs

    def __mul__(self, scalar):
        return Aff(scalar*x for x in self)
    __rmul__ = __mul__


X, Y, U, V = (Aff(int(i == j) for i in range(5)) for j in range(4))


def primitive(row):
    divisor = gcd(*row) or 1
    return tuple(v//divisor for v in row)


def feasible(forms):
    rows = set()
    for form in forms:
        den = lcm(*(F(x).denominator for x in form))
        rows.add(primitive(tuple(int(x*den) for x in form)))
    for dim in reversed(range(5)):
        if any(not any(row[:-1]) and row[-1] <= 0 for row in rows):
            return False
        rows = {row for row in rows if any(row[:-1])}
        if not rows:
            return True
        assert dim
        def cost(col):
            return sum(r[col]>0 for r in rows)*sum(r[col]<0 for r in rows)
        j = min(range(dim),key=cost)
        positive = [r for r in rows if r[j] > 0]
        negative = [r for r in rows if r[j] < 0]
        kept = {r[:j]+r[j+1:] for r in rows if r[j]==0}
        for p,n in product(positive,negative):
            elim = tuple((-n[j])*a+p[j]*b for a,b in zip(p,n))
            kept.add(primitive(elim[:j]+elim[j+1:]))
        rows = kept
    raise AssertionError('Elimination did not terminate')


def old(index,x,y):
    s = x+y
    forms = [x,1-x,y,1-y,CAP-s]
    if index == 0:
        return forms+[x-F(1,2),s-F(2,3),F(7,6)-s]
    forms += [s-F(7,6)-TRIM,F(17,12)-s]
    if index == 1:
        return forms+[x-F(1,2),F(1,2)-y]
    return forms+[F(1,2)-x,y-F(1,2),2*x+y-F(3,2)-TRIM]


def hole(x,y):
    return [x,1-x,y,1-y,x+y-BOTTOM,F(11,6)-x-y]


def geometric_checks():
    # Positive controls guard against vacuous or reversed feasibility tests.
    assert all(feasible(old(i,X,Y)) for i in range(3))
    assert feasible(hole(X,Y)) and not feasible([X,-X])
    excluded = 0
    for i,j in product(range(3),repeat=2):
        for a,b in product((0,1),repeat=2):
            forms = old(i,X,Y)+old(j,U,V)+hole(X+U-a,Y+V-b)
            assert not feasible(forms)
            excluded += 1

    # Write X,Y for the doubled endpoint, U,V for the doubled middle.
    # The physical old endpoint equals (U,V) minus the new endpoint modulo 1.
    # Its unwrapped coordinates are between -1 and 1.
    active = 0
    for tag in ((0,1),(1,0),(0,0)):
        qx,qy = (X+tag[0])*F(1,2), (Y+tag[1])*F(1,2)
        nq,nr = X+Y-BOTTOM,U+V-BOTTOM
        aq,ar = 1-X,1-U
        forms = hole(X,Y)+hole(U,V)+[nq-ETA,nr-ETA]
        if tag == (0,0):
            forms += [aq-F(1,12),F(1,8)-aq,nq-F(1,64)]
            failure = 2*ar-aq
        else:
            failure = 2*nr-nq
        for i in range(3):
            for a,b in product((0,1),repeat=2):
                chamber = forms+old(i,U-qx+a,V-qy+b)
                active += feasible(chamber)
                assert not feasible(chamber+[failure])
                excluded += 1
    assert active > 0
    return excluded,active


def affine_integral(slope,constant,start,end):
    return slope*(end**2-start**2)/2+constant*(end-start)


def area_check():
    # Horizontal lengths on a line of ordinary coordinate sum s in the
    # upper right and upper left polygons; the latter switches at turn.
    start,turn = F(7,6)+TRIM,F(5,4)+TRIM/2
    assert start < turn < CAP < F(17,12)
    lower = F(7,36)
    right = affine_integral(-1,F(3,2),start,CAP)
    left = (affine_integral(1,-1-TRIM,start,turn)
            +affine_integral(-1,F(3,2),turn,CAP))
    base = lower+right+left
    assert base == F(1160831000003,4000000000000)
    assert (BOTTOM,LENGTH,DEPTH) == (F(109,60),F(11,60),F(1,60))
    assert F(1,8)+DEPTH < LENGTH and ETA < F(1,64)
    kept = affine_integral(-1,LENGTH,ETA,DEPTH)
    rectangle = (F(1,8)-F(1,12))*(DEPTH-F(1,64))
    total = base+(2*kept+rectangle)/4
    assert total == F(10500314627527,36000000000000)
    assert total-F(7,24) == F(314627527,36000000000000) > 0
    C = F(1,2)
    odd_ratio = 2*(C-LENGTH)/C
    extra_ratio = F(1,64)/DEPTH*(C-F(1,24))/(C-F(1,12))
    assert min(odd_ratio,extra_ratio) == F(33,32)
    assert (C-LENGTH)/C*F(33,32)**48 >= F(5,2)
    return total


if __name__ == '__main__':
    assert __debug__, 'Run with assertions enabled.'
    excluded,active = geometric_checks()
    print('Exact infeasible chambers:',excluded,'; feasible mixed-row chambers:',active)
    total = area_check()
    print('Planar area:',total,'; surplus over 7/24:',total-F(7,24))
