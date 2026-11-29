"""Rational certificate for three open 3D boxes allowing negative sum carry."""
from fractions import Fraction as F
from itertools import combinations_with_replacement


radius = F(1, 240)
eps = F(1, 6)
A, B = 22/eps**2, 8
centres = [tuple(F(t, 48) for t in point)
           for point in [(1, 1, 1), (47, 23, 23), (45, 45, 45)]]

# Each closed box lies in the representative cube and avoids both fold planes.
for point in centres:
    assert all(radius < t < 1-radius for t in point)
    assert all(abs(t-F(1, 2)) > radius for t in point[:2])
for i, j in [(0, 1), (0, 2), (1, 2)]:
    assert max(abs(x-y) for x,y in zip(centres[i],centres[j])) > 2*radius

# Centre carries are multiples of 1/48 and each coordinate error is below 4r.
assert 4*radius < F(1, 48)
branches = []
for i, k in combinations_with_replacement(range(3), 2):
    for j in range(3):
        carry = tuple(x+z-2*y for x,y,z in zip(centres[i],centres[j],centres[k]))
        if all(c.denominator == 1 for c in carry):
            branches.append(((i, j, k), carry))
assert branches == [((0, 0, 0), (0, 0, 0)), ((0, 1, 2), (-1, 0, 0)),
                    ((1, 1, 1), (0, 0, 0)), ((2, 2, 2), (0, 0, 0))]

# Equality of these quadratic forms at the three standard basis vectors and
# their pairwise sums proves the identity for real endpoint differences.
for i, j in combinations_with_replacement(range(3), 2):
    a,b,c = [int(t == i or t == j) for t in range(3)]
    s,t = a+b+c, a+b
    assert A*s*s+B*(a*a+b*b)-2*(a*a+b*b+c*c) == (A-6)*s*s+(2*s+t)**2+3*(a-b)**2
assert A >= 6 and B == 8

# Interval bounds for the only mixed branch use three-coordinate sums.
p,m,q = map(sum, centres)
width = 3*radius
primary = p*p+q*q-2*m*m
lower = (p-width)**2+(q-width)**2-2*(m+width)**2
assert min(p,m,q) > width
assert primary == F(13, 32) and lower == F(19, 80)
residual_lower = A*lower-8-3
volume = 3*(2*radius)**3
assert residual_lower == F(1771, 10) and volume == F(1, 576000)
print('centre branches:', branches)
print('mixed primary centre / lower:', primary, lower)
print('mixed residual lower:', residual_lower, 'volume:', volume)
