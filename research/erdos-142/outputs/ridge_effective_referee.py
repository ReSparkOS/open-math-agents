"""Exact checks of the fixed tile and the uniform integer cutover. Python 3 only."""
from fractions import Fraction as F

e = F(1, 10**12)
s = F(1, 100)
m = 100
assert (e+s)*m >= 1
theta = F(1476619263643119, 5000000000000000)-s/6
assert theta == F(4404857790929357, 15000000000000000)
old_bound = 96/e**2+2
offset = 2*old_bound+3
factor = (offset+5)/e**2
ceiling = 1+16*max(e-s, 0)
height_cap = offset+factor*(1+128*(3*ceiling)**(5*m))+1
assert 2**966 < height_cap <= 2**967
assert theta**13 * 2**23 >= 1

# For d >= d0, set u=d+1, j=ceil(3u/52), b=ceil(2u/3)+1,
# k=13j, M=2**b. Then 4k >= 3u and 3b > 2u, so M**(2k)>2**(u*u).
# J=2**(2b+969)*k strictly exceeds 2*M**2*k*height_cap.
# k <= u <= 32768*(floor(u/32768)+1) <= 2**(15+floor(u/32768)).
# The dyadic loss is at most 23j+2b+969+15+floor(u/32768).
# Bound its five rounding contributions by affine functions and compare slopes.
d0 = 180000
slope = F(69,52)+F(4,3)+F(1,32768)
intercept = 23+4+969+15
target = F(1333,500)
assert slope < target
assert slope*(d0+1)+intercept <= target*d0
assert 180000**2 == 32400000000

# The displayed exponent coefficient lies strictly below the EHPS leading coefficient.
assert (target/2)**2 < F(231,130)
assert 2**231 * 7**130 < 24**130
print("theta =",theta)
print("2^966 < explicit cap <= 2^967")
print("dyadic bound certified for every d >= 180000 by slope and intercept")
print("cutoff log2(N) = 32400000000; coefficient = 1333/500")
