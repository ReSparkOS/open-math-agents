"""Check the Elsholtz–Roth fourth-floor substitution with rational arithmetic."""
from fractions import Fraction as F

area = F(29894431539, 10**11)
beta = F(137, 1000)
volume = F(73446607289, 800000000000) + beta**2 * (area - F(7, 24))
assert volume == F(27583455990041473, 300000000000000000)

def log_interval(x, terms=20):
    # log(x) = 2 atanh(t). Bound the positive tail by a geometric series.
    t = (x - 1) / (x + 1)
    assert 0 < t < 1
    low = 2 * sum(t**(2*i+1) / (2*i+1) for i in range(terms))
    tail = 2 * t**(2*terms+1) / ((2*terms+1) * (1-t*t))
    return low, low+tail

# log2(1/volume) = 3 + ln(1/(8 volume))/ln(2).
lo, hi = log_interval(1/(8*volume))
l2, h2 = log_interval(F(2))
assert F(2624152194, 10**9)**2 < 2*(3+lo/h2)
assert 2*(3+hi/l2) < F(2624152195, 10**9)**2
print(volume, "gives a coefficient between 2.624152194 and 2.624152195")
