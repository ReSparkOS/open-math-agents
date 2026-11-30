"""Check the rational endpoint of the partial group-table stability theorem."""

from fractions import Fraction as Q
from itertools import product


def constants():
    lo, hi = Q(7071, 10000), Q(7072, 10000)
    assert lo**2 < Q(1, 2) < hi**2
    assert Q(9238, 10000)**2 < (1+lo)/2
    assert 1 - Q(762, 10000) - Q(1, 1000) > Q(92, 100)
    t = Q(8, 100)
    assert Q(1, 10) - Q(2025, 10000)*t - Q(41, 10)*t*t - t**3 > 0
    assert 1 - Q(205, 100)*t - t*t > 0
    eps, n, eta = Q(1, 128), 10000, Q(1, 2000)
    parity = Q(1, 2) + 8*eps + Q(8, n)
    upper = Q(81, 10) * (Q(762, 10000)*parity+2*eta) / Q(2928, 10000)
    lower = 2*(1-Q(1, n))*(Q(5, 8)-eps)
    assert upper < lower
    print("Combined failure probability upper and lower:", upper, lower)


def correlations(n):
    real, imag = (1, 0, -1, 0), (0, 1, 0, -1)
    tested = 0
    for f in product(range(4), repeat=n):
        num = sum(real[(f[(x+d) % n]+f[(x-d) % n]-2*f[x]) % 4]
                  for x in range(n) for d in range(n))
        for freq in range(n):
            phases = [(v-(4//n)*freq*x) % 4 for x, v in enumerate(f)]
            power = sum(real[v] for v in phases)**2 + sum(imag[v] for v in phases)**2
            # Re E f_+ f_- conj(f_0)^2 >= 2 |E f(x) conj(chi(x))|^4 - 1.
            assert (num+n*n)*n*n >= 2*power**2
            tested += 1
    print("Cyclic order, map/character cases:", n, tested)


if __name__ == "__main__":
    constants()
    correlations(2)
    correlations(4)
