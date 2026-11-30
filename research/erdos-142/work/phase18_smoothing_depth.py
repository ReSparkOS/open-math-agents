"""An exact check of two almost-period kernels in characteristic three."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def check(modulus):
    # modulus contains the low-to-high coefficients of a monic irreducible polynomial.
    m = len(modulus) - 1
    T = list(product(range(3), repeat=m))
    zero, one = T[0], (1,) + (0,) * (m-1)
    q = len(T)

    def minus(x, y):
        return tuple((a-b) % 3 for a, b in zip(x, y))

    def square(x):
        c = [0] * (2*m-1)
        for i, a in enumerate(x):
            for j, b in enumerate(x):
                c[i+j] += a*b
        for i in range(len(c)-1, m-1, -1):
            lead = c[i]
            for j in range(m+1):
                c[i-m+j] -= lead * modulus[j]
        return tuple(a % 3 for a in c[:m])

    layers = [{(x, square(x)) for x in T}, {(square(x), x) for x in T}]
    N = q*q
    W = list(product(T, repeat=2))
    origin, axis = (zero, zero), (one, zero)

    def sub(u, v):
        return (minus(u[0], v[0]), minus(u[1], v[1]))

    # The possible tag progressions on {0,1} in F3 are constant.
    assert not any(i != j and (i+k-2*j) % 3 == 0
                   for i,j,k in product(range(2), repeat=3))
    a = Counter()
    for layer in layers:
        for y in layer:
            for x in layer:
                d = sub(x,y)
                assert x == y or sub(y,d) not in layer
                a[d] += 1
    assert a[origin] == 2*q and sum(a.values()) == 2*N
    assert all(a[z] == sum(k != zero for k in z) for z in W if z != origin)

    # Counts per first-coordinate fibre of X. Only these counts enter T_X F.
    counts = {u: N if u == origin else 2 for u in W}
    total = sum(counts.values())
    rho = F(N-2, total)
    assert total == 3*N-2 and F(1,4) <= rho < F(1,2)

    # Exact character census in the two coordinates. For a nontrivial first
    # character the numerator is N-2 or -sum_{w=±e} eta(w). The latter
    # equals -2 or 1, including subtypes with nontrivial eta(e).
    assert max(N-2, 2) * 2 < total

    f0 = {u: F(27*a[u], 8) for u in W}
    # For the direct cyclic convolution we need only four output differences;
    # repeated convolution is checked explicitly at q=3,9. At q=27 check all
    # input differences and a one-step convolution at both comparison points.
    def smooth_at(f, u, kernel, norm):
        return sum(kernel[v] * f[sub(u,v)] for v in W) / norm

    rounds = 4 if q <= 9 else 1
    f = f0
    for k in range(1, rounds+1):
        if k < rounds:
            f = {u: smooth_at(f, u, counts, total) for u in W}
            gap = f[origin]-f[axis]
        else:
            gap = smooth_at(f, origin, counts, total) - smooth_at(f, axis, counts, total)
        assert gap == F(27*(2*q-1),8) * rho**k
    flat = dict.fromkeys(W, 2)
    assert smooth_at(f0, origin, flat, 2*N) == smooth_at(f0, axis, flat, 2*N)
    print(f"q={q}, cap layer size={2*q}, tag-zero differences={N}, "
          f"|X|={total}, |X'|={2*N}, rho={rho}, "
          f"checked rounds={rounds}, gap after last round={gap}, flat gap=0")


if __name__ == "__main__":
    check((0, 1))
    check((1, 0, 1))
    check((1, 2, 0, 1))

