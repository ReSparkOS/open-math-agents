"""Independent digit DP and explicit two-shell progression certificates."""
from functools import lru_cache
from math import isqrt


@lru_cache(maxsize=None)
def four_squares(n):
    pairs = {}
    for x in range(isqrt(n) + 1):
        for y in range(isqrt(n - x*x) + 1):
            pairs[x*x + y*y] = (x, y)
    for s, a in pairs.items():
        if n-s in pairs:
            return a + pairs[n-s]
    raise AssertionError(("four-square decomposition missing", n))


def make_row(m, t, parity_bit, filler, step):
    """Middle radius 17 t² + parity_bit (2t+1) + 2 filler; jump 2 step."""
    width = min(t, m-t)
    assert parity_bit in (0, 1) and t + parity_bit <= m
    assert 0 <= filler <= width**2 and 1 <= step <= width**2
    y = []
    for u in four_squares(filler):
        y.extend((t + u, t - u))
    y += [t]*8 + [t+parity_bit]
    d = [0]*8
    for v in four_squares(step):
        d.extend((v, -v))
    d.append(0)
    x = tuple(a-b for a, b in zip(y, d))
    z = tuple(a+b for a, b in zip(y, d))
    y = tuple(y)
    assert len(x) == len(y) == len(z) == 17 and x != z
    assert all(0 <= a <= m for point in (x, y, z) for a in point)
    assert all(a+c == 2*b for a,b,c in zip(x,y,z))
    norm = lambda p: sum(a*a for a in p)
    r = 17*t*t + parity_bit*(2*t+1) + 2*filler
    assert norm(y) == r and norm(x) == norm(z) == r + 2*step
    return r, r + 2*step


def all_forbidden_by_direct_digits(m):
    """Enumerate all equal-endpoint-norm rows using independent coordinates.

    States track (middle norm, norm of step, dot product). The choices cover
    every integer coordinate AP, with no four-square or paired ansatz.
    """
    choices = {(v*v, s*s, v*s) for v in range(m+1)
               for s in range(-min(v, m-v), min(v, m-v)+1)}
    states = {(0, 0, 0)}
    for _ in range(17):
        states = {(r+u, k+v, a+w) for (r,k,a) in states for (u,v,w) in choices}
    return {(r, r+k) for r,k,a in states if a == 0 and k > 0}


def main():
    for m in (2, 3, 4):
        forbidden = all_forbidden_by_direct_digits(m)
        claimed = {make_row(m,t,bit,filler,step)
                   for t in range(1,m) for bit in range(2)
                   for filler in range(min(t,m-t)**2 + 1)
                   for step in range(1,min(t,m-t)**2 + 1)}
        assert claimed and claimed <= forbidden
        print(f"m={m}: {len(claimed)} constructed shell pairs, "
              f"{len(forbidden)} in the exhaustive independent 17-digit DP")
    tested = 0
    for m in (80, 128, 193, 257):
        for r in range(0, 17*m*m+1, 503):
            t = isqrt(r//17)-1
            w = min(t,m-t)
            if t < 1 or w*w < 34*(t+1):
                continue
            residual = r-17*t*t
            bit = residual%2
            filler = (residual-bit*(2*t+1))//2
            for k in {1, w*w, max(1, (7*r+11)%(w*w+1))}:
                assert make_row(m,t,bit,filler,k) == (r,r+2*k)
                tested += 1
    assert tested > 0
    print(f"{tested} explicit middle/upper shell pairs passed the large-cube test")


if __name__ == "__main__":
    main()
