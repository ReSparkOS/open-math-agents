"""Integer configuration counts and rational coefficient checks for the cap-set upper bound."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product


def check_geometry():
    pts = list(product(range(3), repeat=3))
    N = len(pts)
    edges = list(combinations(pts, 2))

    def vec(a, b):
        return tuple((s-t) % 3 for s, t in zip(a, b))

    def direction(a, b):
        return min(vec(a, b), vec(b, a))

    def third(a, b):
        return tuple((-s-t) % 3 for s, t in zip(a, b))

    @lru_cache(None)
    def kind(s):
        if any(third(i, j) == k for i, j, k in combinations(s, 3)):
            return 'line'
        if len(s) < 4:
            return {2: 'b', 3: 'c'}[len(s)]
        x, y, z = [vec(t, s[0]) for t in s[1:]]
        det = sum(x[i]*(y[(i+1)%3]*z[(i+2)%3] - y[(i+2)%3]*z[(i+1)%3]) for i in range(3))
        return 'd' if det % 3 else 'e'

    def size(i, j):
        return kind(tuple(sorted(set(i) | set(j))))

    lines = sorted({tuple(sorted((a, b, third(a, b)))) for a, b in edges})
    dirs = {l: direction(*l[:2]) for l in lines}
    segs = {l: list(combinations(l, 2)) for l in lines}
    xy = {direction(pts[0], (1, 0, 0)): 1, direction(pts[0], (0, 1, 0)): -1}
    weights = {l: ({0: 1, 1: -1, 2: 0}[l[0][2]] * xy.get(dirs[l], 0)
                   if all(t[2] == l[0][2] for t in l) else 0) for l in lines}
    assert sum(w*w for w in weights.values()) == 12
    assert all(sum(weights[l] for l in lines if pt in l) == 0 for pt in pts)
    assert all(sum(weights[l] for l in lines if dirs[l] == d) == 0 for d in set(dirs.values()))
    eigen = Counter()
    for l in lines:
        for m in lines:
            counts = Counter(size(e, f) for e in segs[l] for f in segs[m])
            counts.pop('line', None)
            if l == m:
                correct = {'b': 3}
            elif dirs[l] == dirs[m]:
                correct = {'e': 9}
            elif set(l) & set(m):
                correct = {'c': 4, 'e': 1}
            else:
                correct = {'d': 9}
            assert counts == correct
            for typ, coefficient in counts.items():
                eigen[typ] += weights[l]*weights[m]*coefficient
    assert eigen == {t: 36*v for t, v in zip("bcde", (1, -4, 9, -4))}
    fixed = edges[0]
    zz = Counter(size(fixed, e) for e in permutations(pts, 2))
    zz.pop('line')
    assert zz == {'b': 2, 'c': 4*(N-3), 'd': (N-3)*(N-9), 'e': 3*(N-3)}
    x = pts[0]
    t_terms = [(x, y) for y in pts if x != y]
    w_terms = [(y, third(x, y)) for y in pts if x != y]
    tt = Counter(size(e, f) for e in t_terms for f in t_terms)
    ww = Counter(size(e, f) for e in w_terms for f in w_terms)
    tw = Counter(size(e, f) for e in t_terms for f in w_terms)
    assert tt == {'b': N-1, 'c': (N-1)*(N-3), 'line': N-1}
    assert ww == {'b': 2*(N-1), 'e': (N-1)*(N-3)}
    assert tw == {'line': (N-1)**2}
    print(f"Verified all {len(lines)**2} line Gram entries, the 12-line witness and the vertex-square counts.")


def check_coefficients(N):
    basis = [[int(i == j) for j in range(4)] for i in range(4)]
    for b, c, d, e in basis:
        z = 2*b + 4*(N-3)*c + (N-3)*(N-9)*d + 3*(N-3)*e
        rooted = N*(9*b + (N-3)*(c+4*e)) - 9*z
        line = b-4*c-4*e+9*d
        assert rooted + (N-3)*(N-9)*line == (N*N-3*N+9)*b-3*N*(N-3)*c+9*(N-3)*e
    bound = F(1, 3) + F(3, N*(N-3)) + F(3, N)
    assert 2+(N-3)*bound == F(N, 3)+4-F(6, N)


if __name__ == "__main__":
    check_geometry()
    # Each coefficient identity is a polynomial of degree at most two.
    for size in [27, 81, 243]:
        check_coefficients(size)
    print("Verified the cancellation of the fourth moments and the finite cardinality bound.")
