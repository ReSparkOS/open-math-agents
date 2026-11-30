"""Single cyclic-table spherical transfer on explicit binary vector templates."""

from fractions import Fraction
from itertools import combinations, permutations, product


SPHERES = {
    2: ((0, 1), (0, 1), (0, 1)),
    3: ((0, 1, 3), (0, 1, 3), (1, 3, 4)),
    4: ((0, 1, 3, 4), (0, 1, 3, 4), (0, 1, 3, 4)),
    5: ((0, 1, 3, 4, 9), (0, 1, 4, 9, 10), (1, 4, 9, 10, 13)),
}
SOURCES = dict(SPHERES)
SOURCES[4] = ((0, 1, 4, 5), (0, 1, 3, 4), (1, 4, 5, 8))
SOURCES[5] = ((0, 1, 3, 4, 9), (0, 1, 3, 8, 9), (1, 3, 4, 9, 12))


def vector_sites(rows):
    digits = lambda x: tuple(x // 3**i % 3 for i in range(3))
    lists = tuple(tuple(map(digits, role)) for role in rows)
    for role in lists:
        # Four times squared distance to (1/2,1/2,1/2).
        assert all(sum((2*t-1)**2 for t in v) == 3 for v in role)
        assert len(set(role)) == len(role)
    return lists


def indices(edges, n, weighted):
    """List-index to group-index maps, normalizing both input origins to zero."""
    all_maps = list(permutations(range(n)))
    inputs = [v for v in all_maps if v[0] == 0]
    best = -1
    for a, b in product(inputs, repeat=2):
        constraints = [(k, (a[i]+b[j]) % n, w) for i, j, k, w in edges]
        for c in all_maps:
            score = sum(w if weighted else 1 for k, target, w in constraints if c[k] == target)
            if score > best:
                best, solution = score, (a, b, c)
    return best, solution


def check(n):
    x, y, z = vector_sites(SPHERES[n])
    edge = [(i, j, k, 1) for i, j, k in product(range(n), repeat=3)
            if tuple(a+b for a, b in zip(x[i], y[j])) == z[k]]
    bound, (pi, qi, ri) = indices(edge, n, False)
    target_graph = {(pi[i], qi[j], ri[k]) for i, j, k, _ in edge}
    assert 32*bound >= 3*len(edge)

    a, b, c = SOURCES[n]
    for role in (a, b, c):
        assert all((u+v) % 2 or (u+v)//2 not in role for u, v in combinations(role, 2))
    source = [(i, j, k, 1+(i+1)*(j+2)*(k+3) % 11)
              for i, j, k in product(range(n), repeat=3) if a[i]+b[j] == c[k]]
    source_best, (ia, ib, ic) = indices(source, n, True)
    total_weight = sum(w for i, j, k, w in source)
    assert 32*source_best >= 3*total_weight
    total = 0
    for i, j, k, weight in source:
        u, v, w = ia[i], ib[j], ic[k]
        hits = sum(((u+s) % n, (v+t) % n, (w+s+t) % n) in target_graph
                   for s, t in product(range(n), repeat=2))
        if (u+v-w) % n == 0:
            assert hits == bound
        assert hits <= bound
        total += weight*hits
    assert total >= source_best*bound
    top = sum(sorted((sum(i+j == k for i,j in product(range(n), repeat=2))
                      for k in range(2*n-1)), reverse=True)[:n])
    assert top == (3*n*n + 3) // 4
    print("n", n, "vector rows", len(edge), "best cyclic mask on this template", bound,
          "source weighted rows", total_weight, "cyclic source weight", source_best,
          "mean spherical weight", Fraction(total, n*n), "interval benchmark", top)


if __name__ == "__main__":
    for size in SPHERES:
        check(size)
