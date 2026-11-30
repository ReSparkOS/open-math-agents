"""Check norm-graph trades directly from ambient progressions (Python 3.10+)."""
from collections import Counter, defaultdict
from itertools import combinations, product


def affine(a, b, left, right, p):
    return tuple((left*x + right*y) % p for x, y in zip(a, b))


def is_cap(points, p):
    lookup = set(points)
    half = (p+1)//2
    return all(affine(a, b, half, half, p) not in lookup for a, b in combinations(points, 2))


def audit(p):
    half = (p+1)//2
    nu = next(i for i in range(2, p) if pow(i,(p-1)//2,p) == p-1)
    bases = list(product(range(p),repeat=2))
    def norm(x, y):
        return (x*x - nu*y*y) % p
    graph = [(x,y,norm(x,y)) for x,y in bases]
    graph_set = set(graph)
    outsiders = set(product(range(p),repeat=3)) - graph_set

    # An unordered old pair prescribes the outsider uniquely in each role.
    pairs = defaultdict(set)
    middles = defaultdict(set)
    for i,j in combinations(range(len(graph)),2):
        a,b = graph[i],graph[j]
        mid = affine(a,b,half,half,p)
        other_ends = (affine(a,b,2,-1,p), affine(b,a,2,-1,p))
        assert {mid,*other_ends} <= outsiders and len({mid,*other_ends}) == 3
        middles[mid].add((i,j))
        for new in (mid,*other_ends):
            pairs[new].add((i,j))
    assert pairs.keys() == outsiders

    circles = []
    for new in sorted(outsiders):
        z1,z2,height = new
        c = (height - norm(z1,z2)) % p
        edges = pairs[new]
        assert len(edges) == 3*half
        assert len({i for edge in edges for i in edge}) == 2*len(edges)
        assert len(middles[new]) == half
        mid_vertices = {i for edge in middles[new] for i in edge}
        assert mid_vertices == {i for i,(x,y) in enumerate(bases) if norm(x-z1,y-z2) == c}
        circles.append(sum(1<<i for i in mid_vertices))
        # These deletions hit all the directly enumerated conflicts.
        holes = {i for i,j in edges}
        assert len(holes) == 3*half and all(i in holes or j in holes for i,j in edges)
        if new == (0,0,1):
            repaired = [a for i,a in enumerate(graph) if i not in holes] + [new]
            assert is_cap(repaired,p)
    intersections = Counter((a&b).bit_count() for a,b in combinations(circles,2))
    assert max(intersections) == 2

    # A nontrivial equal-size replacement has exactly p common graph points.
    replacement = {(x,y,(z+x)%p) for x,y,z in graph}
    assert is_cap(replacement,p)
    holes = {i for i,a in enumerate(graph) if a not in replacement}
    added = replacement-graph_set
    assert len(holes) == len(added) == p*p-p
    multiplicity = Counter()
    for new in added:
        for i,j in middles[new]:
            assert i in holes or j in holes
            multiplicity[i if i in holes else j] += 1
    n,h,k = len(added),len(holes),half
    first = sum(multiplicity.values())
    second = sum(r*r for r in multiplicity.values())
    assert first == n*k and first**2 <= h*second and second <= n*(k+2*n-2)
    assert (k*k-k+2)//2 == (p*p+7)//8
    lower = max(3*k,(p*p+7)//8)
    # Below the claimed cutoff even the largest permitted h<=n fails an input bound.
    for n in range(1,len(outsiders)+1):
        h = min(n, lower-1)
        assert h < 3*k or h*(k+2*n-2) < n*k*k
    print(f"p={p}, nonsquare={nu}, outsiders={len(outsiders)}, exact cost={3*k}, "
          f"equal-or-larger trade needs >={lower} old deletions")
    print("  intersections by size",dict(sorted(intersections.items())),
          "verified equal-size trade",len(added))


if __name__ == "__main__":
    for p in (5,7,11,13):
        audit(p)
