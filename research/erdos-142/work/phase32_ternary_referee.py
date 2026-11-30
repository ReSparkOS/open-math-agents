"""Independent exact partition proof for the sharp 19-point ternary-cube obstruction."""
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, log

POINTS = tuple(product(range(3), repeat=3))
INDEX = {v: i for i, v in enumerate(POINTS)}
ZERO, E1, E2, E3 = (INDEX[x] for x in ((0,0,0),(1,0,0),(0,1,0),(0,0,1)))
LINES = tuple((i,j,k) for i,j,k in combinations(range(27),3)
              if all((POINTS[i][u]+POINTS[j][u]+POINTS[k][u])%3 == 0 for u in range(3)))
PLANE = tuple(i for i,x in enumerate(POINTS) if x[2] == 0)

def normalized_family(holes):
    """List all images that put some ordered affine basis of the holes at the standard basis."""
    images = set()
    rank = 2 if all(i in PLANE for i in holes) else 3
    standard = (ZERO,E1,E2,E3)[:rank+1]
    coordinates = tuple(product(range(3), repeat=rank))
    for basis in permutations(sorted(holes),rank+1):
        org = POINTS[basis[0]]
        vectors = [tuple((b-a)%3 for a,b in zip(org,POINTS[i])) for i in basis[1:]]
        reverse = {}
        for t in coordinates:
            q = tuple((org[u]+sum(c*v[u] for c,v in zip(t,vectors)))%3 for u in range(3))
            reverse[INDEX[q]] = INDEX[t+(0,)*(3-rank)]
        if len(reverse) != len(coordinates):
            continue
        image = frozenset(reverse[i] for i in holes)
        assert all(i in image for i in standard)
        images.add(image)
    return images

def representatives():
    tetra = frozenset((ZERO,E1,E2,E3))
    tri = frozenset((ZERO,E1,E2))
    normalized = {tetra.union(t) for t in combinations(sorted(set(range(27))-tetra),3)}
    normalized.update(tri.union(t) for t in combinations(sorted(set(PLANE)-tri),4))
    seen = set()
    reps = []
    for h in sorted(normalized,key=sorted):
        if h in seen:
            continue
        orbit = normalized_family(h)
        assert h in orbit and not (orbit & seen)
        seen.update(orbit)
        reps.append(h)
    assert seen == normalized
    return reps,len(normalized)

def partition_check(holes):
    """Branch on the pair that must agree in a tricolored line; allow infinitely many colors."""
    retained = sorted(set(range(27))-holes)
    index = {x:i for i,x in enumerate(retained)}
    edges = [tuple(index[x] for x in edge) for edge in LINES if not holes.intersection(edge)]
    @lru_cache(None)
    def solve(groups):
        first = None
        for i,j,k in edges:
            a,b,c = groups[i],groups[j],groups[k]
            if a==b==c:
                return False
            if first is None and len({a,b,c})==3:
                first=(a,b,c)
        if first is None:
            return True
        for a,b in combinations(sorted(first),2):
            if solve(tuple(a if c==b else c for c in groups)):
                return True
        return False
    result=solve(tuple(range(len(retained))))
    return result,solve.cache_info().misses

def main():
    assert len(LINES)==117
    # Two intact coordinate layers, plus one singleton on the punctured layer.
    # Reindex the displayed digits to use x varying fastest.
    digits = [-1]*8+[0,0,0,1,0,0,1,1,1,2,1,1,0,1,1,0,0,0,2]
    witness = {i:digits[x+3*y+9*z] for i,(x,y,z) in enumerate(POINTS) if digits[x+3*y+9*z]>=0}
    assert len(witness)==19
    kept = [e for e in LINES if all(x in witness for x in e)]
    assert all(len({witness[x] for x in e})==2 for e in kept)
    assert all(any((values[i]+values[(i+2)%3]-2*values[(i+1)%3])%5 == 0
                   for i in range(3)) for values in combinations(range(5),3))
    print("19-point witness;",len(kept),"retained affine lines; every one uses exactly two of the three labels")
    rr, size = representatives()
    print("normalized seven-hole masks",size,"affine types",len(rr))
    count=0
    for h in rr:
        possible,nodes=partition_check(h)
        assert not possible
        count+=nodes
        print("seven holes",sorted(h),"partition states",nodes)
    print("all unrestricted-color cases rejected; total distinct partition states across types",count)
    # Independent check of the rank-two rule and the actual 3-cap maximum.
    pairs=[(u,v) for u,v in combinations(PLANE,2)]
    lines=[e for e in LINES if set(e)<=set(PLANE)]
    caps=[set(t) for t in combinations(PLANE,4) if not any(set(e)<=set(t) for e in lines)]
    assert all(any(set(e)<=set(t) for e in lines) for t in combinations(PLANE,5))
    print("plane has",len(pairs),"pairs,",len(lines),"lines,",len(caps),"four-point caps")
    # EG bound from its elementary generating-function test at x=3/5.
    rho=(1+.6+.6**2)/(3*.6**(2/3))
    tau=-log(rho)/log(3)
    print("upper density exponent using x=3/5: tau squared",round(tau*tau,9))

if __name__=='__main__':
    main()

