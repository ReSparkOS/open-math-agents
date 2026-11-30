"""Exact small multiplication-table agreement optima and the hexagonal hash constant."""
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd
from collections import Counter
from random import Random


def form(n, terms):
    out = [0] * (3 * n)
    for i, c in terms:
        out[i] += c
    return tuple(out)


def primitive(v):
    scale = 0
    for x in v:
        scale = gcd(scale, x)
    return tuple(x // scale for x in v) if scale > 1 else v


def residue(v, basis):
    for j, w in basis:
        if v[j]:
            a, b = w[j], v[j]
            v = primitive(tuple(a*x-b*y for x, y in zip(v, w)))
    return v


def witness(basis, forbidden):
    nvars = len(forbidden[0])
    pivots = {j for j, _ in basis}
    for seed in range(2, 10000):
        x = [Fraction(seed**i if i not in pivots else 0) for i in range(nvars)]
        for j, w in sorted(basis, reverse=True):
            x[j] = -sum(w[i]*x[i] for i in range(j+1, nvars))/w[j]
        if all(sum(v*z for v, z in zip(f, x)) for f in forbidden):
            d = 1
            for z in x:
                d = d * z.denominator // gcd(d, z.denominator)
            return [int(z*d) for z in x]
    raise AssertionError("no rational point selected")


def optimum(n, op, caps):
    cells = [form(n, ((i,1), (n+j,1), (2*n+op(i,j),-1)))
             for i in range(n) for j in range(n)]
    forbidden = []
    for offset in (0, n, 2*n):
        for i, j in combinations(range(n), 2):
            forbidden.append(form(n, ((offset+i,1), (offset+j,-1))))
            if caps:
                for k in range(n):
                    if k not in (i, j):
                        forbidden.append(form(n, ((offset+i,1), (offset+j,1), (offset+k,-2))))
    best, solution, visited = 0, (), 0

    def dfs(t, hit, basis, blockers):
        nonlocal best, solution, visited
        visited += 1
        if hit+n*n-t <= best:
            return
        if t == n*n:
            best, solution = hit, basis
            return
        row = residue(cells[t], basis)
        if not any(row):
            dfs(t+1, hit+1, basis, blockers)
            return
        pivot = next(j for j, value in enumerate(row) if value)
        extra = ((pivot, row),)
        reduced = [residue(f, extra) if f[pivot] else f for f in blockers]
        if all(any(f) for f in reduced):
            dfs(t+1, hit+1, tuple(sorted(basis+extra)), reduced)
        dfs(t+1, hit, basis, blockers)

    dfs(0, 0, (), forbidden)
    values = witness(solution, forbidden)
    hits = sum(not sum(a*b for a, b in zip(c, values)) for c in cells)
    assert hits == best
    assert all(sum(a*b for a, b in zip(c, values)) for c in forbidden)
    return hits, visited


def hexagon():
    # The six common sectors give the same overlap. Check independent polygon
    # clipping on a rational mesh, then integrate the certified polynomial.
    H = [(1,0),(1,-1),(0,-1),(-1,0),(-1,1),(0,1)]
    def overlap(s,t):
        p = [(Fraction(x),Fraction(y)) for x,y in H]
        for x,y in ((1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)):
            def val(pt):
                return x*(pt[0]+s)+y*(pt[1]+t)-1
            clipped = []
            for a,b in zip(p, p[1:]+p[:1]):
                u,v = val(a),val(b)
                if u<=0:
                    clipped.append(a)
                if (u<0<v) or (v<0<u):
                    clipped.append(tuple((v*ai-u*bi)/(v-u) for ai,bi in zip(a,b)))
            p=clipped
        return abs(sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(p,p[1:]+p[:1])))/2
    for i in range(17):
        for j in range(17-i):
            s,t=Fraction(i,16),Fraction(j,16)
            assert overlap(s,t)==(2-s)*(2-t)-1
    def simplex(i,j):
        return Fraction(factorial(i)*factorial(j),factorial(i+j+2))
    p=6*(3*simplex(0,0)-2*simplex(1,0)-2*simplex(0,1)+simplex(1,1))/9
    assert p==Fraction(7,12)>Fraction(3,4)**2
    print(f"hexagonal no-carry mass={p}, rectangular mass=9/16; 153 independent overlap tests")


def chart_stress():
    # Three independent roles, complete injective charts, exact integer-row replay.
    n, prime, samples = 16, 65537, 512
    rng = Random(14242)
    base = tuple(sum(((i >> t) & 1)*3**t for t in range(4)) for i in range(n))
    shifts = Counter(a+b-c for a in base for b in base for c in base)
    shift = max(shifts, key=shifts.get)
    labels = base, base, tuple(x+shift for x in base)
    rows = [(i,j,k) for i,a in enumerate(labels[0]) for j,b in enumerate(labels[1])
            for k,c in enumerate(labels[2]) if a+b==c]
    entries = []
    for _ in range(samples):
        slope, u, v = (rng.randrange(prime) for _ in range(3))
        maps = []
        for sites, off in zip(labels, (u,v,u+v)):
            bins = {}
            for i, x in enumerate(sites):
                val = (slope*x+off) % prime
                label = ((2*n*val+prime)//(2*prime)) % n
                bins.setdefault(label, []).append(i)
            assignment = {rng.choice(sites_in_bin): label for label, sites_in_bin in bins.items()}
            unused = sorted(set(range(n))-set(assignment.values()))
            rng.shuffle(unused)
            assignment.update(zip(sorted(set(range(n))-assignment.keys()), unused))
            assert sorted(assignment.values())==list(range(n))
            maps.append(assignment)
        entries.append(sum((maps[0][i]+maps[1][j])%n==maps[2][k] for i,j,k in rows))
    assert max(entries)*32>=3*len(rows)
    print(f"three 16-site integer caps: {len(rows)} true rows, {samples} rational chart draws; "
          f"mean retained={Fraction(sum(entries), samples)}, best={max(entries)}; "
          f"independent-permutation mean={Fraction(len(rows),n)}")


if __name__ == "__main__":
    hexagon()
    chart_stress()
    A, B, C = (0,3,4,-1), (0,3,4,1), (0,3,4,7)
    for labels in (A, B, C):
        assert len(set(labels)) == 4
        assert all(2*y != a+b for a,b in combinations(labels,2) for y in labels)
    hits = [(i,j) for i in range(4) for j in range(4) if A[i]+B[j] == C[i^j]]
    assert len(hits)==10
    print(f"Klein cap witness {A}, {B}, {C}; agreeing pairs {hits}")
    for name,n,op in [("C2",2,lambda i,j:(i+j)%2), ("C3",3,lambda i,j:(i+j)%3),
                      ("C4",4,lambda i,j:(i+j)%4), ("C2^2",4,lambda i,j:i^j)]:
        unrestricted, nodes1 = optimum(n,op,False)
        cap, nodes2 = optimum(n,op,True)
        print(f"{name}: unrestricted={unrestricted}/{n*n}, cap={cap}/{n*n}, "
              f"search nodes={nodes1}/{nodes2}")
