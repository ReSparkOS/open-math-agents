"""Exact four-site and full quadratic-Gram checks for the F3^n cap comparator."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import prod
from sys import argv


def verify(n):
    pts = list(product(range(3),repeat=n))
    m = len(pts)
    ids = {x:i for i,x in enumerate(pts)}
    pairs = list(combinations(range(m),2))
    midpoint = {(i,j):ids[tuple((-a-b)%3 for a,b in zip(pts[i],pts[j]))] for i,j in pairs}
    def direction(i,j):
        delta = tuple((x-y)%3 for x,y in zip(pts[i],pts[j]))
        return min(delta,tuple(-t%3 for t in delta))
    dirs = {e:direction(*e) for e in pairs}
    lines = {e:tuple(sorted((*e,midpoint[e]))) for e in pairs}
    profiles = [tuple((-1,2,2)[(sum(x*y for x,y in zip(pt,a))+b)%3] for pt in pts)
                for a in pts for b in range(3)]

    @lru_cache(None)
    def shape(S):
        if any(k==midpoint[i,j] for i,j,k in combinations(S,3)):
            return 'line'
        if len(S) == 4:
            i,j,k,l = S
            if any(midpoint[e] == midpoint[f] for e,f in
                   (((i,j),(k,l)),((i,k),(j,l)),((i,l),(j,k)))):
                return 'plane'
        return 'regular'

    @lru_cache(None)
    def y162(S):
        kind = shape(S)
        if kind == 'line':
            return 0
        if kind == 'plane':
            return 3
        return 162//3**len(S)

    # Verify both the original signed-profile moments and every four-site
    # probability for the modified 1/3 witness. The latter allows a different
    # coefficient on a legal parallelogram.
    representatives = {}
    for k in range(min(m,4)+1):
        for S in combinations(range(m),k):
            kind = shape(S)
            representatives.setdefault((k,kind),S)
            avg2 = sum(prod(F[x] for x in S) for F in profiles) + len(profiles)
            assert avg2 == 2*len(profiles)*{'line':0,'plane':2,'regular':1}[kind]
    for S in representatives.values():
        atoms = []
        for bits in product((0,1),repeat=len(S)):
            yes = tuple(i for i,b in zip(S,bits) if b)
            no = tuple(i for i,b in zip(S,bits) if not b)
            atoms.append(sum((-1)**k*y162(tuple(sorted(yes+extra)))
                             for k in range(len(no)+1) for extra in combinations(no,k)))
        assert min(atoms)>=0 and sum(atoms)==162

    basis = [(), *[(i,) for i in range(m)], *pairs]
    @lru_cache(None)
    def direct(indices):
        # 162 L(product of (3X_i-1)); repeated indices use Boolean reduction.
        return sum(3**k*(-1)**(len(indices)-k)*y162(tuple(sorted(set(s))))
                   for k in range(len(indices)+1) for s in combinations(indices,k))

    def factors(e,f):
        # Coefficient of the Gram entry for product of centered indicators
        # after multiplying the analytic sum-of-squares identity by 162.
        if len(e)>len(f):
            return factors(f,e)
        if not e:
            return 162 if not f else 0
        if len(e) == len(f) == 1:
            return 36*int(e==f)
        if len(e)==1:
            return -6*int(e[0]==midpoint[f])
        return int(midpoint[e]==midpoint[f])+int(dirs[e]==dirs[f])+9*int(e==f)-3*int(lines[e]==lines[f])

    for e,f in combinations_with_replacement(basis,2):
        idx = tuple(sorted(e+f))
        assert direct(idx) == 3**len(idx)*factors(e,f), (e,f)
    print(f'n={n}, sites={m}, Gram rows={len(basis)}, '
          f'exact entries={len(basis)*(len(basis)+1)//2}, '
          f'supports directly averaged={y_count(n)}, local shapes={len(representatives)}')


def y_count(n):
    from math import comb
    return sum(comb(3**n,k) for k in range(min(4,3**n)+1))


if __name__ == '__main__':
    for dimension in map(int,argv[1:] or (1,2,3)):
        verify(dimension)
