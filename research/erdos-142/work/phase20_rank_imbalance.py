"""Exact finite check of the rank-imbalance obstruction, using integer arithmetic."""
from itertools import combinations
from fractions import Fraction
from bisect import bisect_right


def midpoint_rows(points):
    """Return all increasing physical triples as triples of ranks."""
    rank = {x: i for i, x in enumerate(points)}
    return [(i, j, rank[2*y-x]) for (i,x),(j,y) in combinations(enumerate(points), 2)
            if 2*y-x in rank]


def least_cap(m):
    """Translation and minimality force both interval endpoints into a shortest cap."""
    for diameter in range(m-1, 30):
        for inner in combinations(range(1, diameter), m-2):
            p = (0, *inner, diameter)
            if not midpoint_rows(p):
                return p
    raise ValueError("Search limit too small")


def max_rank_sieve(n, h):
    """Depth-first enumeration with the final possible cardinality as an upper bound."""
    best, ranks, points = [], {}, []

    def search(x):
        nonlocal best
        if len(points)+n-x <= len(best):
            return
        if x == n:
            best = list(points)
            return
        k = len(points)
        if all(abs(i+k-2*j)>h for j, y in enumerate(points)
               if (i := ranks.get(2*y-x)) is not None):
            ranks[x] = k
            points.append(x)
            search(x+1)
            points.pop()
            del ranks[x]
        search(x+1)

    search(0)
    assert all(abs(i+k-2*j)>h for i,j,k in midpoint_rows(best))
    return len(best)


def verify_blocks():
    # A tiny substitute for the infinite high word with a genuine physical AP.
    coarse = (0, 1, 3, 6)
    assert midpoint_rows(coarse)==[(0, 2, 3)]
    for m in range(3, 9):
        letters = least_cap(m)
        k = 1+letters[-1]
        base = 2*k-1
        points = [base*s+p for s in coarse for p in letters]
        rows = midpoint_rows(points)
        assert rows == [(r, 2*m+r, 3*m+r) for r in range(m)]
        assert {abs(i+d-2*j) for i,j,d in rows}=={m}
        print(f"m={m}, K(m)={k}, genuine APs={len(rows)}, least absolute rank imbalance={m}")


def verify_energy(n=8):
    """Check the truncated two-sided energy and the imbalance at each true row."""
    for mask in range(1, 1 << n):
        points = [x for x in range(n) if mask & (1 << x)]
        prefix = lambda x: bisect_right(points, x)
        energy = Fraction(0)
        for d in range(1, 2*n+1):
            second = lambda x: prefix(x+d)+prefix(x-d)-2*prefix(x)
            energy += Fraction(sum(second(x)**2 for x in range(-d, n+d)), d**3)
        assert energy <= 12*len(points)
        for i,j,k in midpoint_rows(points):
            d = points[k]-points[j]
            assert prefix(points[j]+d)+prefix(points[j]-d)-2*prefix(points[j]) == i+k-2*j
    print(f"Truncated scale energy verified on all {2**n-1} nonempty subsets at side {n}")


if __name__ == "__main__":
    verify_blocks()
    verify_energy()
    for n in (12, 18, 24):
        print(f"N={n}, maxima for H=0,1,2,N: "
              f"{[max_rank_sieve(n,h) for h in (0,1,2,n)]}")
