"""Four sites per role, both input lists cospherical, all three lists AP-free.

Enumerate occupied subsets of the 4x4 endpoint grid, then strictly increasing
output labels on the induced product order. No input files or dependencies.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def matrix_kernel(rows):
    """Rational nullspace basis, stored as its evaluations at each variable."""
    a = [list(map(Fraction, r)) for r in rows]
    width = len(a[0])
    pivots = []
    for j in range(width):
        i = len(pivots)
        chosen = next((u for u in range(i, len(a)) if a[u][j]), None)
        if chosen is None:
            continue
        a[i], a[chosen] = a[chosen], a[i]
        a[i] = [x/a[i][j] for x in a[i]]
        for u, row in enumerate(a):
            if u != i and row[j]:
                a[u] = [x-row[j]*y for x,y in zip(row, a[i])]
        pivots.append(j)
    free = [j for j in range(width) if j not in pivots]
    evaluations = [[Fraction(j == v) for v in free] for j in range(width)]
    for i, j in enumerate(pivots):
        evaluations[j] = [-a[i][v] for v in free]
    return tuple(map(tuple, evaluations))


def ordered_tables():
    for support in combinations(product(range(4), repeat=2), 10):
        predecessors = [[u for u,(a,b) in enumerate(support[:v]) if a<=i and b<=j]
                        for v,(i,j) in enumerate(support)]
        successors = [[u for u in range(v+1,10) if v in predecessors[u]] for v in range(10)]
        ceiling = [3]*10
        for i in reversed(range(10)):
            if successors[i]:
                ceiling[i] = min(ceiling[j] for j in successors[i])-1
        if min(ceiling)<0:
            continue

        def fill(values):
            v = len(values)
            if v == 10:
                yield tuple((i,j,c) for (i,j),c in zip(support,values))
                return
            floor = 1+max((values[u] for u in predecessors[v]), default=-1)
            for c in range(floor, ceiling[v]+1):
                yield from fill(values+[c])

        yield from fill([])


def diff(x,y):
    return tuple(a-b for a,b in zip(x,y))


def gram_form(u,v):
    # u^T G v in the free coordinates of a symmetric Gram matrix.
    return tuple(a*v[j] if i==j else a*v[j]+u[j]*v[i]
                 for i,a in enumerate(u) for j in range(i,len(u)))


def sphere_obstruction(roles):
    orthogonality = []
    for points in roles[:2]:
        # If q-p = s-r, then p,q,s,r form a parallelogram. Cospherical
        # vertices force (q-p).(r-p)=0, for any radius or center.
        for p,q,r,s in permutations(points):
            if diff(q,p) == diff(s,r):
                orthogonality.append(gram_form(diff(q,p),diff(r,p)))
                break
        else:
            raise AssertionError("missing forced parallelogram")
    kernel = matrix_kernel(orthogonality)
    for points in roles:
        for p,q in combinations(points, 2):
            v = diff(p,q)
            g = gram_form(v,v)
            if all(sum(x*y for x,y in zip(g,col))==0 for col in zip(*kernel)):
                return True
    return False


def classify(table):
    rows = []
    for i,j,k in table:
        row = [0]*12
        row[i],row[4+j],row[8+k] = 1,1,-1
        rows.append(row)
    points = matrix_kernel(rows)
    roles = [points[i:i+4] for i in (0,4,8)]
    # Check in the published per-role order to make diagnostic totals match.
    for role in roles:
        if len(set(role))<4:
            return "coincidence"
        for p,q in combinations(role, 2):
            if any(diff(p,v)==diff(v,q) for v in role):
                return "progression"
    assert sphere_obstruction(roles)
    return "forced zero squared distance"


def orbit_agrees(first, targets):
    # First use the sign convention x+y+(-z)=0. Negation preserves spheres.
    hits = set()
    perms = list(permutations(range(4)))
    for roles in permutations(range(3)):
        for f,g,h in product(perms,repeat=3):
            trial=frozenset((f[v[roles[0]]],g[v[roles[1]]],h[v[roles[2]]]) for v in first)
            if trial in targets:
                hits.add(trial)
    return targets==hits


if __name__ == "__main__":
    counts, surviving = Counter(), []
    for table in ordered_tables():
        status = classify(table)
        counts[status] += 1
        if status == "forced zero squared distance":
            surviving.append(frozenset(table))
    assert counts == {"coincidence":216,"progression":403,"forced zero squared distance":6}
    assert orbit_agrees(surviving[0],set(surviving))
    s = {(0,0),(0,1),(1,0),(1,1)}
    assert sum((x+a,y+b) in s for x,y in s for a,b in s)==9
    print(f"ordered ten-row tables={sum(counts.values())}; {dict(sorted(counts.items()))}")
    print("In each remaining table the two input spheres force distinct sites to have distance zero.")
    print("All six are in one orbit under independent label permutations and role permutations.")
    print("The common square centered at (1/2,1/2) attains nine rows.")
