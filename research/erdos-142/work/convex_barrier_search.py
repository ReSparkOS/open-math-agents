"""Generate the finite dual and search small cases of the convex-torus barrier."""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path


def doubled_fibres_peel(m, points):
    """Exact feasibility, with arbitrary heights and no restrictions on the set."""
    active = set(points)
    while active:
        blocked = set()
        for x, z in combinations(active, 2):
            for y in active:
                if (x+z-2*y) % m == 0:
                    blocked.add(2*y % m)
        remove = {y for y in active if 2*y % m not in blocked}
        if not remove:
            return False
        active -= remove
    return True


def finite_extremum(m):
    feasible = [0]*(m+1)
    for size in range(m+1):
        for points in combinations(range(m), size):
            feasible[size] += doubled_fibres_peel(m, points)
    return {"modulus": m, "feasible_counts_by_size": feasible,
            "maximum": max(i for i,n in enumerate(feasible) if n)}


def chain_dual(n):
    """x,y,z are vertex indices modulo 2n. Normalize the final RHS to one."""
    triples = [(j-1,j,j+1) for j in range(1,n+1)] + [(n,0,n),(1,n+1,1)]
    weights = [F(1,n)]*n + [F(1,2*n)]*2
    lhs, rhs = [F(0)]*(n+2), F(0)
    for (x,y,z), w in zip(triples,weights):
        assert (x+z-2*y) % (2*n) == 0
        lhs[x] += w
        lhs[z] += w
        lhs[y] -= 2*w
        rhs += w * (x != z)
    assert not any(lhs) and rhs == 1
    return {"half_period": n, "triples": triples, "weights": list(map(str,weights)),
            "normalized_contradiction": str(rhs)}


def triangle_allowed(vertices, q):
    """Does the OPEN triangle on the 1/q grid pack under half-translations?"""
    (x,y),(b,c),(e,f) = vertices
    u,v,w,z = b-x,c-y,e-x,f-y
    det = u*z-v*w
    if det == 0:
        return False
    for h,k in product(range(-1,2), repeat=2):
        if h == k == 0:
            continue
        # Coordinates of (h/2,k/2) in the two edge vectors; denominator 2|det|.
        p, r = q*(z*h-w*k), q*(u*k-v*h)
        if det < 0:
            p,r = -p,-r
        if max(0,p)+max(0,r)<2*abs(det) and max(0,-p)+max(0,-r)<2*abs(det):
            return False
    return True


def triangle_search(q):
    grid = list(product(range(q+1), repeat=2))
    best, count, tested = 0, 0, 0
    for tri in combinations(grid,3):
        tested += 1
        if not triangle_allowed(tri,q):
            continue
        (a,b),(c,d),(e,f) = tri
        det = abs((c-a)*(f-b)-(d-b)*(e-a))
        if det>best:
            best,count=det,0
        if det==best:
            count+=1
    return {"denominator":q, "triples_tested":tested, "largest_area":str(F(best,2*q*q)),
            "maximizers":count}


def certificate():
    vertices = [(1,0),(2,1),(0,2)]
    assert triangle_allowed(vertices,3)
    for d in range(1,9):
        assert sum(F(comb(d,j),factorial(j)*factorial(d-j)) for j in range(d+1)) == F(comb(2*d,d),factorial(d))
    stability=[]
    for d,n,delta in [(2,144,F(1,24)),(3,864,F(1,32))]:
        shifts=[w for w in product((-1,0,1),repeat=d) if any(w)]
        boundary=sum(F(sum(abs(i) for i in w),2) for w in shifts)
        coefficient=len(shifts)*(n+2)-2
        lower=(2*delta-boundary/n)/coefficient
        stability.append({"dimension":d,"chain_length_parameter":n,
                          "excess_floor":str(delta),"holes_coefficient":coefficient,
                          "total_translation_cost":str(boundary),"hole_bound":str(lower),
                          "dual_terms":[{"signed_doubled_shift":w,"weight":"1",
                                         "boundary_rhs":str(-F(sum(abs(i) for i in w),2*n))}
                                        for w in shifts],"occupancy_weight":"1"})
    return {"scope":"fixed-dimensional squared-distance torus construction",
            "finite": [finite_extremum(m) for m in range(4,11)],
            "chain": [chain_dual(n) for n in range(2,9)],
            "quasiconvex_local_dual":{"variables":["a","b","c","A","B"],
                "rows":[[1,-2,1,0,0,1],[-1,0,0,1,0,0],[0,1,-1,0,0,0],[0,1,0,-1,0,0]],
                "weights":[1,1,1,1], "convention":"coefficients dot heights >= last entry; a=A, b=B by doubling"},
            "stability":stability,
            "triangle":{"denominator":3,"vertices":vertices,"area":"1/6","height":"2 * squared_norm"},
            "triangle_search":[triangle_search(q) for q in range(2,9)],
            "cube":{"set":"open half cube","height":"2 * squared_norm","fraction":"1/2^d"},
            "orbit_dual":{"index":"all binary d-vectors", "capacity_per_orbit":1,
                          "dual_weight":"1 on each capacity inequality"}}


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    opt=p.parse_args()
    result=json.dumps(certificate(),indent=2)+"\n"
    if opt.output:
        opt.output.write_text(result,encoding="utf-8")
    else:
        print(result,end="")
