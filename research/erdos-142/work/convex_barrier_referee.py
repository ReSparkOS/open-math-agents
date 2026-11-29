"""Independent verifier: rational LP witnesses/duals and planar separating axes.

Usage: python convex_barrier_referee.py [path/to/convex-barrier-certificate.json]
Requires NumPy and SciPy; exact Fraction arithmetic verifies every solver answer.
"""
import json
import sys
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


def midpoint_rows(m, points):
    index = {p:i for i,p in enumerate(points)}
    rows = []
    for y in points:
        for d in range(1, m//2+1):
            x,z = (y-d) % m, (y+d) % m
            if x not in index or z not in index:
                continue
            row = [0]*len(points)
            row[index[x]] += 1
            row[index[z]] += 1
            row[index[y]] -= 2
            rows.append((row, int(x != z)))
    return rows


def exact_status(m, points):
    rows = midpoint_rows(m, points)
    if not rows:
        return True
    A = np.asarray([r for r,b in rows], dtype=float)
    b = np.asarray([b for r,b in rows], dtype=float)
    test = linprog(np.zeros(len(points)), A_ub=-A, b_ub=-b, bounds=(None,None))
    if test.success:
        h = [F(float(v)).limit_denominator(100000) for v in test.x]
        assert all(sum(a*v for a,v in zip(row,h)) >= rhs for row,rhs in rows)
        return True
    assert test.status == 2
    dual = linprog(np.zeros(len(rows)), A_eq=np.vstack([A.T,b]),
                   b_eq=np.r_[np.zeros(len(points)),1], bounds=(0,None))
    assert dual.success
    weights = [F(float(v)).limit_denominator(100000) for v in dual.x]
    assert min(weights) >= 0
    assert all(sum(w*row[j] for w,(row,_) in zip(weights,rows))==0
               for j in range(len(points)))
    assert sum(w*rhs for w,(_,rhs) in zip(weights,rows))==1
    return False


def plane_packs(tri, q):
    # Test disjoint interiors of a triangle and each lattice translate via
    # separating axes. Normal vectors of its three sides suffice for both.
    axes = [(b[1]-a[1],a[0]-b[0]) for a,b in zip(tri,tri[1:]+tri[:1])]
    widths = []
    for u,v in axes:
        projections = [u*x+v*y for x,y in tri]
        widths.append(max(projections)-min(projections))
    # Translations are in half-units, while the vertex scale here is q.
    return all(any(q*abs(u*i+v*j) >= 2*width for (u,v),width in zip(axes,widths))
               for i,j in [(0,1),(1,0),(1,-1),(1,1)])


def area2(tri):
    return abs(sum(x*v-y*u for (x,y),(u,v) in zip(tri,tri[1:]+tri[:1])))


def verify_chain(case):
    n = case["half_period"]
    total = [F(0)]*(n+2)
    rhs = F(0)
    assert len(case["triples"]) == len(case["weights"])
    for (x,y,z),weight in zip(case["triples"],case["weights"]):
        w = F(weight)
        assert w>=0 and all(0<=j<=n+1 for j in (x,y,z))
        assert (2*y-x-z) % (2*n) == 0
        for i in range(n+2):
            total[i] += w*((i==x)+(i==z)-2*(i==y))
        rhs += w*int(x!=z)
    assert all(v==0 for v in total) and rhs==F(case["normalized_contradiction"])==1


def check_constructions(data):
    tri=data["triangle"]
    pts=tri["vertices"]
    assert plane_packs(pts,tri["denominator"])
    assert F(area2(pts),2*tri["denominator"]**2)==F(tri["area"])==F(1,6)
    for row in data["triangle_search"]:
        q=row["denominator"]
        candidates=list(product(range(q+1),repeat=2))
        best=count=0
        for p in combinations(candidates,3):
            area=area2(p)
            if area < best or area==0 or not plane_packs(p,q):
                continue
            if area>best:
                best,count=area,0
            count+=1
        assert F(best,2*q*q)==F(row["largest_area"]) and count==row["maximizers"]
        assert row["triples_tested"]==comb(len(candidates),3)
    # The rational extremizer's boundary really can carry half-lattice contacts.
    assert not plane_packs([(0,0),(3,0),(0,3)],3)
    for d in range(1,9):
        orbit=list(product((0,1),repeat=d))
        feasible=[()] + [(p,) for p in orbit]
        assert max(map(len,feasible)) == data["orbit_dual"]["capacity_per_orbit"] == 1
        assert F(1,len(orbit))**2 < F(7,24)**d
    cube=F(1,2)
    assert cube**2 == F(1,4) and cube**3 == F(1,8) and 4 > F(24,7)
    for row in data["stability"]:
        d=row["dimension"]
        n=row["chain_length_parameter"]
        delta=F(row["excess_floor"])
        B=d*3**(d-1)
        W=3**d-1
        assert (cube**d + delta)**2 <= F(7,24)**d
        assert row["holes_coefficient"]==W*(n+2)-2
        assert F(row["total_translation_cost"])==B
        assert (W*(n+2)-2)*F(row["hole_bound"])+F(B,n)==2*delta
        assert F(row["hole_bound"]) == {2:F(1,27984),3:F(1,720448)}[d]
        # Reconstruct the global dual from the incidence of every pair of
        # distinct lifts, without assuming the formula for the shift counts.
        lifts=list(product((0,1),repeat=d))
        shift=lambda a,b: tuple(j-i for i,j in zip(a,b))
        directions={shift(a,b) for a in lifts for b in lifts if a!=b}
        occ=F(row["occupancy_weight"])
        coefficients={w:occ for w in directions}
        theta,holes,rhs=-2*occ,-2*occ,-2*occ*cube**d
        for term in row["dual_terms"]:
            w=tuple(term["signed_doubled_shift"])
            weight=F(term["weight"])
            assert weight>=0 and w in directions
            bound=-F(sum(abs(i) for i in w),2*n)
            assert bound==F(term["boundary_rhs"])
            coefficients[w]-=weight
            holes+=weight*(n+2)
            rhs+=weight*bound
        assert not any(coefficients.values()) and theta==-2
        assert holes==W*(n+2)-2 and rhs==-2*cube**d-F(B,n)
        for k in range(len(lifts)+1):
            for occupied in combinations(lifts,k):
                ordered_pairs=[shift(a,b) for a in occupied for b in occupied if a!=b]
                assert set(ordered_pairs)<=directions
                assert len(ordered_pairs)==k*(k-1) and len(ordered_pairs)>=2*(k-1)
    # Examples outside two hypotheses. Both use representative, not circular,
    # distances and include triples with coincident endpoints.
    m=48
    sets=[{j:2*(j % (m//2))**2 for j in range(m) if 0<j % (m//2)<m//8},
          {j:2*(j-m//4)**2 for j in range(m//2+1)}]
    for heights in sets:
        assert any((j+m//2)%m in heights for j in heights)
        for x,y,z in product(heights, repeat=3):
            if (x+z-2*y)%m==0:
                assert heights[x]+heights[z]-2*heights[y]>=(x-z)**2


def main():
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("convex-barrier-certificate.json")
    data=json.loads(path.read_text(encoding="utf-8"))
    assert [r["modulus"] for r in data["finite"]]==list(range(4,11))
    assert [r["half_period"] for r in data["chain"]]==list(range(2,9))
    assert [r["denominator"] for r in data["triangle_search"]]==list(range(2,9))
    assert [r["dimension"] for r in data["stability"]]==[2,3]
    for case in data["chain"]:
        verify_chain(case)
    local=data["quasiconvex_local_dual"]
    rows=local["rows"]
    assert rows==[[1,-2,1,0,0,1],[-1,0,0,1,0,0],[0,1,-1,0,0,0],[0,1,0,-1,0,0]]
    assert all(w>=0 for w in local["weights"])
    assert [sum(w*v for w,v in zip(local["weights"],col)) for col in zip(*rows)]==[0,0,0,0,0,1]
    for item in data["finite"]:
        m=item["modulus"]
        counts=[sum(exact_status(m,s) for s in combinations(range(m),k)) for k in range(m+1)]
        assert counts==item["feasible_counts_by_size"]
        assert max(i for i,v in enumerate(counts) if v)==item["maximum"]
    check_constructions(data)
    print("PASS: every subset LP checked by rational primal or dual witnesses; "
          "all finite chains, planar enumerations, extremizer and orbit weights agree.")


if __name__=="__main__":
    main()
