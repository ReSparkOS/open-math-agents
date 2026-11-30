"""Independent exact check of a JSON certificate from ridge_finite_support.py.

The main checker uses only the Python standard library. The optional extra
SMT test uses z3-solver. Neither check uses the generator's node types,
interpolation schedule, or anchor tree.
"""
import argparse
from bisect import bisect_left
from collections import deque
from fractions import Fraction as F
import gzip
import json
from pathlib import Path


def exclude_cap(n, pts, rows, q, unit_gap):
    # Y_i = scale*(height_i - height_0), with scale 8 (chord) or 2 (unit).
    # An entry (u,strict) certifies Y_i <= u, strictly if indicated.
    buckets = [-1,0] + [(1 << k)-1 for k in range(1,n+1)]
    incident = [[] for _ in pts]
    constraints = []
    for a,m,b in rows:
        if unit_gap:
            payment, denom = 2*int(a != b), 1
        else:
            payment = 8*sum((x-y)**2 for x,y in zip(pts[a],pts[b]))
            denom = q*q
        i = len(constraints)
        constraints.append((a,m,b,payment,denom))
        for endpoint in {a,b}:
            incident[endpoint].append(i)

    def propagate(bounds, initial):
        queue = deque(initial)
        pending = set(initial)
        while queue:
            i = queue.popleft()
            pending.remove(i)
            a,m,b,payment,denom = constraints[i]
            if bounds[a] is None or bounds[b] is None:
                continue
            ua,sa = bounds[a]
            ub,sb = bounds[b]
            num = (ua+ub)*denom-payment
            div = 2*denom
            upper = buckets[bisect_left(buckets,-((-num)//div))]
            strict = sa or sb or num < upper*div
            old = bounds[m]
            if old is not None and (old[0] < upper or (old[0] == upper and (old[1] or not strict))):
                continue
            bounds[m] = upper,strict
            if m == 0 and (upper < 0 or (upper == 0 and strict)):
                return True
            for j in incident[m]:
                if j not in pending:
                    queue.append(j)
                    pending.add(j)
        return False

    bounds = [None]*len(pts)
    bounds[0] = (0,False)
    assert not propagate(bounds, incident[0])
    # Some height is nonnegative and Y_i <= -1, hence scale*height_0 >= 1.
    assert any(entry and entry[0] <= -1 for entry in bounds)
    # Assuming scale*cap < 2^n gives the following strict universal bound.
    bounds = [entry if entry is not None else (buckets[-1],True) for entry in bounds]
    if not propagate(bounds, range(len(rows))):
        raise ValueError("raw rows did not contradict the proposed cap")


def in_zero_ridge(x, y):
    L, H, delta = F(11,19), F(7,19), F(149981,1900000)
    h, start = 3*L-F(3,2), L-F(1,2)-delta
    if not (0 < x < 1 and 0 < y < 1):
        return False
    level = x+y
    if level < (3-L)/2:
        if x > F(1,2) and L < level < L+F(1,2) and delta < x-F(1,2)+level-L:
            return True
        if x > F(1,2) and y < F(1,2) and level > L+F(1,2):
            return True
        if x < F(1,2) < y and level > L+F(1,2) and 2*x+y > F(3,2):
            return True
    for i,j in ((1,0),(0,1),(0,0)):
        bx,by = 2*x-i,2*y-j
        a,n = 1-bx,bx+by-(2-L)
        if not (0 < bx < 1 and 0 < by < 1 and 0 < n < H and a < F(1,2)
                and (n < h or n-h+start < a)):
            continue
        roof = min(L-a/2,H,max(h,h+a/2-start))
        if i+j or roof*(L-a) < n*(L-a/2):
            return True
    return False


def check_dual(data):
    q,n,points,rows = (data[key] for key in ("modulus","steps","points","rows"))
    load = [F(0)]*len(points)
    physical = unit = F(0)
    for i,top,bottom in data["dual"]:
        weight = F(int(top),int(bottom))
        assert weight > 0 and 0 <= i < len(rows)
        a,m,b = rows[i]
        load[a] += weight
        load[b] += weight
        load[m] -= 2*weight
        physical += weight*sum((x-y)**2 for x,y in zip(points[a],points[b]))/(q*q)
        unit += weight*(a != b)
    positive = sum(v for v in load if v > 0)
    assert sum(load) == 0 and positive > 0
    target = F(*map(int,data["amplification"]))
    assert target >= F(20,7)**n
    assert 8*physical >= target*positive and 2*unit >= target*positive
    print(f"PASS: {len(data['dual'])} positive rational weights, "
          f"physical cap >= {int(physical/positive)}, unit-gap cap >= {int(unit/positive)}.")


def verify(data, solve, replay):
    if not __debug__:
        raise RuntimeError("Run Python without -O so that certificate checks are active.")
    q, n = data["modulus"], data["steps"]
    pts, rows = data["points"], data["rows"]
    assert n >= 1 and q > 1 and q & (q-1) == 0
    assert len(set(map(tuple,pts))) == len(pts)
    assert all(in_zero_ridge(F(x,q),F(y,q)) for x,y in pts)
    if solve:
        import z3
        solver = z3.SolverFor("QF_LRA")
        values = [z3.Real(f"x{i}") for i in range(len(pts))]
        # Variables represent q^2 times the ordinary physical height.
        # The maximum cap condition is strict. The conclusion includes equality.
        solver.add(*[z3.And(w >= 0, 8*w < (1 << n)*q*q) for w in values])
    for a,m,b in rows:
        assert all(0 <= i < len(pts) for i in (a,m,b))
        assert all((u+v-2*w)%q == 0 for u,w,v in zip(pts[a],pts[m],pts[b]))
        if solve:
            dist2 = sum((u-v)**2 for u,v in zip(pts[a],pts[b]))
            solver.add(values[a]+values[b]-2*values[m] >= dist2)
    if replay:
        check_dual(data)
        for unit in (False,True):
            exclude_cap(n, pts, rows, q, unit)
        print(f"PASS: independent bound propagation verifies the weaker 2^{n} amplification.")
    if solve:
        answer = solver.check()
        if answer != z3.unsat:
            raise ValueError(("cap exclusion failed",str(answer)))
    print(f"PASS: {len(pts)} exact memberships, {len(rows)} modular rows"
          + (f", cap below 2^{n}/8 is UNSAT." if solve else "."))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--geometry-only", action="store_true")
    parser.add_argument("--smt", action="store_true", help="also use a general exact linear solver")
    args = parser.parse_args()
    load = gzip.open if args.certificate.suffix == ".gz" else open
    with load(args.certificate,"rt",encoding="utf-8") as stream:
        verify(json.load(stream), args.smt, not args.geometry_only)
