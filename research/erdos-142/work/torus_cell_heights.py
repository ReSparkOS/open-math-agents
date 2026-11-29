"""Search exact candidate cells for the torus building-block inequality.

Choose open squares in a modulus-m grid, optionally inset by a rational
margin. The height equals twice squared Euclidean norm plus an affine
function on each square. Once an integer wrap vector is fixed, the desired
quadratic inequality is affine in the two endpoints. Its values at vertices
give a finite linear feasibility problem. A rational witness can be checked
against all these inequalities without trusting a numerical solver.
"""
import argparse
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product

import numpy as np
from scipy.optimize import linprog
from torus_polygons import rect, cut


@lru_cache(None)
def coordinate(m, i, j, k, inset):
    vertices = []
    for wrap in (-1,0,1):
        r = 2*j+wrap*m-i-k
        poly = cut(rect(inset,1-inset,inset,1-inset),
                   [(1,1,r+2*inset),(-1,-1,-r-2+2*inset)])
        if poly:
            vertices.extend((u,(u+w-r)/2,w,wrap) for u,w in poly)
    return vertices


@lru_cache(maxsize=18000)
def local_rows(m, i, j, k, inset):
    rows = []
    for v,w in product(coordinate(m,i[0],j[0],k[0],inset),
                       coordinate(m,i[1],j[1],k[1],inset)):
        u = (v[0],w[0])
        y = (v[1],w[1])
        z = (v[2],w[2])
        shifts = (v[3],w[3])
        rhs = sum(4*m*h*(base+a)+m*m*h*h for base,a,h in zip(j,y,shifts))
        # 2 g_j(y) - g_i(u) - g_k(z) <= rhs
        coeffs = ((-1,-u[0],-u[1]),(2,2*y[0],2*y[1]),(-1,-z[0],-z[1]))
        # Scale to integers for exact certificate verification and compact caching.
        denom = 2*inset.denominator
        entries = tuple(int(a*denom) for block in coeffs for a in block)
        assert all(Q(b,denom) == a for b,a in zip(entries,sum(coeffs,())))
        rhs_int = int(rhs*denom)
        assert Q(rhs_int,denom) == rhs
        rows.append((entries, rhs_int))
    return rows


def system(m, cells, inset):
    n = len(cells)
    rows = []
    for i,k in combinations_with_replacement(range(n),2):
        for j in range(n):
            for entries,rhs in local_rows(m,cells[i],cells[j],cells[k],inset):
                row = [0]*(3*n)
                for t,idx in enumerate((i,j,k)):
                    for axis in range(3):
                        row[3*idx+axis] += entries[3*t+axis]
                if any(row) or rhs < 0:
                    rows.append(tuple(row+[rhs]))
    return np.array(list(set(rows)),dtype=np.int64).reshape(-1,3*n+1)


def feasible(m,cells,inset):
    matrix = system(m,cells,inset)
    n = 3*len(cells)
    res = linprog(np.zeros(n), A_ub=matrix[:,:-1],b_ub=matrix[:,-1],
                  bounds=[(None,None)]*n,method="highs")
    if not res.success:
        if res.status != 2:
            return exact_feasible(matrix)
        return None
    candidate = [Q(float(t)).limit_denominator(1000000) for t in res.x]
    assert all(sum(int(a)*b for a,b in zip(r,candidate)) <= int(r[-1]) for r in matrix)
    return candidate


def exact_feasible(matrix):
    import z3
    x = [z3.Real("c"+str(i)) for i in range(matrix.shape[1]-1)]
    solver = z3.SolverFor("QF_LRA")
    for row in matrix:
        solver.add(sum(int(a)*v for a,v in zip(row,x) if a) <= int(row[-1]))
    status = solver.check()
    if status == z3.unsat:
        return None
    assert status == z3.sat
    model = solver.model()
    candidate = []
    for v in x:
        t = model.eval(v, model_completion=True)
        candidate.append(Q(t.numerator_as_long(),t.denominator_as_long()))
    assert all(sum(int(a)*b for a,b in zip(r,candidate)) <= int(r[-1]) for r in matrix)
    return candidate


def motions(m, cells):
    for sx,sy,swap in product((-1,1),(-1,1), (False,True)):
        for a,b in product(range(m),repeat=2):
            pairs = ((y,x) if swap else (x,y) for x,y in cells)
            yield tuple(sorted(((sx*x+a)%m,(sy*y+b)%m) for x,y in pairs))


def search(m,k,inset):
    universe = list(product(range(m),repeat=2))
    seen = set()
    tested = 0
    for cells in combinations(universe,k):
        if cells in seen:
            continue
        seen.update(motions(m,cells))
        # The reflection argument bounds every axis-parallel circle by half.
        if any(sum(x[a]==i for x in cells)*(1-2*inset)>Q(m,2)
               for a in range(2) for i in range(m)):
            continue
        result = feasible(m,cells,inset)
        tested += 1
        if result is not None:
            print("verified",m,k,inset,cells,[str(x) for x in result],flush=True)
            return
    print("No certificate among",tested,"canonical representatives, m =",m,"k =",k,flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("m",type=int)
    p.add_argument("k",type=int)
    p.add_argument("--inset",type=Q,default=Q(1,1000))
    args = p.parse_args()
    search(args.m,args.k,args.inset)
