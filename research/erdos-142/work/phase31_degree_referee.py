"""Finite graph-row referee, using Python's standard library.

Run without arguments for the examples. For a supplied ternary polynomial:
  python phase31_degree_referee.py --prime 257 --point 1 2 3 --terms "[[1,2,0,0],[1,0,2,0],[1,0,0,2]]"
Each term is [coefficient, x_exponent, y_exponent, z_exponent].
"""
import argparse
import json
from math import isqrt


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def next_prime(n):
    while not prime(n):
        n += 1
    return n


def evaluate(poly, x, p):
    return sum(c * pow(x[0], i, p) * pow(x[1], j, p) * pow(x[2], k, p)
               for c, i, j, k in poly) % p


def derivative(poly, axis):
    result = []
    for coeff, *exps in poly:
        power = exps[axis]
        if power:
            exps[axis] -= 1
            result.append((coeff * power, *exps))
    return result


def polar(H, u, v, p):
    return sum(u[i] * H[i][j] * v[j] for i in range(3) for j in range(3)) % p


def kernel(H, p):
    a = [row[:] for row in H]
    pivots = []
    for c in range(3):
        r = len(pivots)
        j = next((j for j in range(r, 3) if a[j][c]), None)
        if j is None:
            continue
        a[r], a[j] = a[j], a[r]
        inv = pow(a[r][c], -1, p)
        a[r] = [v*inv % p for v in a[r]]
        for j in range(3):
            if j != r:
                factor = a[j][c]
                a[j] = [(v-factor*w) % p for v,w in zip(a[j], a[r])]
        pivots.append(c)
    basis = []
    for c in range(3):
        if c not in pivots:
            v = [int(i == c) for i in range(3)]
            for r, j in enumerate(pivots):
                v[j] = -a[r][c] % p
            basis.append(tuple(v))
    return basis


def zeros_quadratic(a, b, c, roots, p):
    if a == 0:
        if b:
            return [-c * pow(b, -1, p) % p]
        return [0] if c == 0 else []
    delta = (b*b - 4*a*c) % p
    if delta not in roots:
        return []
    return [(-b + roots[delta]) * pow(2*a, -1, p) % p]


def isotropic(H, p):
    roots = {x*x % p: x for x in range((p+1)//2)}
    for x in (0, 1):
        for y in ([1] if x == 0 else range(p)):
            b = (2*H[0][2]*x + 2*H[1][2]*y) % p
            c = (H[0][0]*x*x + 2*H[0][1]*x*y + H[1][1]*y*y) % p
            for z in zeros_quadratic(H[2][2], b, c, roots, p):
                return x, y, z
    if H[2][2] == 0:
        return 0, 0, 1
    raise AssertionError("nonsingular ternary form had no isotropic point")


def composed(poly, x, u, w, p):
    """Coefficients of f(x+s(u+tw)), keyed by the exponents of s and t."""
    out = {}
    for coeff, *exps in poly:
        values = {(0, 0): coeff}
        for k, e in enumerate(exps):
            for _ in range(e):
                nxt = {}
                for (i,j), c in values.items():
                    for key, v in (((i,j), x[k]), ((i+1,j), u[k]), ((i+1,j+1), w[k])):
                        nxt[key] = (nxt.get(key, 0) + c*v) % p
                values = nxt
        for key, c in values.items():
            out[key] = (out.get(key, 0) + c) % p
    return {k:v for k,v in out.items() if v}


def row(poly, x, d, p):
    graph = []
    for s in (-1, 0, 1):
        site = tuple((a+s*b) % p for a,b in zip(x,d))
        graph.append((*site, evaluate(poly, site, p)))
    assert len(set(graph)) == 3
    assert all((a+c-2*b) % p == 0 for a,b,c in zip(*graph))
    return graph


def regular_row(poly, x, H, p):
    u = isotropic(H, p)
    assert any(u) and polar(H, u, u, p) == 0
    eye = ((1,0,0), (0,1,0), (0,0,1))
    e = next(e for e in eye if polar(H, u, e, p))
    w = tuple(z*pow(polar(H,u,e,p), -1,p) % p for z in e)
    assert polar(H,u,w,p) == 1
    coeffs = {(i-2,j):2*c % p for (i,j),c in composed(poly,x,u,w,p).items()
              if i >= 2 and i % 2 == 0}
    assert coeffs.get((0,0),0) == 0 and coeffs.get((0,1),0) == 2
    degree_t = max(j for i,j in coeffs)
    tested = 0
    for s in range(1,p):
        coeff_t = [0] * (degree_t+1)
        for (i,j),c in coeffs.items():
            coeff_t[j] = (coeff_t[j] + pow(s,i,p)*c) % p
        for t in range(p):
            tested += 1
            val = 0
            for c in reversed(coeff_t):
                val = (val*t+c) % p
            if val == 0:
                d = tuple(s*(a+t*b) % p for a,b in zip(u,w))
                return u,w,s,t,tested,row(poly,x,d,p)
    raise ValueError("this normalized plane had no nonzero row")


def audit(name, poly, x, p, expected_rank=None):
    assert prime(p) and p > 2 and len(x) == 3
    assert poly and all(len(term)==4 and min(term[1:])>=0 for term in poly)
    grad = [derivative(poly,i) for i in range(3)]
    H = [[evaluate(derivative(g,j),x,p) for j in range(3)] for g in grad]
    basis = kernel(H,p)
    rank = 3-len(basis)
    assert expected_rank is None or rank == expected_rank
    print(name,"prime",p,"point",x,"rank",rank)
    if rank == 3:
        u,w,s,t,seen,points = regular_row(poly,x,H,p)
        print("  u",u,"w",w,"polar=1; s,t",s,t,"plane points tested",seen)
    else:
        zero = (0,0,0)
        for u in basis:
            restriction = composed(poly,x,u,zero,p)
            affine = all(i<=1 for i,j in restriction)
            constant_grad = all(all(i==0 for i,j in composed(g,x,u,zero,p)) for g in grad)
            if affine and constant_grad:
                break
        else:
            raise ValueError("none of this kernel basis yields an affine constant-gradient line here")
        print("  kernel basis",basis,"affine line direction",u,"constant gradient on the full line")
        points = row(poly,x,u,p)
    print("  original graph row",*points)


def examples():
    cases = [
        ("quadratic", [(2,2,0,0),(3,0,2,0),(5,0,0,2),(7,1,1,0)], (1,2,4), 3),
        ("degree-five mixed", [(1,5,0,0),(2,1,2,2),(5,0,0,4),(3,1,1,0),
                               (1,0,2,0),(2,0,0,2)], (2,1,3), 3),
        ("degree-eight mixed", [(3,3,2,3),(7,5,1,0),(3,0,1,4),(2,2,1,0),
                                (4,0,2,0),(7,0,0,2)], (1,1,2), 3),
        # The kernel on x!=0 of x^2 y+x^3 z+x^2 varies with x.
        ("variable kernel x=1", [(1,2,1,0),(1,3,0,1),(1,2,0,0)], (1,1,3), 2),
        ("variable kernel x=2", [(1,2,1,0),(1,3,0,1),(1,2,0,0)], (2,1,3), 2),
        ("rank drops at x=0", [(1,2,1,0),(1,3,0,1),(1,2,0,0)], (0,1,3), 1),
        ("rank one", [(1,6,0,0),(2,1,0,0),(3,0,1,0),(5,0,0,1)], (1,2,3), 1),
        ("affine", [(2,1,0,0),(3,0,1,0),(5,0,0,1)], (2,3,4), 0)]
    for name, poly, x, rank in cases:
        degree = max(sum(term[1:]) for term in poly)
        M = 2*degree
        p = next_prime(M**4 + 1)
        print("degree",degree,"generous plane-degree bound M",M,"M^4",M**4)
        audit(name,poly,x,p,rank)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--prime",type=int)
    cli.add_argument("--point",type=int,nargs=3)
    cli.add_argument("--terms",type=json.loads)
    args = cli.parse_args()
    if args.prime is None and args.point is None and args.terms is None:
        examples()
    elif None in (args.prime,args.point,args.terms):
        cli.error("supply --prime, --point and --terms together")
    else:
        audit("supplied",args.terms,tuple(args.point),args.prime)
