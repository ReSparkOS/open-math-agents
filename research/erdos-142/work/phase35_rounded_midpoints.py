"""Original cubic row profiles, prime dilations and rounded midpoint lifting. Python stdlib."""
from collections import Counter
from itertools import combinations


def integer_cap(a):
    return all((x + z) % 2 or (x + z) // 2 not in a for x, z in combinations(a, 2))


def cyclic_rows(a, p):
    totals = [0] * p
    for x in a:
        for z in a:
            for y in a:
                totals[(x + z - 2*y) % p] += 1
    return totals


def rounded_rows(a):
    return 2 * sum((x + z) % 2 and (x + z) // 2 in a for x, z in combinations(a, 2))


def lift(a, p):
    lifted = a | {x+p for x in a}
    assert integer_cap(lifted)
    integer_rows = rounded_rows(lifted)
    assert integer_rows >= cyclic_rows(a, p)[1]
    return integer_rows


def check_kernels(a, p, rows):
    n = len(a)
    shapes = {tuple(range(m)) for m in (1, 2, (p+1)//2, p)}
    for freq in range(2, (p+1)//2):
        # Equal-radius two-frequency Bohr window, in the residue-distance convention.
        shapes.add(tuple(x for x in range(p) if
                         max(min(x, -x % p), min(freq*x % p, -freq*x % p)) <= p//3))
    tests = 0
    for shape in shapes:
        m = len(shape)
        variance_total = 0
        for d in range(1, p):
            b = {d*x % p for x in shape}
            step = Counter((x-y) % p for x in b for y in b)
            sites = [sum((x-y) % p in a for y in b) for x in range(p)]
            variance = sum((p*u-n*m)**2 for u in sites)
            dev = max(abs(p*sum(k*rows[(t-s) % p] for s,k in step.items())-m*m*n**3)
                      for t in range(p))
            assert p*dev <= n*variance
            # Conclude an actual increment, keeping the very same window.
            assert dev <= n*n*m*(p*max(sites)-n*m)
            if dev and p*max(sites) < 2*n*m:
                # eta = dev/(m^2 n^3); count above (1+eta/2)*alpha
                high = sum(2*n*n*m*(p*u-n*m) >= dev for u in sites)
                assert 8*high*m*m*n**3 >= p*dev
            variance_total += variance
            tests += 1
        assert variance_total == n*(p-n)*(p-m)*p*m
    return tests


def finite():
    ncaps = nkernels = 0
    for p in (5, 7, 11, 13):
        local_caps = local_kernels = 0
        for mask in range(1 << (p-2)):
            a = {0, 1} | {x for x in range(2,p) if mask >> (x-2) & 1}
            rows = cyclic_rows(a, p)
            if rows[0] != len(a):
                continue
            pair_sums = Counter((x+y) % p for x in a for y in a)
            energy = sum(v*v for v in pair_sums.values())
            assert max(rows)**2 <= len(a)*energy
            lift(a, p)
            local_kernels += check_kernels(a, p, rows)
            local_caps += 1
        ncaps += local_caps
        nkernels += local_kernels
        print("p",p,"normalized cyclic caps",local_caps,"window/dilation checks",local_kernels)
    print("TOTAL",ncaps,"caps,",nkernels,"exact centered profile and variance tests.")
    a = {0,2,3,7,8,10,15,19,21,24,26}
    p = 59
    rows = cyclic_rows(a, p)
    assert rows[0] == len(a) and sum(rows[1:]) == len(a)**3 - len(a)
    peak = max(rows[1:])
    t = next(t for t in range(1,p) if rows[t] == peak)
    transformed = {x*pow(t,-1,p) % p for x in a}
    assert cyclic_rows(transformed,p)[1] == peak
    ordinary = lift(transformed,p)
    print("Integer example: [28] seed size",len(a),"prime",p,"peak nonzero defect",t,
          "ordered rows",peak,"lifted cap size",2*len(a),"ordinary unit-defect rows",ordinary)
    print("Lifted cap",sorted(transformed | {x+p for x in transformed}))


if __name__ == "__main__":
    finite()
