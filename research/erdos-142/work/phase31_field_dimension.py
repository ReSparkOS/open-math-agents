"""Exact finite witnesses and rational constants for the four-probe graph construction."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod


def assert_prime(p):
    assert p >= 3 and all(p % j for j in range(2, isqrt(p) + 1))


def fourth_ceiling(p):
    m = isqrt(isqrt(p))
    return m if m**4 == p else m + 1


def probes(p, x):
    m = fourth_ceiling(p)
    return tuple((x * m**j) % p for j in range(4))


def check_separation(p):
    assert_prime(p)
    m = fourth_ceiling(p)
    assert (m-1)**4 < p <= m**4
    distances = [max(min(a,p-a) for a in probes(p,x)) for x in range(1,p)]
    minimum = min(distances)
    assert 2*m*minimum >= p
    return m, minimum


def block(p):
    # Store coordinates in numerator units 1/p. Use the genuine tile
    # [0,1/2)^2 twice, with height 2(x^2+y^2) on each copy.
    residues = [probes(p,x) for x in range(p)]
    remaining = list(range(p))
    shifts = []
    for j in range(4):
        def survivors(shift):
            return [x for x in remaining if 2*((residues[x][j]+shift) % p) < p]
        shift = max(range(p), key=lambda t: len(survivors(t)))
        shifts.append(shift)
        remaining = survivors(shift)
    lifts = {x: tuple((a+b) % p for a,b in zip(residues[x],shifts)) for x in remaining}
    assert 16*len(lifts) >= p
    return lifts, shifts


def check_window(p):
    lifts, shifts = block(p)
    m = fourth_ceiling(p)
    points = list(product(lifts, repeat=2))
    vectors = {(x,y): lifts[x]+lifts[y] for x,y in points}
    heights = {x: 2*sum(t*t for t in v) for x,v in vectors.items()}
    inverse_two = (p+1)//2
    def middle(x,z):
        return tuple((u+v)*inverse_two % p for u,v in zip(x,z))
    genuine_rows = 0
    for x,z in combinations(points,2):
        y = middle(x,z)
        if y in heights:
            genuine_rows += 1
            assert all(a+c == 2*b for a,b,c in zip(vectors[x],vectors[y],vectors[z]))
            chord = sum((a-c)**2 for a,c in zip(vectors[x],vectors[z]))
            assert heights[x]+heights[z]-2*heights[y] == chord
            assert 4*m*m*chord >= p*p
    bins = defaultdict(set)
    # Summed physical heights are H/p². Physical bin width equals 1/(16 M²).
    for x,h in heights.items():
        bins[(16*m*m*h)//(p*p)].add(x)
    tag, selected = max(bins.items(), key=lambda kv: (len(kv[1]),-kv[0]))
    assert all(middle(x,z) not in selected for x,z in combinations(selected,2))
    assert genuine_rows > 0 and len(selected) >= 2
    return shifts,len(lifts),len(points),genuine_rows,tag,len(selected),len({heights[x] for x in selected})


def check_global_cover(p):
    """Exercise full finite translate-cover-to-palette step on F_p.

    The base cap and palette here are independent of the finite tile tests.
    """
    assert_prime(p)
    places = []
    w = 1
    while 2*(sum(places)+w) < p:
        places.append(w)
        w *= 3
    base = {sum(w*bit for w,bit in zip(places,word)) for word in product((0,1),repeat=len(places))}
    inv = (p+1)//2
    assert all((x+z)*inv % p not in base for x,z in combinations(base,2))
    translates = [{(x+a)%p for x in base} for a in range(p)]
    unassigned = set(range(p))
    colour = {}
    used = []
    while unassigned:
        a = max(range(p),key=lambda a: len(unassigned & translates[a]))
        newly = unassigned & translates[a]
        assert newly
        for x in newly:
            colour[x] = len(used)
        unassigned -= newly
        used.append(a)
    # A dilate and translate of the original cap gives a separate field palette.
    palette = sorted((3*x+7)%p for x in base)
    assert len(used) <= len(palette)
    assert all((x+z)*inv%p not in palette for x,z in combinations(palette,2))
    graph = [palette[colour[x]] for x in range(p)]
    assert len(set(graph)) == len(used)
    assert all((graph[(y-v)%p]+graph[(y+v)%p]-2*graph[y])%p
               for y in range(p) for v in range(1,p))
    return len(base),used,p*(p-1)


def check_crt(inputs, tag_prime, base, palette):
    """Build a mixed-prime graph, reconstruct its integers, and check all pairs."""
    moduli = (*inputs, tag_prime)
    for q in moduli:
        assert_prime(q)
    assert len(set(moduli)) == len(moduli)
    points = set(product(*(range(q) for q in inputs)))
    def midpoint(x,z):
        return tuple((a+b)*((q+1)//2)%q for a,b,q in zip(x,z,inputs))
    assert all(midpoint(x,z) not in base for x,z in combinations(base,2))
    inv2 = (tag_prime+1)//2
    assert all((x+z)*inv2%tag_prime not in palette for x,z in combinations(palette,2))
    translated = [{tuple((u+a)%q for u,a,q in zip(point,shift,inputs)) for point in base}
                  for shift in sorted(points)]
    uncovered = set(points)
    graph = {}
    for label in sorted(palette):
        view = max(translated, key=lambda piece: len(uncovered & piece))
        new = uncovered & view
        assert new
        for point in new:
            graph[point] = label
        uncovered -= new
        if not uncovered:
            break
    assert not uncovered and len(graph) == prod(inputs)
    modulus = prod(moduli)
    weights = [modulus//q * pow(modulus//q, -1, q) for q in moduli]
    integers = set()
    for point,label in graph.items():
        vector = (*point,label)
        integer = sum(x*c for x,c in zip(vector,weights)) % modulus
        assert tuple(integer%q for q in moduli) == vector
        integers.add(integer)
    assert len(integers)*tag_prime == modulus
    assert all((x+z)*((modulus+1)//2)%modulus not in integers for x,z in combinations(integers,2))
    return modulus,len(integers),len(set(graph.values())),len(integers)*(len(integers)-1)//2


def log_bounds(x):
    # atanh series for x >= 1, closed upper bound on its positive tail
    assert x >= 1
    z = (x-1)/(x+1)
    terms = 32
    partial = sum(2*z**(2*j+1)/(2*j+1) for j in range(terms))
    return partial, partial+2*z**(2*terms+1)/((2*terms+1)*(1-z*z))


def exp_bounds(x):
    assert 0 <= x <= 3
    total = term = Q(1)
    terms = 30
    for j in range(1,terms+1):
        term *= x/j
        total += term
    return total,total+(term*x/(terms+1))/(1-x/(terms+2))


def check_constants():
    area = Q(297134891171,10**12)
    ln2_lo,ln2_hi = log_bounds(Q(2))
    h_lo,h_hi = log_bounds(1/area)
    assert Q(14279104522,10**11) < ln2_lo/(4*h_hi)
    assert ln2_hi/(4*h_lo) < Q(14279104523,10**11)
    # A fixed test point upper-bounds the limiting slice-rank minimum.
    t = Q(43,20)
    top = exp_bounds(t/3)[1]
    j_upper = top*(1-1/exp_bounds(t)[1])/t
    rho = Q(841435,10**6)
    # Decreasing left-endpoint Riemann sum for the normalized p-term geometric
    # sum differs from the integral by at most 1/p, before multiplication by top.
    assert j_upper+top/10**7 < rho
    # rho^(201/50)<1/2, hence 1/log2(1/rho)<4.02.
    assert 2**50*rho**201 < 1
    c = Q(2646363597,10**9)
    threshold = lambda x: (1+x)**2-c*c*x
    assert threshold(Q(20856,10**5))>0>threshold(Q(20857,10**5))
    assert (1+Q(1,4))**2 == Q(5,2)**2*Q(1,4)


def main():
    check_constants()
    print("Ridge-area rate: 0.14279104522 < 1/(4 log2(1/areaFloor)) < 0.14279104523")
    print("Slice-rank test at 43/20: J(p) < 0.841435 for p >= 10000000; dimension coefficient < 4.02")
    print("Lower root for integer coefficient 2.646363597: (0.20856,0.20857); lambda=1/4 gives 5/2")
    for p in (3,5,17,31,73,83,251,257,4093,65537):
        m,gap=check_separation(p)
        print(f"F_{p}: checked {p-1} nonzero residues; M={m}; exact minimum max-distance {gap}/{p}")
    for p in (83,257):
        shifts,n,count,rows,tag,cap,levels=check_window(p)
        print(f"F_{p}^2: shifts {shifts}; block {n}; product {count}; {rows} genuine rows; "
              f"cap bin {tag}: {cap} sites and {levels} exact summed heights")
    p=257
    base,used,rows=check_global_cover(p)
    print(f"F_{p} translate-cover model: base/palette size {base}, {len(used)} used shifts {used}; "
          f"all {rows} ordered nonconstant-input rows destroyed")
    ternary = {sum(a*b for a,b in zip((1,3,9,27,81),bits))
               for bits in product((0,1),repeat=5)}
    for inputs,base_points in [((263,),{(x,) for x in ternary}),
                               ((5,7),set(product((0,1),(0,1,3))))]:
        modulus,size,classes,pairs = check_crt(inputs,257,base_points,ternary)
        print(f"CRT inputs {inputs}, output 257: {classes} labels, {size} graph integers in Z/{modulus}; "
              f"exact density 1/257, all {pairs} distinct endpoint pairs checked")


if __name__ == "__main__":
    main()
