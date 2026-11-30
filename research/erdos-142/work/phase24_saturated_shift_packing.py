"""Integer-only referee of the global packing and stability of saturated shifts.

Rerun with python work/phase24_saturated_shift_packing.py (standard library).
"""
from itertools import combinations, product
from collections import defaultdict
from fractions import Fraction
from math import comb


def addresses(anchor, shifts):
    width = 1 << len(shifts)
    return [anchor + sum(d for i,d in enumerate(shifts) if mask >> i & 1)
            for mask in range(width)]


def evaluate(A, shifts):
    s, n = len(shifts), len(A)
    defects = [n - 2*sum(x+d in A for x in A) for d in shifts]
    D = sum(defects)
    width = 1 << s
    fibres = defaultdict(set)
    for x in A:
        address = sum(1 << i for i,d in enumerate(shifts) if x-d in A)
        corner = x-sum(d for i,d in enumerate(shifts) if address >> i & 1)
        fibres[corner].add(address)
    boundary = sum(sum((mask^(1<<i)) not in F for i in range(s))
                   for F in fibres.values() for mask in F)
    assert boundary <= (2*s-1)*D
    assert 2*sum(len(F)*(width-len(F)) for F in fibres.values()) <= width*boundary
    rounded = {t for t,F in fibres.items() if len(F)>width//2}
    error = sum(width-len(F) if t in rounded else len(F) for t,F in fibres.items())
    assert error <= boundary
    if rounded:
        lhs = defaultdict(int)
        for t in rounded:
            for x in addresses(t,shifts):
                lhs[x] += 1
        actual_loss = sum(abs(lhs[x]-int(x in A)) for x in A|set(lhs))
        assert actual_loss <= error
    # Check full cubes and ALL their ternary translates directly.
    full = [t for t,F in fibres.items() if len(F)==width]
    ternary = list(product(range(3), repeat=s))
    words = [sum(u*d for u,d in zip(w,shifts)) for w in ternary]
    images = [t+u for t in full for u in words]
    assert len(set(images)) == len(images)
    assert width*len(full) >= n-width*s*D//2
    if full:
        assert len(images)<=max(A)-min(A)+1+sum(shifts)
    # Check cross-centre code distance at any possible fibre defect threshold.
    for k in sorted({width-len(F) for F in fibres.values()}):
        kept = [t for t,F in fibres.items() if width-len(F)<=k]
        labelled = defaultdict(list)
        for t in kept:
            for w,v in zip(ternary,words):
                labelled[t+v].append(w)
        for lst in labelled.values():
            for v,w in combinations(lst,2):
                dist = sum(x!=y for x,y in zip(v,w))
                assert 2*k >= 2**(s-dist)
        for r in range(s+1):
            if 2*k*2**(2*r)<width:
                count=sum(comb(s,j)*2**j for j in range(r+1))
                assert len(kept)*count <= max(A)-min(A)+1+2*sum(shifts)
    return len(full)>0, boundary


def all_caps(N):
    def visit(i,A):
        if i==N:
            if A: yield frozenset(A)
            return
        yield from visit(i+1,A)
        if not any((2*x-i in A) for x in A):
            yield from visit(i+1,A|{i})
    yield from visit(0,set())


def main():
    seen=full=0
    N=11
    caps=list(all_caps(N))
    for A in caps:
        used=[d for d in range(1,N) if any(x+d in A for x in A)]
        for s in range(1,4):
            for shifts in combinations(used,s):
                full_here,_=evaluate(A,shifts)
                seen+=1
                full+=full_here
    print(f"Interval size {N}; {len(caps)} nonempty caps; {seen} nontrivial shift collections; {full} contained full cubes.")
    for s in range(1,7):
        ds=tuple(3**i for i in range(s)); Q=set(addresses(0, ds))
        trit={sum(a*d for a,d in zip(t,ds)) for t in product(range(3),repeat=s)}
        assert len(Q)==2**s and len(trit)==3**s==max(Q)+1+sum(ds)
        assert all(2*y-x not in Q for y in Q for x in Q if x!=y)
        assert all(2*sum(x+d in Q for x in Q)==len(Q) for d in ds)
    print("Exact interval packing attained for the full ternary-digit cubes in dimensions 1 through 6.")

    # Finite second-moment certificate for the multishift jitter construction.
    inner, outer = 6, 120
    q = (3**inner-1)//2
    b = q*2**14
    # Mean square >= (6^t-4^t)16^s/(4b), by disjoint coarse bands.
    # Expected squared error <=2*4^t*6^s.
    rel2 = Fraction(2*4**outer*6**inner*4*b, (6**outer-4**outer)*16**inner)
    e = Fraction(1,4096)
    assert rel2<e*e
    assert 2*(Fraction(4*q,b)+2*e)/(1-e) == Fraction(2,1365)
    print(f"Six exact saturation directions; simultaneous centered L2 ratio <2/1365 for every shift 1..{q} in a finite jitter instance.")


if __name__=="__main__":
    main()
