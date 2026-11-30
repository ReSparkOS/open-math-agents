"""Exact referees for all six ordered overlap tests. Python 3 standard library."""

from itertools import combinations, permutations, product
from random import Random


def verify_overlaps(parts, rows):
    index = [{a:i for i,a in enumerate(part)} for part in parts]
    views = {(i,j):[0]*len(parts[i]) for i,j in permutations(range(3),2)}
    for row in rows:
        t = [f[v] for f,v in zip(index,row)]
        for i,j in views:
            views[i,j][t[i]] |= 1 << t[j]
    minimum = None
    comparisons = 0
    for i,j,l in permutations(range(3)):
        inputs, outputs = views[i,j], views[i,l]
        for a,b in combinations(range(len(inputs)),2):
            margin = (inputs[a]^inputs[b]).bit_count()-(outputs[a]&outputs[b]).bit_count()
            minimum = margin if minimum is None else min(minimum,margin)
            comparisons += 1
    assert minimum >= 0
    return minimum,comparisons


def singer(m):
    """Find an x-orbit through every projective line; then x generates a field."""
    n = (3**m-1)//2
    for coeff in product(range(3), repeat=m):
        if not coeff[0]:
            continue
        vec = (1,)+(0,)*(m-1)
        seen, selected = set(), set()
        for i in range(n):
            line = min(vec,tuple(-x%3 for x in vec))
            if line in seen:
                break
            seen.add(line)
            if vec[0]:
                selected.add(i)
            shifted = (0,)+vec[:-1]
            vec = tuple((u-vec[-1]*v)%3 for u,v in zip(shifted,coeff))
        if len(seen)==n:
            assert vec in ((1,)+(0,)*(m-1),(2,)+(0,)*(m-1))
            return n,selected
    raise RuntimeError("no generating polynomial")


def four_site_check():
    for group,n in (("cyclic",3),("binary",4)):
        op = (lambda x,y:(x+y)%n) if group=="cyclic" else (lambda x,y:x^y)
        relation = [(x,y,op(x,y)) for x,y in product(range(n),repeat=2)]
        strict = intercalates = 0
        for four in combinations(relation,4):
            sizes = sorted(len({row[i] for row in four}) for i in range(3))
            repeated = False
            for i,j,l in permutations(range(3)):
                if len({e[i] for e in four})==len({e[j] for e in four})==2:
                    assert len({(e[i],e[j]) for e in four})==4
                    if len({e[l] for e in four})<4:
                        repeated=True
            assert repeated==(sum(sizes)<=7)
            strict += sizes==[2,2,3]
            intercalates += sizes==[2,2,2]
        print(f"full {group} order {n}: exact-seven configurations {strict}; "
              f"six-site intercalates {intercalates}")


def check_cyclic():
    for m in (3,5,7):
        n,A = singer(m)
        k=len(A)
        assert k==3**(m-1)
        for shift in range(1,n):
            assert sum((x+shift)%n in A for x in A)==2*3**(m-2)
        assert 3*n*k==n*(2*n+1)
        status="difference multiplicities verified"
        if m<=5:
            part=list(range(n))
            rows=[(x,y,(x+y)%n) for x,y in product(part,repeat=2) if (x+2*y)%n in A]
            margin,count=verify_overlaps([part]*3,rows)
            assert margin==0 and len(rows)==n*k
            status=f"{count} comparisons, minimum margin {margin}"
        print(f"cyclic m={m} order={n} rows={n*k}, {status}")


def complete_examples():
    for op, support, k, seed in (
        ("integer",list(range(-525,526)),525,13),
        ("binary",list(range(1024)),520,19)):
        rng=Random(seed)
        parts=[sorted(rng.sample(support,k)) for i in range(3)]
        third=set(parts[2])
        operation=(lambda x,y:-x-y) if op=="integer" else (lambda x,y:x^y)
        rows=[(x,y,operation(x,y)) for x in parts[0] for y in parts[1] if operation(x,y) in third]
        margin,count=verify_overlaps(parts,rows)
        print(f"induced {op} domain={len(support)} sites={k} rows={len(rows)}/{k*k}, "
              f"comparisons={count}, minimum margin={margin}")


def prime_masks():
    for p in (5,7,11):
        aps = {sum(1<<v for v in {(a+i*h)%p for i in range(4)})
               for a in range(p) for h in range(1,p)}
        tested = maximum = 0
        for b in range(1<<p):
            if any(b&ap == ap for ap in aps):
                continue
            tested += 1
            rows = [(x,y,(x+y)%p) for x,y in product(range(p),repeat=2)
                    if b>>((x+2*y)%p)&1 and b>>((x-y)%p)&1]
            assert len(rows)==b.bit_count()**2
            maximum=max(maximum,len(rows))
            for i,j,l in ((0,1,2),(1,2,0),(2,0,1)):
                pairs = {(r[i],r[j]) for r in rows}
                by_sym = [[] for _ in range(p)]
                for r in rows:
                    by_sym[r[l]].append((r[i],r[j]))
                for entries in by_sym:
                    for (a,c),(d,f) in combinations(entries,2):
                        assert (a,f) not in pairs or (d,c) not in pairs
        print(f"prime {p}: {tested} four-AP-free masks; all-orientation rectangle-free, "
              f"largest resulting table={maximum} rows")


if __name__=="__main__":
    four_site_check()
    check_cyclic()
    complete_examples()
    prime_masks()
