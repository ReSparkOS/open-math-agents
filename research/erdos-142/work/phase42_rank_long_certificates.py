"""Exact referee for long row certificates. Run with Python 3, standard library."""

from collections import Counter, defaultdict
from itertools import combinations
from random import Random


def progressions(part):
    lookup = set(part)
    return {(a, b, 2*b-a) for a, b in combinations(sorted(part), 2) if 2*b-a in lookup}


def rows(parts):
    u, v, w = parts
    lookup = set(w)
    return {(x, y, x+y) for x in u for y in v if x+y in lookup}


def vector(relation, coefficients):
    out = Counter()
    for row, coef in zip(relation, coefficients):
        for i, value in enumerate(row):
            out[i, value] += (1 if i < 2 else -1)*coef
    return {v: n for v, n in out.items() if n}


def minimum_degree_connected(parts, edges):
    graph = defaultdict(set)
    degree = Counter()
    for row in edges:
        triple = tuple(enumerate(row))
        for site in triple:
            degree[site] += 1
            graph[site].update(triple)
    start = (0, parts[0][0])
    seen, pending = {start}, [start]
    while pending:
        new_nodes = graph[pending.pop()] - seen
        pending.extend(new_nodes)
        seen.update(new_nodes)
    assert len(seen) == sum(map(len, parts))
    return min(degree.values())


def check_local_relabeling(p,parts,relation):
    rng = Random(10007+p)
    bound = 4*p*(3*p+1)
    scale = 4*bound+1
    # Include the near-complete support of one particular target and general samples.
    subsets = [set(range(4*p))-{j} for j in (0,2*p,4*p-1)]
    subsets.extend(set(rng.sample(range(6*p),4*p-1)) for _ in range(12))
    for chosen in subsets:
        for _ in range(200):
            shifts_x, shifts_z = [0], []
            for j in range(3*p):
                alpha = 0 if 2*j in chosen else rng.randint(1,4*p)
                beta = 0 if 2*j+1 in chosen else rng.randint(1,4*p)
                shifts_z.append(shifts_x[-1]-alpha)
                shifts_x.append(shifts_z[-1]+beta)
            assert max(map(abs,shifts_x+shifts_z)) <= bound
            shifts = [shifts_x,[0]*len(parts[1]),shifts_z]
            maps = [{x:scale*x+delta for x,delta in zip(part,ds)}
                    for part,ds in zip(parts,shifts)]
            new = [list(f.values()) for f in maps]
            if any(progressions(part) for part in new):
                continue
            assert min(map(min,new))>=0 and max(map(max,new))<10000*p**6
            for f in maps:
                assert [f[x] for x in sorted(f)] == sorted(f.values())
            expected = {tuple(f[v] for f,v in zip(maps,relation[e])) for e in chosen}
            assert rows(new) == expected
            break
        else:
            raise AssertionError("no local relabeling found")
    return len(subsets)


def check(p):
    increments = [32*p**3 + i + 3*p*(i*i % p) for i in range(p)]
    prefix = [0]
    for step in increments*3:
        prefix.append(prefix[-1]+step)
    parts = (prefix,[0]+increments,prefix[1:])
    relation = []
    for j, step in enumerate(increments*3, start=1):
        relation.extend([(prefix[j-1],step,prefix[j]), (prefix[j],0,prefix[j])])
    assert len(set(relation)) == 6*p
    assert set(relation) == rows(parts)
    assert prefix[-1] < 100*p**4
    assert not progressions(parts[1])

    checked = 0
    for part, first in ((0,0), (2,1)):
        targets = {tuple(prefix[t+j*p] for j in range(3)) for t in range(first,p+1)}
        assert progressions(parts[part]) == targets
        for t in range(first,p+1):
            coef = []
            for j in range(1,3*p+1):
                a = int(t < j <= t+p) - int(t+p < j <= t+2*p)
                target = int(j == t) - 2*int(j == t+p) + int(j == t+2*p)
                b = -a - (target if part == 2 else 0)
                coef.extend((a,b))
            assert vector(relation,coef) == {
                (part,prefix[t]):1, (part,prefix[t+p]):-2, (part,prefix[t+2*p]):1}
            assert sum(x != 0 for x in coef) == sum(map(abs,coef)) == 4*p
            checked += 1

    # Independence follows by eliminating distinct W-coordinates, then path leaves.
    # These 6p pivot positions also certify that the displayed row expression is unique.
    pivot_positions = {(2, w) for w in parts[2]} | {(0, u) for u in parts[0][:-1]}
    assert len(pivot_positions) == len(relation)
    for j in range(3*p):
        link = vector(relation[2*j:2*j+2], [1,-1])
        assert link[0,prefix[j]] == 1 and link[0,prefix[j+1]] == -1
        assert all(i != 2 for i,_ in link)

    # Every single coarse row type can be omitted by perturbing its prefix cut.
    # Here check only that this keeps all other equations; the other APs of
    # the three-period example may persist unless the omitted edge meets them.
    for cut in range(1,3*p+1):
        for missing in (0,1):
            pert_u = [4*x+int(j>=cut) for j,x in enumerate(prefix)]
            pert_v = [4*x for x in parts[1]]
            pert_w = [4*prefix[j]+int(j>cut or (j==cut and missing==0))
                      for j in range(1,3*p+1)]
            assert len(rows((pert_u,pert_v,pert_w))) == 6*p-1

    alphabet = [0,1,3]
    fine = (alphabet,alphabet,alphabet)
    product_parts = [[10*x+y for x in S for y in alphabet] for S in parts]
    product_rows = rows(product_parts)
    assert len(product_rows) == len(relation)*len(rows(fine))
    for i in range(3):
        assert len(progressions(product_parts[i])) == len(progressions(parts[i]))*len(alphabet)
    degree = minimum_degree_connected(product_parts,product_rows)
    relabels = check_local_relabeling(p,parts,relation)
    print(f"p={p} vertices={sum(map(len,parts))} rows={len(relation)} "
          f"APs={checked} support=l1={4*p} tensor_rows={len(product_rows)} "
          f"connected_tensor_min_degree={degree} bounded_local_relabelings={relabels}")


if __name__ == "__main__":
    for p in (3,5,7,11,17,23):
        check(p)
