"""Check four-term filters and find explicit paths forcing repeated increments."""
from collections import defaultdict, deque
from itertools import combinations, product
from phase42_rank_tables import contradiction


def four_free(B, p):
    return not any(all((x+j*h) % p in B for j in range(1, 4))
                   for x in B for h in range(1, p))


def mask(B, p):
    return {(i, j) for i, j in product(range(p), repeat=2)
            if (i+2*j) % p in B and (2*i+j) % p in B}


def four_row_rectangles(E, p):
    directions = [(1, 0), (0, 1), (1, -1)]
    for a, b in combinations(directions, 2):
        for h in range(1, p):
            for x, y in E:
                if all(((x+h*i) % p, (y+h*j) % p) in E
                       for i, j in (a, b, (a[0]+b[0], a[1]+b[1]))):
                    yield (x, y), h, a, b


def difference_graph(E, p, h):
    graph = defaultdict(dict)
    def edge(a, b, first, second):
        graph[a][b] = (first, second)
        graph[b][a] = (first, second)
    for i, j in sorted(E):
        k = (i+j) % p
        if ((i+h) % p, j) in E:
            edge(("X", i), ("Z", k), (i,j), ((i+h) % p,j))
        if (i, (j+h) % p) in E:
            edge(("Y", j), ("Z", k), (i,j), (i,(j+h) % p))
        if ((i+h) % p, (j-h) % p) in E:
            edge(("X", i), ("Y", (j-h) % p), (i,j), ((i+h) % p,(j-h) % p))
    return graph


def shortest_proof(E, p):
    candidates = []
    for h in range(1, (p+1)//2):
        graph = difference_graph(E, p, h)
        for start in sorted(graph):
            end = start[0], (start[1]+h) % p
            seen = {start: None}
            queue = deque([start])
            while queue and end not in seen:
                u = queue.popleft()
                for w in sorted(graph[u]):
                    if w not in seen:
                        seen[w] = u
                        queue.append(w)
            if end in seen:
                path = [end]
                while path[-1] != start:
                    path.append(seen[path[-1]])
                path.reverse()
                cells = sorted(set(cell for u, v in zip(path, path[1:])
                                   for cell in graph[u][v]))
                candidates.append((len(cells), len(path), h, path, cells))
    return min(candidates, default=None)


def certify(p, B):
    E = mask(B, p)
    assert four_free(B, p) and len(E) == len(B)**2
    assert next(four_row_rectangles(E, p), None) is None
    return E, shortest_proof(E, p)


if __name__ == "__main__":
    for p in (5, 7, 11, 13):
        # The lexicographically first largest four-progression-free subset.
        B = next(set(vals) for size in range(p, 0, -1)
                 for vals in combinations(range(p), size) if four_free(set(vals), p))
        E, proof = certify(p, B)
        print(f"p={p}; B={sorted(B)}; rows={len(E)}; forbidden rectangles=0")
        if proof is not None:
            _, _, h, path, cells = proof
            assert shortest_proof(set(cells), p) is not None
            print(f"  step={h}; equal increments={path}; sufficient cells={cells}")
    eight = [(0,2),(0,4),(2,0),(3,2),(4,0),(4,6),(6,4),(6,6)]
    six = [(3,10),(4,4),(4,10),(5,3),(10,3),(10,4)]
    for p, cells in ((7,eight),(11,six)):
        rows = [(a,b,(a+b) % p) for a,b in cells]
        assert contradiction(p,rows) == "progression"
        assert all(contradiction(p,rows[:i]+rows[i+1:]) is None for i in range(len(rows)))
        assert not list(four_row_rectangles(set(cells),p))
        if p == 7:
            assert shortest_proof(set(cells),p) is None
        print(f"mod {p}: all {len(rows)} single-row deletions admit injective cap labels")
