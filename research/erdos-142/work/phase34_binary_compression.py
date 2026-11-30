"""Exact two-sided compression tests on ordinary integer maximum caps. Python stdlib."""
from functools import lru_cache
from itertools import combinations
from fractions import Fraction
from math import ceil, isqrt

from phase33_extremal_explore import masks


@lru_cache(maxsize=None)
def cap_size(mask):
    points = [i for i in range(mask.bit_length()) if mask >> i & 1]
    for x, y in combinations(points, 2):
        z = 2 * y - x
        if mask >> z & 1:
            return max(cap_size(mask ^ (1 << v)) for v in (x, y, z))
    return len(points)


def directed_constraints(a, h):
    out = {v: set() for v in a}
    for x in a:
        if x - h in out:
            out[x].add(x - h)
    for x, z in combinations(a, 2):
        for y in a:
            if y in (x, z):
                continue
            residual = x + z - 2 * y
            if residual in (h, 2 * h):
                out[x].add(y)
                if residual == h:
                    out[z].add(y)
            if residual in (-h, -2 * h):
                out[y].add(x)
                if residual == -h:
                    out[y].add(z)
    return out


def cut_number(a, n, h, out):
    """Vertex-disjoint directed paths by unit-capacity vertex splitting."""
    source = 2 * n
    sink = source + 1
    graph = [{} for _ in range(sink + 1)]

    def edge(u, v, capacity):
        graph[u][v] = capacity
        graph[v].setdefault(u, 0)

    for x in a:
        edge(2 * x, 2 * x + 1, 1)
        if x >= n - h:
            edge(source, 2 * x, n + 1)
        if x < h:
            edge(2 * x + 1, sink, n + 1)
        for y in out[x]:
            edge(2 * x + 1, 2 * y, n + 1)
    flow = 0
    while True:
        prev = {source: None}
        queue = [source]
        for u in queue:
            for v, capacity in graph[u].items():
                if capacity and v not in prev:
                    prev[v] = u
                    queue.append(v)
        if sink not in prev:
            return flow
        v = sink
        while v != source:
            u = prev[v]
            graph[u][v] -= 1
            graph[v][u] += 1
            v = u
        flow += 1


def bounds(n, mask, h, width, r):
    step_gain = mask.bit_count() - r[n - h]
    rows = []
    for c in range(max(0, h - width), n - h + 1):
        left = mask & ((1 << c) - 1)
        right = (mask >> (c + width)) << (c + width - h)
        folded = left | right
        cost = left.bit_count() + right.bit_count() - cap_size(folded)
        middle = ((mask >> c) & ((1 << width) - 1)).bit_count()
        assert middle >= step_gain - cost
        rows.append((c, middle, cost))
    return rows


def independent_shifts(eligible, target, h, upper, full_fibres=False):
    if full_fibres:
        choices = [tuple(range(x % h, target, h)) for x in eligible]
    else:
        choices = [tuple(y for y in (x, x-h) if 0 <= y < target) for x in eligible]
    choices.sort(key=len)
    blockers, _ = masks(target)

    @lru_cache(maxsize=None)
    def best(i, selected):
        initial = selected.bit_count()
        bound = min(upper, initial + len(choices) - i)
        if bound == initial:
            return initial
        answer = initial
        for y in choices[i]:
            if not (selected >> y & 1) and all(selected & edge != edge for edge in blockers[y]):
                answer = max(answer, best(i + 1, selected | 1 << y))
                if answer == bound:
                    return answer
        return max(answer, best(i + 1, selected))

    return best(0, 0)


@lru_cache(maxsize=None)
def residue_templates(target, h, need):
    """All residue multiplicities of size-need caps in the shorter interval."""
    _, rec = masks(target)
    return {tuple(sum(mask >> x & 1 for x in range(v, target, h)) for v in range(h))
            for mask in rec(0, 0, need)}


def affine_repair(eligible, target, p, need):
    if len(eligible) < need:
        return False
    histogram = [sum(x % p == v for x in eligible) for v in range(p)]
    templates = residue_templates(target, p, need)
    for u in range(1, p):
        for v in range(p):
            available = [histogram[(u * x + v) % p] for x in range(p)]
            if any(all(a >= b for a, b in zip(available, required)) for required in templates):
                return True
    return False


def finite():
    r = [0]
    ntargets = npaths = nfolds = 0
    witnesses = []
    for n in range(1, 29):
        _, rec = masks(n)
        size = r[-1] + (next(rec(0, 0, r[-1] + 1), None) is not None)
        r.append(size)
        if n < 12:
            continue
        maximizers = list(rec(0, 0, size))
        worst = None
        total_fails = 0
        for mask in maximizers:
            a = [i for i in range(n) if mask >> i & 1]
            best = Fraction(-1)
            best_actual = Fraction(-1)
            for h in range(1, n // 2 + 1):
                out = directed_constraints(a, h)
                assert cut_number(a, n, h, out) >= size - r[n-h]
                npaths += 1
                if h < (n + 3) // 4:
                    continue
                width = h // 2
                if width < 2:
                    continue
                observations = bounds(n, mask, h, width, r)
                threshold = Fraction(5 * size * width, 4 * n)
                cert = sum(size - r[n-h] - cost >= threshold for _, _, cost in observations)
                actual = sum(middle >= threshold for _, middle, _ in observations)
                best = max(best, Fraction(cert, len(observations)))
                best_actual = max(best_actual, Fraction(actual, len(observations)))
                nfolds += len(observations)
            if best == 0:
                total_fails += 1
            row = (best, -best_actual, a)
            if worst is None or row < worst:
                worst = row
        if worst[0] == 0:
            witnesses.append((n, worst))
        ntargets += len(maximizers)
        print(n, "size", size, "maxima", len(maximizers), "with zero certified windows", total_fails,
              "min best fraction", worst[0])
    print("Checked", ntargets, "exact maximizers,", npaths, "directed separator inequalities and", nfolds, "window cuts.")
    for n, worst in witnesses:
        if n not in (19, 24, 26, 28):
            continue
        mask = sum(1 << i for i in worst[2]); size = mask.bit_count()
        print("Counterexample", n, worst[2], "max actual fraction", -worst[1])
        max_fraction = Fraction(0)
        for h in range((n+3)//4, n//2+1):
            width = h//2
            observations = bounds(n, mask, h, width, r)
            threshold = Fraction(5 * size * width, 4 * n)
            best_bound = max(size - r[n-h] - cost for _, _, cost in observations)
            genuine = sum(middle >= threshold for _, middle, _ in observations)
            flexible = full = 0
            affine = 0
            prime = all(h % d for d in range(2, isqrt(h) + 1))
            for c, middle, cost in observations:
                eligible = [v for v in worst[2] if not c <= v < c + width]
                optimum = independent_shifts(eligible, n-h, h, r[n-h])
                assert len(eligible) - cost <= optimum <= min(len(eligible), r[n-h])
                flexible += middle - (r[n-h] - optimum) >= threshold
                unrestricted = independent_shifts(eligible, n-h, h, r[n-h], full_fibres=True)
                assert optimum <= unrestricted <= min(len(eligible), r[n-h])
                full += middle - (r[n-h] - unrestricted) >= threshold
                if prime and middle >= threshold:
                    req = r[n-h] + ceil(threshold) - middle
                    affine += affine_repair(eligible, n-h, h, req)
            max_fraction = max(max_fraction, Fraction(full, len(observations)))
            print(" h", h, "width", width, "threshold", threshold, "largest certified site count", best_bound,
                  "binary / whole-fibre / affine-prime-fibre / genuine gain windows / tested",
                  flexible, full, affine if prime else "-", genuine, len(observations))
        print("Best unrestricted whole-fibre positive fraction", max_fraction)


if __name__ == "__main__":
    finite()
