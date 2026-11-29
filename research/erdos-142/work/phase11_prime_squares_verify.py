"""Check prime-group density certificates by exact expansion of affine orbits."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import comb, isqrt
from pathlib import Path
import sys


def mask(points):
    return sum(1 << x for x in points)


def orbit(v, p, mode):
    scalars = (1,) if mode == 0 else range(1, p)
    shifts = (0,) if mode == 1 else range(p)
    return {mask((a*x+b) % p for x in v) for a in scalars for b in shifts}


def classify(reps, p, mode):
    result = {}
    for i, v in enumerate(reps):
        assert v == sorted(set(v)) and all(0 <= x < p for x in v)
        for key in orbit(v, p, mode):
            assert key not in result
            result[key] = i
    return result


def check(path, p):
    assert 2 < p and all(p % q for q in range(2, isqrt(p)+1))
    data = json.loads(path.read_text())
    reps = data['reps']
    assert reps[:2] == [[], [0]] and all(len(s) <= 4 for s in reps)
    classes = classify(reps, p, None)
    bad = set()
    for x in range(p):
        for d in range(1, p):
            s = mask([x, (x+d) % p, (x+2*d) % p])
            bad.add(s)
            bad.update(s | (1 << j) for j in range(p))
    assert not bad.intersection(classes)
    assert len(bad)+len(classes) == sum(comb(p,k) for k in range(5))
    polys = [(), *[(j,) for j in range(p)], *combinations(range(p),2)]
    bits = [mask(s) for s in polys]
    tables = []
    for mode, keys in enumerate(data['keys']):
        assert mode in (0,1) and all(len(v) <= 2 for v in keys)
        part = classify(keys, p, mode)
        assert set(bits) == part.keys()
        cells = Counter()
        for i,b in enumerate(bits):
            for j in range(i+1):
                c = bits[j]
                s = b | c
                if s not in bad:
                    cells[part[b],part[c],classes[s]] += 1 if i == j else 2
        tables.append(cells)

    total = [0]*len(reps)
    monomials = 0
    for term in data['terms']:
        w, c, mode = term['weight'], term['co'], term['mode']
        assert type(w) is int and w > 0
        if mode == 'mon':
            total[reps.index(c)] += w
            monomials += 1
        else:
            assert mode in (0,1) and len(c) == len(data['keys'][mode])
            assert all(type(x) is int for x in c)
            for (i,j,s), multiplicity in tables[mode].items():
                total[s] += w*multiplicity*c[i]*c[j]
    assert total[0] > 0 > total[1] and not any(total[2:])
    upper = Fraction(total[0], -total[1])
    assert upper == Fraction(data['bound']) < Fraction(1,3)
    k = int(p*upper)
    # An affine transformation places two sites at 0 and 1.
    # A small attaining example suffices; no upper-bound search is used.
    triples = {b for b in bad if b.bit_count()==3}
    for size in range(k, 1, -1):
        def witness(prefix, start, forbidden):
            if len(prefix)==size: return prefix
            for x in range(start, p):
                if x in forbidden: continue
                new = {y for z in prefix for y in
                       ((2*x-z)%p, (2*z-x)%p, ((z+x)*((p+1)//2))%p)}
                w = witness(prefix+[x], x+1, forbidden | new)
                if w is not None: return w
            return None
        example = witness([0,1],2,{2,p-1,(p+1)//2})
        if example is not None: break
    m = mask(example)
    assert all((b & m) != b for b in triples)
    print(p, len(data['terms'])-monomials, "squares,", monomials, "extra monomials,",
          "density", format(float(upper), '.10f'), "integer upper",k,"witness",example)
    return k, len(example), monomials


if __name__ == '__main__':
    for arg in sys.argv[1:] or ['13','17','19','23','29','31','37']:
        p = int(arg)
        file = Path(__file__).with_name(
            'phase11_affine_gram_search_result.json' if p == 13 else f'phase11_affine_gram_{p}_result.json')
        pure = Path(__file__).with_name(f'phase11_affine_pure_{p}.json')
        if pure.exists():
            check(file, p)
            file = pure
        k, lower, monomials = check(file, p)
        assert k == lower and monomials == 0
