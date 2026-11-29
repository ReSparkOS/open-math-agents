"""Generate exact midpoint cores or constructive height layers for double swaps."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys

from phase3_orbit_local import Section, template


def peel(group, points):
    negative = group.negative(points)
    active = {c for c, fibre in enumerate(group.fs) if points & fibre}
    layers = []
    while active:
        removable = {c for c in active if not group.forbidden(points, negative, c)}
        if not removable:
            return points, []
        layers.append(sorted(removable))
        for c in removable:
            points &= ~group.fs[c]
            negative &= ~group.nfs[c]
        active -= removable
    return 0, layers


def run(q, u, v, epsilon, shape='full'):
    g = Section(q)
    old = sum(1 << (i*q+j) for i,j in product(range(q), repeat=2)
              if template((i+u)/q, (j+v)/q, epsilon))
    assert not peel(g, old)[0]
    cases = []
    for width, depth in product(range(1, q//6+1), repeat=2):
        patch = []
        for c,(i,j) in enumerate(g.cs):
            a, b = i+u, j+v
            if a < width and q//6-depth <= a+b < q//6:
                mid = 2*a + b - q//6
                if shape=='full' or (shape=='left' and mid<0) or (shape=='right' and mid>0):
                    patch.append(c)
        candidate = old
        for c in patch:
            assert old & g.fs[c] == g.tags[c][3]
            candidate ^= g.tags[c][3] | g.tags[c][2] | g.tags[c][0]
        bad, order = peel(g, candidate)
        row = dict(width=width, depth=depth, gain=len(patch))
        if bad:
            row['core'] = format(bad, 'x')
        else:
            row['descending_layers'] = order
        cases.append(row)
    return dict(q=q, shape=shape, phase=[str(u),str(v)], epsilon=str(epsilon), cases=cases)


if __name__ == '__main__':
    trials = [(q,F(1,7),F(2,11),shape) for q in (24,36,48)
              for shape in ('full','left','right')]
    trials.extend((q,F(1,100),F(98,100),'full') for q in (12,24,36,48))
    results = []
    for q,u,v,shape in trials:
        rec=run(q,u,v,F(1,10000),shape)
        count=sum('core' in row for row in rec['cases'])
        best=max((row['gain'] for row in rec['cases'] if 'core' not in row), default=0)
        print(q,u,v,shape,count,'blocked of',len(rec['cases']),'best gain',best,'density',F(best,q*q),flush=True)
        results.append(rec)
    Path(sys.argv[1]).write_text(json.dumps(results,separators=(',',':'))+'\n',encoding='utf8')
