"""A six-grid extremizer for one nested height, and a mixed-phase counterexample.

Uses only the standard library; run as python work/phase8_stack_nested_witness.py.
Chambers use fractional cell coordinates. Mask bit indices are ordered by x,y,z.
"""
from fractions import Fraction as F
from itertools import product
from phase8_stack_phase_chambers import chambers

WEIGHTS = (100000, 10000000, 1000)
MASKS = (
    0xfc703b81ce3fe07, 0x7038e1c9c1c38fff, 0x289c3919e0ed577df,
    0x7ffb91f11c7f8007, 0xf7ffef11ae10007, 0x7ffffc471fe00007,
    0x3ffffe238ff007007, 0x7fffe1c73b03803b,
)

def squared_height(point, half):
    x,y,z=point
    a,b,c=WEIGHTS
    return a*(x+y+z)**2+b*(x+y)**2+c*(x%half)**2


def check_prisms():
    table={}
    total=0
    for (label, area, _, vertices, horizontal), mask in zip(chambers(),MASKS,strict=True):
        offered=[p for p in product(range(6),repeat=3) if horizontal[p[2]//3]>>(6*p[0]+p[1])&1]
        assert mask>>len(offered)==0
        chosen={p for i,p in enumerate(offered) if mask>>i&1}
        table[label]=chosen
        total+=area*len(chosen)/216
        # Compute one-sided folded-square values on this sheet, including corners.
        for u,v in vertices:
            for w in (0,1):
                a,b,c=WEIGHTS
                heights={p: a*(sum(p)+u+v+w)**2+b*(p[0]+p[1]+u+v)**2+
                         c*(p[0]%3+u)**2 for p in chosen}
                for x,y in product(chosen,repeat=2):
                    z=tuple((2*t-s)%6 for s,t in zip(x,y))
                    if z not in chosen:
                        continue
                    cost=sum((s-t)**2 for s,t in zip(x,z))
                    assert heights[x]+heights[z]-2*heights[y]>=cost
        print(label,len(chosen))
    assert total==F(285,1728) and total**2>F(7,24)**3
    print('whole-prism six-grid density',total)
    return table


def mixed_row(table):
    # Common shift (1/7,2/11,3/13) in twelfth-cell units; integer representatives
    # are measured in units of 1/(12*1001).
    scale=1001
    phase=(143,182,231)
    def site(p):
        return tuple(t*scale+k for t,k in zip(p,phase))
    def inside(p):
        q=site(p)
        cell=tuple(x//(2*scale) for x in q)
        u,v=(F(x%(2*scale),2*scale) for x in q[:2])
        walls=(2*u,2*(u+v),2*u+v)
        assert all(w.denominator!=1 for w in walls)
        return cell in table[tuple(w//1 for w in walls)]
    chosen={p for p in product(range(12),repeat=3) if inside(p)}
    physical={p:site(p) for p in chosen}
    hs={p:squared_height(q,6*scale) for p,q in physical.items()}
    for x,y in product(sorted(chosen),repeat=2):
        z=tuple((2*t-s)%12 for s,t in zip(x,y))
        if z not in chosen or x>=z:
            continue
        cost=sum((s-t)**2 for s,t in zip(physical[x],physical[z]))
        gain=hs[x]+hs[z]-2*hs[y]
        if gain<0:
            assert any((s-t)%2 for s,t in zip(x,y))
            print('mixed 12-grid row',x,y,z,'scaled gain',gain,'scaled cost',cost)
            return
    raise AssertionError('missing mixed-phase obstruction')

if __name__=='__main__':
    assert __debug__
    mixed_row(check_prisms())
