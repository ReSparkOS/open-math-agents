"""Compare the total sumset-hole area with the cost of rational facet cuts."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import gcd

from torus_polygons import add, area, rect, restrict, scale, source_regions, subtract


@lru_cache(maxsize=300)
def translated_sums(p,q):
    sums = add(p,q)
    return [scale(sums,1,v) for v in product((0,-1), repeat=2)]


def hole_area(polygons):
    remaining = [rect()]
    for p,q in combinations_with_replacement(polygons,2):
        for obstacle in translated_sums(tuple(p),tuple(q)):
            remaining = [piece for cell in remaining for piece in subtract(cell,obstacle)]
            if not remaining:
                return F(0)
    return sum(map(area,remaining),F(0))


def compare():
    originals=source_regions()
    best=None
    trials=0
    for index,p in enumerate(originals):
        others=originals[:index]+originals[index+1:]
        old=area(p)
        for a,b in product(range(-4,5),repeat=2):
            if gcd(a,b)!=1:
                continue
            support=max(a*x+b*y for x,y in p)
            for n in (1,2,4,8,16,32,64):
                level=support-F(n,480)
                kept=restrict(p,lambda u:level-a*u[0]-b*u[1])
                lost=old-(area(kept) if kept else F(0))
                assert lost>0
                hole=hole_area(others+([kept] if kept else []))
                trials+=1
                record=(hole/lost,index,a,b,n,hole,lost)
                if best is None or record>best:
                    best=record
    print('Cuts checked:',trials)
    print('Maximum (ratio, polygon, normal, depth numerator, hole, removal):',best)
    assert trials==1008 and best==(F(32,21),0,0,-1,16,F(4,225),F(7,600))


if __name__=='__main__':
    assert __debug__
    compare()
