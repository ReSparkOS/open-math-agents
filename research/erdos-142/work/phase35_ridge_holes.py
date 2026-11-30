"""Measure the complement of the retuned ridge's torus sumset by rational polygons."""
from fractions import Fraction as F
from phase34_ridge_mass import model, L, DELTA, E
from phase15_hierarchy_scout import holes
from torus_polygons import area
from phase9_three_lift_certificate import hull


def main():
    _,_,_,cells = model(L,DELTA,E)
    for label,base in [('old',cells[:3]),('old and both odd sheets',cells)]:
        rem = holes(base)
        mass = sum(map(area,rem), F(0))
        print(label, 'hole area', mass, float(mass), 'convex pieces', len(rem))
        if label.startswith('old and'):
            for cell in rem:
                print('cell', [(float(x),float(y)) for x,y in cell])


from itertools import product
from torus_polygons import add, scale, subtract

def inscribed_zero(n):
    _, top, C, _ = model(L,DELTA,E)
    def roof(a):
        return next(m*a+v for l,r,m,v in top if l<=a<=r)
    cuts=sorted(set([F(i,2*n) for i in range(n+1)]+[t for l,r,m,v in top for u in (l,r) for t in (u,2*u) if 0<=t<=F(1,2)]))
    for a,b in zip(cuts,cuts[1:]):
        lo=max(E,(1+E)*max(roof(a/2),roof(b/2))*(C-a)/(C-a/2))
        hi=min(roof(a),roof(b))
        if lo<hi:
            yield hull([((1-x)/2,(1-L+x+y)/2) for x in (a,b) for y in (lo,hi)])

def outer_zero(n):
    _, top, C, _ = model(L,DELTA,E)
    def roof(a):
        return next(m*a+v for l,r,m,v in top if l<=a<=r)
    cuts=sorted(set([F(i,2*n) for i in range(n+1)]+[t for l,r,m,v in top for u in (l,r) for t in (u,2*u) if 0<=t<=F(1,2)]))
    for a,b in zip(cuts,cuts[1:]):
        lo=max(E,(1+E)*min(roof(a/2),roof(b/2))*(C-b)/(C-b/2))
        if lo < max(roof(a),roof(b)):
            yield hull([((1-x)/2,(1-L+x+y)/2) for x in (a,b) for y in (lo,max(lo,roof(x)))])


def deduct(remainder, poly):
    for shift in product((0,-1),repeat=2):
        obstacle=scale(poly,1,shift)
        remainder=[q for p in remainder for q in subtract(p,obstacle)]
    return remainder

def check_full():
    _,_,_,base=model(L,DELTA,E)
    rem=holes(base)
    chosen = []
    candidates=list(inscribed_zero(32))
    for j,p in enumerate(candidates):
        before=sum(map(area,rem))
        for q in base+[p]+chosen:
            rem=deduct(rem,add(p,q))
            if not rem:
                break
        after=sum(map(area,rem))
        if after<before:
            print('active zero piece',j,'remainder',float(after))
        chosen.append(p)
        if not rem:
            break
    print('remaining area',sum(map(area,rem),F(0)),len(rem))
    for x in rem:
        print('residual',x)


if __name__ == '__main__':
    main()
    check_full()
