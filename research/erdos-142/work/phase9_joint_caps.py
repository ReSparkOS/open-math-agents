"""Explore one simultaneous cut per EHPS polygon; replay leaders exactly.

The full menu uses floating geometry for ranking. `--exact NAME NAME NAME`
recomputes any specific triple over the rationals, without Shapely.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from torus_polygons import add, area, cut, hull, rect, scale, source_regions, subtract


def menu(p):
    options={'keep':p}
    for i,point in enumerate(p):
        before,after=p[i-1],p[(i+1)%len(p)]
        for fraction in (F(1,4),F(1,2)):
            w=int(1/fraction)
            corners=[tuple((1-fraction)*x+fraction*y for x,y in zip(point,q)) for q in (before,after)]
            options[f'v{i}/{w}']=hull([q for j,q in enumerate(p) if j!=i]+corners)
            dx,dy=after[0]-point[0],after[1]-point[1]
            normal=(-dy,dx); vals=[normal[0]*x+normal[1]*y for x,y in p]
            bottom=min(vals); gap=min(k-bottom for k in vals if k>bottom)
            options[f'f{i}/{w}']=cut(p,[(*normal,bottom+fraction*gap)])
    return options


def exact(tiles):
    remaining=[rect()]
    for a,b in combinations_with_replacement(tiles,2):
        poly=add(a,b)
        for dx,dy in product((-1,0),repeat=2):
            obs=scale(poly,1,(dx,dy));remaining=[q for p in remaining for q in subtract(p,obs)]
    lost=F(7,24)-sum(map(area,tiles)); hole=sum(map(area,remaining),F(0))
    print('lost',lost,'total hole',hole,'ratio',hole/lost if lost else None,'objective excess',hole-3*lost)
    return remaining


def scout(menus):
    from functools import lru_cache
    from shapely import MultiPoint, Polygon, box, union_all
    from shapely.affinity import translate
    unit=box(0,0,1,1)
    indexed={(i,name):[(float(x),float(y)) for x,y in p] for i,m in enumerate(menus) for name,p in m.items()}
    losses={key:float(area(menus[key[0]]['keep'])-area(menus[key[0]][key[1]])) for key in indexed}
    @lru_cache(None)
    def minkowski(a,b):
        raw=MultiPoint([(x+u,y+v) for x,y in indexed[a] for u,v in indexed[b]]).convex_hull
        return union_all([unit.intersection(translate(raw,i,j)) for i,j in product((0,-1),repeat=2)])
    best=[]; tested=0
    for names in product(*menus):
        if names.count('keep')>=2: continue
        keys=tuple(enumerate(names)); d=sum(losses[k] for k in keys)
        if d>1/12: continue  # a half-side target box cannot contribute more than 1/4
        full_hole=1-union_all([minkowski(a,b) for a,b in combinations_with_replacement(keys,2)]).area
        tested+=1
        cand=(full_hole/d,names)
        if len(best)<8 or cand>best[-1]: best=sorted(best+[cand],reverse=True)[:8]
    print('joint configurations ranked with floating geometry',tested)
    for ratio,names in best: print(ratio,*names)
    print('exact leader:'); exact([m[n] for m,n in zip(menus,best[0][1])])


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__); cli.add_argument('--exact',nargs=3)
    args=cli.parse_args(); menus=[menu(p) for p in source_regions()]
    if args.exact: exact([m[n] for m,n in zip(menus,args.exact)])
    else: scout(menus)
