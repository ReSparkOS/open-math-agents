"""Verify both the predetermined 30 shapes and the ten-site continuum charge.

Usage: python work/phase5_upper_cluster_referee.py [finite.json charge.json]
No solver, generator or project module is imported.
"""
from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
import json
import sys

TILES=((7,11),(8,11),(9,10))
HULL=((7,11),(9,10),(10,10),(10,11),(9,12),(7,12))
BOX=((7,10),(10,10),(10,12),(7,12))


def area(poly):
    return sum(x*b-y*a for (x,y),(a,b) in zip(poly,poly[1:]+poly[:1]))/F(2)


def polygon_membership(x,y,poly):
    tests=[(a-x0)*(y-y0)-(b-y0)*(x-x0)
           for (x0,y0),(a,b) in zip(poly,poly[1:]+poly[:1])]
    return all(k>0 for k in tests)


def pieces(eps):
    # Dot products (a,b)·(x,y) greater than t give the polygon interiors.
    return (
        ((1,0,F(1,2)),(1,1,F(2,3)),(-1,-1,-F(7,6))),
        ((1,0,F(1,2)),(0,-1,-F(1,2)),(1,1,F(7,6)+eps),(-1,-1,-F(17,12))),
        ((-1,0,-F(1,2)),(0,1,F(1,2)),(1,1,F(7,6)+eps),(-1,-1,-F(17,12)),(2,1,F(3,2)+eps)))


def is_core(q,pts):
    assert pts
    for x,y in pts:
        assert any((a,b)!=(z:=((2*x-a)%q,(2*y-b)%q)) and z in pts for a,b in pts)


def height_check(q,pts,layers):
    h={}
    n=q//2
    for layer,cells in enumerate(layers):
        for key in cells:
            cls=divmod(key,n)
            assert cls not in h
            h[cls]=3**(len(layers)-1-layer)
    assert set(h)=={(x%n,y%n) for x,y in pts}
    for x,y in pts:
        for a,b in pts:
            z,w=(2*x-a)%q,(2*y-b)%q
            if (z,w) in pts:
                gap=h[a%n,b%n]+h[z%n,w%n]-2*h[x%n,y%n]
                assert gap>=0 and ((a,b)==(z,w) or gap>0)


def finite(data):
    stages=list(product((24,36,48),((F(1,7),F(2,11)),(F(5,7),F(7,11)))))
    allkeys=set(product(range(5),(0,1),('tiles','hull','box')))
    remaining=allkeys.copy()
    areas={'tiles':F(len(TILES),576),'hull':area(HULL)/576,'box':area(BOX)/576}
    positive={k for k in allkeys if areas[k[2]]>F(k[0],48)/6+F(k[0],48)**2+F(k[1],576)}
    assert len(positive)==12
    for idx,row in enumerate(data['stages']):
        q,(u,v)=stages[idx]
        assert (q,u,v)==(row['q'],F(row['u']),F(row['v']))
        old=set()
        keep={(d,low):set() for d,low,sh in remaining}
        inserts={sh:set() for d,low,sh in remaining}
        for i,j in product(range(q),repeat=2):
            x,y=(i+u)/q,(j+v)/q
            ax,ay=24*x,24*y
            assert ax.denominator!=1 and ay.denominator!=1
            assert (ax+ay).denominator!=1 and (ax+2*ay).denominator!=1
            old_dist=[[a*x+b*y-c for a,b,c in p] for p in pieces(F(1,10000))]
            assert all(v!=0 for p in old_dist for v in p)
            if any(min(p)>0 for p in old_dist):
                old.add((i,j))
                for d,low in keep:
                    assert x+y!=F(17,12)-F(d,48)
                    out=not (15<ax<16 and 1<ay<2)
                    if x+y<F(17,12)-F(d,48) and (out or not low):
                        keep[d,low].add((i,j))
            for sh in inserts:
                inside=(any(a<ax<a+1 and b<ay<b+1 for a,b in TILES) if sh=='tiles'
                        else polygon_membership(ax,ay,HULL if sh=='hull' else BOX))
                if inside:
                    inserts[sh].add((i,j))
        cores=[]
        for code in row['cores']:
            val=int(code,16)
            assert 0<val<1<<(q*q)
            pts={divmod(k,q) for k in range(val.bit_length()) if val>>k&1}
            is_core(q,pts)
            cores.append(pts)
        unseen=remaining.copy()
        passed=set()
        for raw,gain,cert in row['answers']:
            key=tuple(raw)
            unseen.remove(key)
            d,low,sh=key
            assert old.isdisjoint(inserts[sh])
            support=keep[d,low]|inserts[sh]
            assert len(support)-len(old)==gain
            if isinstance(cert,int):
                assert 0<=cert<len(cores) and cores[cert]<=support
            else:
                height_check(q,support,cert)
                passed.add(key)
        assert not unseen
        print(q,str(u),str(v),'tested',len(remaining),'survived',len(passed),'positive survivors',len(passed&positive))
        remaining=passed
    assert not remaining and not data['remaining']
    print('PASS. All 30 exchanges are excluded, including all 12 of positive nominal area.')


def continuum(data):
    q=data['q']
    eps=F(data['epsilon'])
    assert q==36 and eps==F(1,24)
    pts=set(map(tuple,data['sites']))
    target=tuple(data['target'])
    assert len(pts)==10 and target==(10,16) and target in pts
    is_core(q,pts)
    labels=data['labels']
    loc=dict(zip(labels,map(tuple,data['sites']),strict=True))
    coeff={p:0 for p in labels}
    for p,(a,b),weight in zip(labels,data['endpoint_pairs'],data['dual_weights'],strict=True):
        assert weight>0 and loc[a]!=loc[b]
        assert all((loc[a][i]+loc[b][i]-2*loc[p][i])%q==0 for i in (0,1))
        coeff[a]+=weight
        coeff[b]+=weight
        coeff[p]-=2*weight
    assert not any(coeff.values())
    scale=data['polygon_denominator']
    W=[(F(x,scale),F(y,scale)) for x,y in data['polygon_vertices']]
    assert area(W)==F(1,3456)
    assert all(F(7,24)<=x<=F(8,24) and F(11,24)<=y<=F(1,2) for x,y in W)
    assert polygon_membership(F(25,84),F(41,88),W) # first 00 site in Claude's list
    rectangles=[]
    for i,j in sorted(pts):
        dx,dy=F(i-target[0],q),F(j-target[1],q)
        vertices=[(x+dx,y+dy) for x,y in W]
        rectangles.append((min(x for x,y in vertices),max(x for x,y in vertices),
                           min(y for x,y in vertices),max(y for x,y in vertices)))
        if (i,j)==target:
            continue
        def throughout(line):
            a,b,c=line
            vals=[a*x+b*y-c for x,y in vertices]
            return min(vals)>=0 and max(vals)>0
        assert all(throughout(k) for k in ((1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1),(-1,-1,-F(4,3))))
        assert any(all(throughout(k) for k in p) for p in pieces(eps))
        assert any(throughout(k) for k in ((-1,0,-F(15,24)),(1,0,F(16,24)),
                                           (0,-1,-F(1,24)),(0,1,F(2,24))))
    for (a,b,c,d),(e,f,g,h) in combinations(rectangles,2):
        assert b<=e or f<=a or d<=g or h<=c
    print('PASS. Ten-row positive integer dual, nine disjoint exterior translates, target area',area(W))


if __name__=='__main__':
    if len(sys.argv)==3:
        first,second=map(Path,sys.argv[1:])
    else:
        first=Path(__file__).with_name('phase5_upper_cluster.json')
        second=Path(__file__).with_name('phase5_upper_cluster_charge.json')
    finite(json.loads(first.read_bytes()))
    continuum(json.loads(second.read_bytes()))
