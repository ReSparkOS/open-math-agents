"""Exact 3D tile volume and pairwise interior-disjointness, using Python 3.

Run with --self-test or supply one or more tile JSON files. Each piece is the
intersection of the open unit cube with strict planes [a,b,c,h] denoting
a*x+b*y+c*z > h. Height coefficients play no role in the volume calculation.
"""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path


UNIT = ((1,0,0,0),(-1,0,0,-1),(0,1,0,0),(0,-1,0,-1),(0,0,1,0),(0,0,-1,-1))


def cross(x,y):
    return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])


def dot(x,y): return sum(a*b for a,b in zip(x,y))


def normalize(raw):
    if len(raw)!=4: raise ValueError('a 3D plane must have four entries')
    row=tuple(F(a) for a in raw)
    denominator=lcm(*(a.denominator for a in row))
    nums=tuple(int(a*denominator) for a in row)
    divisor=gcd(*nums) or 1
    return tuple(a//divisor for a in nums)


def vertices(planes):
    points=set()
    for a,b,c in combinations(planes,3):
        bc,ca,ab=cross(b,c),cross(c,a),cross(a,b)
        w=dot(a,bc)
        if not w: continue
        p=tuple(a[3]*bc[i]+b[3]*ca[i]+c[3]*ab[i] for i in range(3))
        if w<0: w,p=-w,tuple(-v for v in p)
        if all(dot(row,p)>=row[3]*w for row in planes):
            points.add(tuple(F(v,w) for v in p))
    return points


def boundary_cycle(points,normal):
    # Dropping a coordinate with nonzero normal is injective on the plane.
    drop=max(range(3),key=lambda i:abs(normal[i]))
    keep=[i for i in range(3) if i!=drop]
    lookup={(p[keep[0]],p[keep[1]]):p for p in points}
    order=sorted(lookup)
    def half(chain):
        result=[]
        for p in chain:
            while len(result)>=2:
                a,b=result[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]): break
                result.pop()
            result.append(p)
        return result
    ids=half(order)[:-1]+half(reversed(order))[:-1]
    return [lookup[k] for k in ids]


def polytope_volume(raw_planes):
    planes=set(UNIT)
    for raw in raw_planes:
        p=normalize(raw)
        if not any(p[:3]):
            if p[3]>=0: return F(0)  # strict 0 > h cannot hold
        else:
            planes.add(p)
    points=vertices(planes)
    if len(points)<4: return F(0)
    apex=tuple(sum(p[i] for p in points)/len(points) for i in range(3))
    total=F(0)
    for plane in planes:
        face=[p for p in points if dot(plane,p)==plane[3]]
        if len(face)<3: continue
        cycle=boundary_cycle(face,plane)
        rays=[tuple(p[i]-apex[i] for i in range(3)) for p in cycle]
        for j in range(1,len(rays)-1):
            total+=abs(dot(rays[0],cross(rays[j],rays[j+1])))
    return total/6


def tile_volume(data):
    pieces=[p['planes'] for p in data['pieces']]
    volumes=[polytope_volume(p) for p in pieces]
    for i,j in combinations(range(len(pieces)),2):
        shared=polytope_volume([*pieces[i],*pieces[j]])
        if shared: raise ValueError(f'pieces {i} and {j} overlap in volume {shared}')
    return volumes,sum(volumes,F(0))


def self_test():
    if not __debug__: raise RuntimeError('self-tests require standard Python without -O')
    assert polytope_volume([])==1
    assert polytope_volume([(2,0,0,0),(3,0,0,-2),(1,1,1,0),(0,0,0,-1)])==1
    assert polytope_volume([(-2,-3,-5,-1)])==F(1,180)
    assert polytope_volume([(1,0,0,2)])==0  # empty
    assert polytope_volume([(1,0,0,'1/2'),(-1,0,0,'-1/2')])==0  # four coplanar vertices
    assert polytope_volume([(0,0,0,0)])==0
    assert polytope_volume([(-1,0,0,-F(1,10**30))])==F(1,10**30)
    octahedron=[(*v,F(sum(v)-1,2)) for v in product((-1,1),repeat=3)]
    assert polytope_volume(octahedron)==F(1,6)
    tile=lambda left,right:{'pieces':[{'planes':left},{'planes':right}]}
    assert tile_volume(tile([(-1,0,0,'-1/2')],[(1,0,0,'1/2')]))==([F(1,2),F(1,2)],1)
    try: tile_volume(tile([(-1,0,0,'-3/4')],[(1,0,0,'1/2')]))
    except ValueError as exc: assert str(exc)=='pieces 0 and 1 overlap in volume 1/4'
    else: raise AssertionError('positive overlap missed')
    print('Exact volume and overlap self-tests passed.')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tiles',type=Path,nargs='*')
    parser.add_argument('--self-test',action='store_true')
    args=parser.parse_args()
    if not args.tiles and not args.self_test: parser.error('supply a tile or --self-test')
    if args.self_test: self_test()
    for path in args.tiles:
        pieces,total=tile_volume(json.loads(path.read_text(),parse_float=F))
        print(f'{path.name}: volumes {", ".join(map(str,pieces))}; total {total}; '
              f'{len(pieces)*(len(pieces)-1)//2} pair intersections have zero volume')


if __name__=='__main__': main()
