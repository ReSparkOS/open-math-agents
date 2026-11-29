"""Export the exact trim-1/60 narrow-layer footprint for the board's peeling test."""
from fractions import Fraction as F
from itertools import product
import json
from math import gcd, lcm
from pathlib import Path

from phase8_shortened_interval_gluing import sumset_holes
from torus_polygons import area, scale, source_regions


def prism(poly, zmin, zmax):
    planes = []
    for (x,y),(a,b) in zip(poly,poly[1:]+poly[:1]):
        h, k = y-b, a-x
        c = h*x+k*y
        den = lcm(h.denominator, k.denominator, c.denominator)
        line = [int(h*den), int(k*den), 0, int(c*den)]
        g = gcd(*line)
        planes.append([i//g for i in line])
    planes += [[0,0,zmin.denominator,zmin.numerator],
               [0,0,-zmax.denominator,-zmax.numerator]]
    return {'planes': planes}


def footprint():
    tile = source_regions(eps=F(1,60))
    prisms = [(p,F(0),F(1,2)) for p in tile]
    for hole in sumset_holes(tile):
        for i,j in product(range(2),repeat=2):
            prisms.append((scale(hole,F(1,2),(F(i,2),F(j,2))),F(2,3),F(5,6)))
    volume = sum(area(p)*(b-a) for p,a,b in prisms)
    assert volume == F(12227,86400)
    return {'description':'Open footprint only for height-free peeling, message 0094.',
            'pieces':[prism(*p) for p in prisms]}, volume


if __name__ == '__main__':
    data, volume = footprint()
    path = Path(__file__).with_name('phase9_gluing_60.json')
    path.write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    print(len(data['pieces']), 'prisms, volume', volume)
