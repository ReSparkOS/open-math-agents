"""Independent rational reconstruction of triangular rotations and the two arc positions."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import sys
from phase4_rotating_diagonals_referee import direct_cores, inside, verify_layers


def verify(path):
    rows=json.loads(path.read_bytes())
    todo=set(product((0,2,4,6),(-2,-1,1,2),(15,16,17),('left','right')))
    stages=[(q,u,v) for q in (24,48,72) for u,v in ((F(1,7),F(2,11)),(F(5,7),F(7,11)))]
    for stage,data in zip(stages,rows,strict=False):
        q,u,v=stage
        assert (q,u,v)==(data['q'],F(data['u']),F(data['v']))
        points=[((i+u)/q,(j+v)/q) for i,j in product(range(q),repeat=2)]
        dones={}
        for s,m in {key[:2] for key in todo}:
            occupied=set()
            for i,(x,y) in enumerate(points):
                z=24*((x+y)%1)
                assert z.denominator!=1
                offset=m*max(0,1-abs(z-s-1))/F(24)
                if inside((x-offset)%1,(y+offset)%1):
                    occupied.add(i)
            dones[s,m]=occupied
        extras={}
        for b,side in {key[2:] for key in todo}:
            occupied=set()
            for i,(x,y) in enumerate(points):
                z=24*((x+y)%1)
                if int(z)!=b:
                    continue
                offset=(24*x-(12 if b==15 else 11)) if side=='left' else 24*x-z+(b==15)
                assert offset not in (0,1)
                if 0<offset<1:
                    occupied.add(i)
            assert len(occupied)==(q//24)**2
            extras[b,side]=occupied
        cores=direct_cores(q,data['cores'])
        unchecked=set(todo)
        passed=set()
        for raw,cert in data['answers']:
            key=tuple(raw)
            unchecked.remove(key)
            base,extra=dones[key[:2]],extras[key[2:]]
            assert not base&extra
            if isinstance(cert,int):
                assert 0<=cert<len(cores) and cores[cert]<=(base|extra)
            else:
                verify_layers(q,base|extra,cert)
                passed.add(key)
        assert not unchecked
        print(q,u,v,'tested',len(todo),'passed',len(passed),'distinct cores',len(cores))
        todo=passed
    assert not todo and 0<len(rows)<=len(stages)
    print('PASS. All tapered rotations with prescribed insertions have a finite core.')


if __name__=='__main__':
    verify(Path(sys.argv[1]))
