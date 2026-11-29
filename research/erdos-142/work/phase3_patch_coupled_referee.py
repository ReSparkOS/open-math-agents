"""Check every supplied core and height on the coupled-swap finite pilots.

Requires Python 3.9+ with standard library only. No solver, producer, or
project module is imported. The coordinates are read directly on the torus.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys


def belongs(x,y,eps):
    s=x+y
    if x>=F(1,2) and F(2,3)<s<=F(7,6):
        return True
    high_strip=F(7,6)+eps<s<=F(17,12)
    if x>=F(1,2) and y<F(1,2):
        return high_strip
    if x<F(1,2) and y>=F(1,2):
        return high_strip and 2*x+y>F(3,2)+eps
    return False


def check(path):
    data=json.loads(path.read_bytes())
    expected={(q,F(1,7),F(2,11),shape) for q in (24,36,48)
              for shape in ('full','left','right')}
    expected.update((q,F(1,100),F(49,50),'full') for q in (12,24,36,48))
    reports=[]
    totals=Counter()
    for entry in data:
        q=entry['q']
        n=q//2
        u,v=map(F,entry['phase'])
        shape=entry['shape']
        expected.remove((q,u,v,shape))
        eps=F(entry['epsilon'])
        assert eps==F(1,10000)
        base={(i,j) for i,j in product(range(q),repeat=2)
              if belongs((i+u)/q,(j+v)/q,eps)}
        ref={(i,j):[(x,y,(2*i-x)%q,(2*j-y)%q) for x,y in product(range(q),repeat=2)
                      if (x,y)<((2*i-x)%q,(2*j-y)%q)]
             for i,j in product(range(n),repeat=2)}
        cases=set(product(range(1,q//6+1),repeat=2))
        blocked,best,largest_cap=0,0,0
        for row in entry['cases']:
            width,depth=row['width'],row['depth']
            cases.remove((width,depth))
            pts=set(base)
            for i,j in product(range(n),repeat=2):
                a,b=(i+u)/q,(j+v)/q
                t=a+b
                if not (a<F(width,q) and F(1,6)-F(depth,q)<=t<F(1,6)):
                    continue
                if shape=='left' and not a<(F(1,6)-b)/2:
                    continue
                if shape=='right' and not a>(F(1,6)-b)/2:
                    continue
                pts.remove((i+n,j+n))
                assert (i,j) not in pts and (i+n,j) not in pts
                pts.update(((i,j),(i+n,j)))
            gain=len(pts)-len(base)
            assert gain==row['gain']
            if 'core' in row:
                blocked+=1
                code=int(row['core'],16)
                assert 0<code<1<<(q*q)
                core={divmod(k,q) for k in range(code.bit_length()) if code>>k&1}
                assert core<=pts
                for c in {(x%n,y%n) for x,y in core}:
                    assert any((x,y) in core and (z,w) in core for x,y,z,w in ref[c])
            else:
                layers=row['descending_layers']
                h={}
                for layer,classes in enumerate(layers):
                    for k in classes:
                        c=divmod(k,n)
                        assert c not in h
                        h[c]=3**(len(layers)-1-layer)
                assert set(h)=={(x%n,y%n) for x,y in pts}
                for c,mid in h.items():
                    for x,y,z,w in ref[c]:
                        if (x,y) in pts and (z,w) in pts:
                            assert h[x%n,y%n]+h[z%n,w%n]>2*mid
                largest_cap=max(largest_cap,max(h.values()))
                best=max(best,gain)
        assert not cases
        totals['blocked']+=blocked
        totals['heights']+=len(entry['cases'])-blocked
        reports.append((q,shape,str(u),str(v),blocked,len(entry['cases']),str(F(best,q*q)),largest_cap))
    assert not expected
    for q,shape,u,v,blocked,count,gain,cap in reports:
        print(f'q={q} phase=({u},{v}) {shape}: blocked {blocked}/{count}; best gain {gain}; maximal witnessed cap {cap}')
    print('PASS',dict(totals))


if __name__=='__main__':
    check(Path(sys.argv[1]))
