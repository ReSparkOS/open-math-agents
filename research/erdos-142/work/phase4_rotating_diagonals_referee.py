"""Independent integer-coordinate verifier for rotated diagonal-band exclusions."""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys


def inside(x,y):
    s=x+y
    eps=F(1,10000)
    assert x!=F(1,2) and y!=F(1,2)
    assert s not in (F(2,3),F(7,6),F(7,6)+eps,F(17,12))
    assert 2*x+y!=F(3,2)+eps
    if x>F(1,2) and F(2,3)<s<F(7,6):
        return True
    if not F(7,6)+eps<s<F(17,12):
        return False
    return (x>F(1,2) and y<F(1,2)) or (x<F(1,2) and y>F(1,2) and 2*x+y>F(3,2)+eps)


def direct_cores(q,masks):
    half=q//2
    cores=[]
    for val in masks:
        code=int(val,16)
        assert 0<code<1<<(q*q)
        target={k for k in range(code.bit_length()) if code>>k&1}
        xy={divmod(k,q) for k in target}
        for a,b in {(x%half,y%half) for x,y in xy}:
            assert any((x,y)!=(z:=((2*a-x)%q,(2*b-y)%q)) and z in xy for x,y in xy)
        cores.append(target)
    return cores


def verify_layers(q,pts,cert):
    half=q//2
    h={}
    for idx,layer in enumerate(cert):
        for cell in layer:
            coordinate=divmod(cell,half)
            assert coordinate not in h
            h[coordinate]=3**(len(cert)-idx-1)
    xy={divmod(k,q) for k in pts}
    assert set(h)=={(x%half,y%half) for x,y in xy}
    for (a,b),mid in h.items():
        for x,y in xy:
            z,w=(2*a-x)%q,(2*b-y)%q
            if (z,w) in xy and (x,y)!=(z,w):
                assert h[x%half,y%half]+h[z%half,w%half]>2*mid


def verify(path):
    data=json.loads(path.read_bytes())
    donors=[(-1,0),*product(range(0,8,2),(-2,-1,1,2))]
    edges=(10,15)
    stages=[(q,u,v) for q in (24,48,72) for u,v in ((F(1,7),F(2,11)),(F(5,7),F(7,11)))]
    pending={s+(b,a,w) for s,b,a,w in product(donors,edges,range(24),(1,2,3))}
    observed=0
    for d in data['stages']:
        q,u,v=stages[observed]
        observed+=1
        assert (q,u,v)==(d['q'],F(d['u']),F(d['v']))
        sites=[((i+u)/q,(j+v)/q) for i,j in product(range(q),repeat=2)]
        phase_cells=[int(24*((x+y)%1)) for x,y in sites]
        cols=[int(24*x) for x,y in sites]
        assert all((24*((x+y)%1)).denominator!=1 and (24*x).denominator!=1 for x,y in sites)
        old={}
        extra={}
        bg={k for k,(x,y) in enumerate(sites) if inside(x,y)}
        for a,r in {k[:2] for k in pending}:
            old[a,r]={
                k for k,(x,y) in enumerate(sites)
                if (inside((x-F(r,24))%1,(y+F(r,24))%1)
                    if a>=0 and a<=phase_cells[k]<a+2 else k in bg)}
            assert len(old[a,r])==len(bg)
        for b,a,w in {k[2:] for k in pending}:
            extra[b,a,w]={k for k in range(q*q) if phase_cells[k]==b and (cols[k]-a)%24<w}
            assert not extra[b,a,w]&bg and len(extra[b,a,w])==w*(q//24)**2
        cores=direct_cores(q,d['cores'])
        passing=set()
        need=set(pending)
        for rawkey,cert in d['answers']:
            key=tuple(rawkey)
            need.remove(key)
            pts=old[key[:2]]|extra[key[2:]]
            if isinstance(cert,int):
                assert 0<=cert<len(cores) and cores[cert]<=pts
            else:
                verify_layers(q,pts,cert)
                passing.add(key)
        assert not need
        print(q,str(u),str(v),'tested',len(pending),'passed',len(passing),
              'distinct verified cores',len(cores))
        pending=passing
    assert not pending and not data['surviving']
    print('PASS. Every physical proposal has a verified core on an open set of grid phases.')


if __name__=='__main__':
    verify(Path(sys.argv[1]))
