"""Generate a common-translation one-for-one deletion certificate on an interior tile."""
from fractions import Fraction as F
from itertools import product
import random
import json
from pathlib import Path
import sys
from phase3_orbit_local import Section
from phase3_patch_coupled import peel

Q=36
U,V=F(5,7),F(7,11)
R=F(1,288)
EPS=F(1,24)
TARGET=(10,16)


def safe(x,y):
    xl,xh,yl,yh=x-R,x+R,y-R,y+R
    if min(xl,yl)<=0 or max(xh,yh)>=1 or xh+yh>=F(4,3):
        return False
    if not (xh<F(15,24) or xl>F(16,24) or yh<F(1,24) or yl>F(2,24)):
        return False
    low,high=xl+yl,xh+yh
    if xl>F(1,2) and F(2,3)<low and high<F(7,6):
        return True
    if not F(7,6)+EPS<low or high>=F(17,12):
        return False
    return (xl>F(1,2) and yh<F(1,2)) or (xh<F(1,2) and yl>F(1,2) and 2*xl+yl>F(3,2)+EPS)


def make():
    g=Section(Q)
    old=sum(1<<(i*Q+j) for i,j in product(range(Q),repeat=2)
            if safe((i+U)/Q,(j+V)/Q))
    bit=1<<(TARGET[0]*Q+TARGET[1])
    assert not old&bit
    core=peel(g,old|bit)[0]
    assert core and core&bit
    best=core
    for seed in range(15):
        keys=[k for k in range(Q*Q) if 1<<k&core]
        random.Random(seed).shuffle(keys)
        trial=core
        for k in keys:
            if trial&(1<<k) and (1<<k)!=bit:
                reduced=peel(g,trial&~(1<<k))[0]
                if reduced:
                    trial=reduced
        assert trial&bit
        if trial.bit_count()<best.bit_count():
            best=trial
    sites=[divmod(k,Q) for k in range(Q*Q) if best>>k&1]
    print('core points',len(sites),'radius',R,'area',4*R**2)
    return dict(q=Q,phase=[str(U),str(V)],epsilon=str(EPS),radius=str(R),
                target=TARGET,sites=sites,polygon_denominator=72,
                polygon_vertices=[[21,33],[23,33],[22,34],[21,34]],
                labels="PABCDEFGHI",endpoint_pairs=["FG","FG","PC","PE","BE","CI","DH","AB","PC","BC"],
                dual_weights=[3,1,2,3,1,2,2,2,1,1])


if __name__=='__main__':
    Path(sys.argv[1]).write_text(json.dumps(make(),separators=(',',':'))+'\n',encoding='utf8')
