"""Exact verification of the uniform empty-diagonal-band obstruction.

Standard library only. The initial 36-grid is independent of the earlier
NumPy empty-band check. The final certificate checks affine inequalities on
the three parameter prisms and constructs sample cores of increasing order.
"""
from fractions import Fraction as F
from itertools import product


POLYGONS=(
    ((1,0,F(1,2)),(1,1,F(2,3)),(-1,-1,-F(7,6))),
    ((1,0,F(1,2)),(0,-1,-F(1,2)),(1,1,F(7,6)),(-1,-1,-F(17,12))),
    ((-1,0,-F(1,2)),(0,1,F(1,2)),(1,1,F(7,6)),(-1,-1,-F(17,12)),(2,1,F(3,2))))


def inside(x,y):
    return any(all(a*x+b*y>c for a,b,c in piece) for piece in POLYGONS)


def finite_band():
    q=36
    n=q//2
    coords=list(product(range(q),repeat=2))
    fibers=[sum(1<<((a+i*n)*q+b+j*n) for i,j in product(range(2),repeat=2))
            for a,b in product(range(n),repeat=2)]
    # Endpoint pairs for each midpoint class, encoded as point masks.
    rows=[[(1<<(x*q+y))|(1<<(z*q+w)) for x,y in coords
           if (x,y)<(zw:=((2*a-x)%q,(2*b-y)%q)) for z,w in (zw,)]
          for a,b in product(range(n),repeat=2)]
    def obstructed(bits):
        while bits:
            removed=0
            for mask,pairs in zip(fibers,rows):
                if bits&mask and not any(bits&p==p for p in pairs):
                    removed|=bits&mask
            if not removed:
                return True
            bits^=removed
        return False
    count=0
    residual=[]
    for k,(u,v) in enumerate(((1,2),(3,2),(3,4),(5,4))):
        pts=[(F(6*i+u,6*q),F(6*j+v,6*q)) for i,j in coords]
        bits=sum(1<<i for i,(x,y) in enumerate(pts) if inside(x,y))
        for i,(x,y) in enumerate(pts):
            c=(x+y)%1
            if not F(5,12)<c<F(2,3):
                continue
            if F(1,2)<x<F(11,12) or F(1,6)<y<F(5,12):
                continue
            count+=1
            if not obstructed(bits|(1<<i)):
                residual.append((*coords[i],k))
    assert residual==[(17,5,2),(17,5,3)]
    print('PASS. 36-grid,',count,'uncleared mesh triangles; two survivors',residual)


def check_prisms():
    corners=((F(0),F(0)),(F(1,36),F(0)),(F(0),F(1,36)))
    box=((1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1))
    # Each row gives t endpoints affine in u,v, the coordinate representative
    # shifts, and the published polygon containing the entire prism interior.
    panels=(
        (lambda u,v:F(1,4)-u-v,lambda u,v:F(1,4)+u/2,0,1,1),
        (lambda u,v:F(2,5),lambda u,v:F(1,2)-u-v,-1,2,2),
        (lambda u,v:F(1,2)+u/2,lambda u,v:F(71,100),-1,2,0))
    for low,high,rx,ry,pid in panels:
        for a,b,c in box+POLYGONS[pid]:
            vals=[]
            for u,v in corners:
                for t in (low(u,v),high(u,v)):
                    x=F(1,2)-u+2*t+rx
                    y=F(1,6)-v-3*t+ry
                    vals.append(a*x+b*y-c)
            assert min(vals)>=0 and max(vals)>0
        # The outer two fixed t faces are also occupied for interior (u,v).
        fixed=low if pid==2 else high if pid==0 else None
        if fixed:
            for a,b,c in box+POLYGONS[pid]:
                vs=[a*(F(1,2)-u+2*fixed(u,v)+rx)+b*(F(1,6)-v-3*fixed(u,v)+ry)-c for u,v in corners]
                assert min(vs)>=0 and max(vs)>0
    print('PASS. All three line-section prisms, with the two fixed endpoint faces.')


def sample_core(u,v):
    s=u+v
    assert u>0 and v>0 and s<F(1,36)
    q=100*(int(4/s/100)+4)
    h=int(q*(F(1,4)-s/2))
    if F(h,q)>=F(1,4)-s/2:
        h-=1
    assert F(1,4)-s<F(h,q)<F(1,4)-s/2
    lo,hi=2*q//5,71*q//100
    gaplo,gaphi=F(1,2)-s,F(1,2)+u/2
    core={i for i in range(lo,hi+1) if not gaplo<=F(i,q)<=gaphi}|{0,h}
    for i in sorted(core):
        if i==0: a,b=45*q//100,55*q//100
        elif i==h: a,b=0,2*h
        elif i==lo: a,b=h,2*lo-h
        elif i==hi: a,b=0,2*hi-q
        elif i-1 in core and i+1 in core: a,b=i-1,i+1
        else: a,b=i-q//20,i+q//20
        assert a!=b and (a+b-2*i)%q==0 and a in core and b in core
        if i:
            t=F(i,q)
            assert inside((F(1,2)-u+2*t)%1,(F(1,6)-v-3*t)%1)
    print('PASS. u,v',u,v,'finite cyclic certificate size',len(core),'grid order',q)


if __name__=='__main__':
    check_prisms()
    finite_band()
    for u,v in ((F(1,100),F(1,60)),(F(1,60),F(1,100)),(F(1,120),F(1,120)),(F(1,1000),F(1,2000))):
        sample_core(u,v)
