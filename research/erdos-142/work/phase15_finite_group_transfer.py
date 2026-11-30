"""Integer rounding thresholds and an explicit 19-by-19 product alphabet."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, isqrt


OLD=F(7,24)
SEVEN=F(17164320660371,58500000000000)
EIGHT=F(6937277575883,23625000000000)


def primes_through(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]


def thresholds():
    assert 19**2*(SEVEN-OLD)<F(17,24)<23**2*(SEVEN-OLD)
    assert 17**2*(EIGHT-OLD)<F(17,24)<19**2*(EIGHT-OLD)
    assert 66**2*(EIGHT-SEVEN)>1
    assert {r*r%24 for r in [1,5,7,11,13,17,19,23]}=={1}
    small=[]
    for p in primes_through(67):
        b,s,e=(ceil(w*p*p) for w in (OLD,SEVEN,EIGHT))
        assert (s>b)==(p>=23) and (e>b)==(p>=19)
        assert (e>s)==(p in (19,31) or p>=59)
        small.append((p,b,s,e))
    print('rounded planar alphabet counts (p, Hunter, seven, eight)')
    for row in small:
        print(*row)


def clip(points,a,b,c):
    result=[]
    for first,second in zip(points,points[1:]+points[:1]):
        x,y=first;u,v=second
        low=a*x+b*y-c; high=a*u+b*v-c
        if low>=0:result.append(first)
        if low*high<0:
            ratio=low/(low-high)
            result.append((x+ratio*(u-x),y+ratio*(v-y)))
    if len(set(result))<3:return []
    signed=sum(x*v-y*u for (x,y),(u,v) in zip(result,result[1:]+result[:1]))
    return result if signed>0 else []


def published_grid():
    p=19;half=F(1,2)
    # Union of Definition 4.1 for epsilon>0. The lower bounds shifted by
    # epsilon become strict at epsilon=0. The printed upper bounds stay closed.
    def inside(x,y):
        s=x+y
        return ((x>=half and F(2,3)<s<=F(7,6))
                or (F(7,6)<s<=F(17,12) and
                    (x>=half>y or (x<half<=y and x+s>F(3,2)))))
    coordinates=[(1,0,half),(0,1,half),(1,1,F(2,3)),(1,1,F(7,6)),
                 (1,1,F(17,12)),(2,1,F(3,2))]
    regions=[[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]]
    for a,b,c in coordinates:
        for t in range(a+b):
            offset=p*c%1+t
            if not 0<offset<a+b:continue
            regions=[new for cell in regions for sign in (1,-1)
                     if (new:=clip(cell,sign*a,sign*b,sign*offset))]
    phases=set()
    for points in regions:
        phases.add((sum(x for x,y in points)/len(points),sum(y for x,y in points)/len(points)))
        for (x,y),(u,v) in zip(points,points[1:]+points[:1]):
            phases.add((x%1,y%1));phases.add(((x+u)/2%1,(y+v)/2%1))
    counts={(u,v):sum(inside((i+u)/p,(j+v)/p) for i,j in product(range(p),repeat=2))
            for u,v in phases}
    assert len(regions)==23 and len(phases)==88 and max(counts.values())==113
    assert counts[F(11,12),F(0)]==113
    print('published 19-grid supremum over shifts and positive epsilon:',max(counts.values()),
          'from',len(regions),'chambers and',len(phases),'test phases incl. boundaries')


def physical_piece(x,y):
    """Disjoint open pieces, directly from RefinedRowGeometry, SevenRowGeometry, EightTileArea."""
    eps=F(1,10**6);half=F(1,2);s=x+y
    if not (0<x<1 and 0<y<1):
        return None
    if s<F(5,4):
        if x>half and F(2,3)<s<F(7,6):
            return 0
        if x>half>y and s>F(7,6)+eps:
            return 1
        if x<half<y and s>F(7,6)+eps and x+s>F(3,2)+eps:
            return 2
    xx,yy=int(2*x),int(2*y)
    wx,wy=2*x-xx,2*y-yy
    a,b=1-wx,1-wy
    n=half-a-b
    if 0<wx<1 and 0<wy<1 and F(1,60000)<n<F(1,3):
        if (xx,yy)==(1,0):return 3
        if (xx,yy)==(0,1):return 4
        if (xx,yy)==(0,0):
            if a>F(1,100) and n>F(1,3)-F(7,25)*a:return 5
            if (F(9,50)<a<F(121,400) and 0<b<F(143,2000)-a/5
                and b<F(121,1000)-2*a/5 and F(1,6)-F(18,25)*a<b):return 6
    if (-F(31,50)*x+F(2189,3000)<y<-F(18,25)*x+F(233,300)
        and y<-x/5+F(2257,4000)):return 7
    return None


def discrete_certificate():
    p=19
    counts=Counter()
    points=set()
    for i,j in product(range(p),repeat=2):
        k=physical_piece((i+F(13,18))/p,(j+F(2,18))/p)
        if k is not None:
            counts[k]+=1;points.add((i,j))
    assert [counts[k] for k in range(8)]==[79,6,4,14,10,0,0,1]
    triples={m:[] for m in points}
    for m in points:
        for x in points:
            z=((2*m[0]-x[0])%p,(2*m[1]-x[1])%p)
            if x<z and z in points:triples[m].append((x,z))
    active=points.copy();levels=[]
    while active:
        exposed={m for m in active if not any(x in active and z in active for x,z in triples[m])}
        assert exposed
        active-=exposed
        levels.append(exposed)
    height={}
    for layer in reversed(levels):
        value=0
        for m in height:
            for x,z in triples[m]:
                if x in layer and z in layer:
                    value=max(value,height[m]+1)
                elif x in layer and z in height:
                    value=max(value,2*height[m]+1-height[z])
                elif z in layer and x in height:
                    value=max(value,2*height[m]+1-height[x])
        height.update(dict.fromkeys(layer,value))
    assert all(height[x]+height[z]>=2*height[m]+1 for m in points for x,z in triples[m])
    assert len(height)==114
    # Compute the greatest feasible integer function that never exceeds zero.
    # The shifted verified height is a pointwise lower bound on every iterate.
    limit=max(height.values())
    u=dict.fromkeys(points,0)
    while True:
        changed=False
        for m in sorted(points):
            value=min([u[m]]+[(u[x]+u[z]-1)//2 for x,z in triples[m]])
            if value<u[m]:
                assert value>=-limit
                u[m]=value;changed=True
        if not changed:break
    low=min(u.values())
    height={m:v-low for m,v in u.items()}
    assert max(u.values())==0
    assert all(height[x]+height[z]>=2*height[m]+1 for m in points for x,z in triples[m])
    avg=F(sum(height.values()),114)
    variance=F(sum(h*h for h in height.values()),114)-avg*avg
    assert sum(map(len,triples.values()))==1804
    assert max(height.values())==559 and variance==F(109549433,12996)
    print('19-grid counts by physical polygon:',[counts[k] for k in range(8)])
    print('number of nonconstant unordered-endpoint midpoint rows:',sum(map(len,triples.values())))
    print('integer height range:',min(height.values()),max(height.values()),'variance:',variance)


if __name__=='__main__':
    assert __debug__
    thresholds()
    published_grid()
    discrete_certificate()
