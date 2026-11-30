"""Replay a list of rectangular translation obstructions without rerunning its search.

Usage: python work/phase29_cover_referee.py work/phase29_cover192.json
Standard library only. Without use_zero the permitted support uses only the
old polygons and both odd sheets. With use_zero it also retains the original
curved zero sheet, verified by polynomial inequalities over whole rectangles.
"""
import argparse,json
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from functools import lru_cache
from math import lcm
from pathlib import Path

e=Q(1,10**9);L=Q(7,12);h=Q(1,4);H=Q(3,8)
delta=Q(3,67); T=Q(1,12)+2*e-delta
half=Q(1,2)


def pieces():
    # Triples stand for u*x+v*y>c in ordinary physical coordinates.
    unit=[(1,0,0),(0,1,0),(-1,0,-1),(0,-1,-1)]
    old=unit+[(-1,-1,-Q(29,24))]
    yield old+[(1,0,half),(1,1,L),(-1,-1,-Q(13,12)),(2,1,half+L+delta)]
    yield old+[(1,0,half),(0,-1,-half+2*e),(1,1,Q(13,12)+e)]
    yield old+[(-1,0,-half),(0,1,half),(1,1,Q(13,12)+e),(2,1,Q(3,2)-e)]
    for i,j in ((1,0),(0,1)):
        c=2-L+i+j
        strip=unit+[(2,0,half+i),(-2,0,-1-i),(2,2,e+c),(-2,-2,-H-c),(0,-2,-1-j)]
        yield strip+[(-2,-2,-h-c)]
        yield strip+[(-4,-2,T-h-c-1-i)]


@lru_cache(None)
def setup(size,m):
    D=lcm(4*size,24,m,67,10**9)
    ds=D//(4*size)
    def integer(t):
        out=D*Q(t)
        assert out.denominator==1
        return out.numerator
    polys=[[(u,v,integer(c)+(abs(v-u)+abs(v))*ds) for u,v,c in poly] for poly in pieces()]
    return D,ds,polys


@lru_cache(maxsize=32768)
def score_branches(D,al,ah):
    # Breakpoints of R(a/2), with integer x=a*D. The pair (k,b) gives
    # 2*D*R(a/2)=k*x+b. Returned intervals are closed.
    t=int(T*D); hD=D//4; cap=3*D//8; lD=7*D//12
    segments=[(0,2*t,0,2*hD),(2*t,2*(t+cap-hD),1,2*(hD-t)),
              (2*(t+cap-hD),2*(lD-cap),0,2*cap),(2*(lD-cap),D,-1,2*lD)]
    return [(max(al,l),min(ah,r),k,b) for l,r,k,b in segments if max(al,l)<=min(ah,r)]


def accepts_floor(D,al,ah,nl):
    # For level ≥nl/D, it suffices to check the hardest case, the lowest level.
    # Its numerator is a quadratic after multiplying by the positive pole.
    S=10**9; pole=7*D//12-D//S
    for l,r,k,b in score_branches(D,al,ah):
        A=(S+1)*k
        B=-S*nl-(S+1)*(k*pole-b)
        C=2*S*pole*nl-(S+1)*b*pole
        if (A*l+B)*l+C<=0 or (A*r+B)*r+C<=0:
            return False
        if A>0 and 2*A*l < -B < 2*A*r and 4*A*C<=B*B:
            return False
    return True


def occupied(size,m,i,j,use_zero):
    # If (a,n) varies over a box centered at (a*,n*), the half-width
    # of u*x+v*y about its physical center is (|v-u|+|v|)/(4*size).
    D,ds,polys=setup(size,m)
    cx=D//2-(2*i+1)*ds
    cy=5*(D//24)+(2*i+2*j+2)*ds
    X=[(cx+k*(D//m))%D for k in range(m)]
    Y=[(cy+k*(D//m))%D for k in range(m)]
    rows=[0]*m
    etrim=D//10**9; lD=7*D//12; hD=D//4; tail=int(T*D)-hD
    for k,x in enumerate(X):
        # Unit halfplanes also exclude nonconstant carries automatically.
        for poly in polys:
            bot=-1; top=D
            for u,v,w in poly:
                diff=w-u*x
                if v>0:
                    bot=max(bot,diff//v)
                elif v<0:
                    top=min(top,-((-diff)//v))
                elif diff>=0:
                    break
            else:
                for z,y in enumerate(Y):
                    if bot<y<top:rows[k]|=1<<z
        if use_zero:
            al=D-2*x-2*ds; ah=al+4*ds
            if not 0<al<ah<D//2:continue
            for z,y in enumerate(Y):
                nl=2*(x+y)-17*D//12-2*ds; nh=nl+4*ds
                if not (etrim<nl and nh<3*D//8 and ah+nh<lD and (nh<hD or al>nh+tail)):
                    continue
                if accepts_floor(D,al,ah,nl):rows[k]|=1<<z
    rows[0]|=1
    return rows


def reverse_row(bits,m):
    if not bits:return 0
    return (((int(f'{bits:0{m}b}'[::-1],2)<<1) & ((1<<m)-1)) | (bits&1))


def obstruction(rows):
    # For center (r,c), row x of the candidate endpoint set must intersect
    # the reflection of row 2r-x in column 2c. Dropping fixed points of the
    # reflection eliminates pairs consisting of the same physical site.
    m=len(rows); allbits=(1<<m)-1
    unfixed=[sum(1<<i for i in range(m) if 2*i%m!=j) for j in range(m)]
    while rows[0]&1:
        rev=[reverse_row(v,m) for v in rows]
        def matches(r,c):
            for x,active in enumerate(rows):
                target=(2*r-x)%m; s=2*c%m
                B=rev[target]
                hit=active&(((B<<s)&allbits)|(B>>(m-s)))
                if x==target:hit&=unfixed[s]
                if hit:return True
            return False
        nxt=[]
        for r,bits in enumerate(rows):
            new=0
            while bits:
                bit=bits & -bits
                if matches(r,bit.bit_length()-1):new|=bit
                bits^=bit
            nxt.append(new)
        if nxt==rows:return sum(x.bit_count() for x in rows)
        rows=nxt
    return 0


def clipped_area(poly,inequalities):
    # Clip the closed box against linear facets in (a,n); boundary lines
    # have zero area. The polygon orientation of the box is positive.
    for A,B,C in inequalities:
        if not poly:return Q(0)
        result=[]
        for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]):
            f=A*x+B*y-C; g=A*u+B*v-C
            if f>=0:result.append((x,y))
            if f*g<0:
                t=f/(f-g)
                result.append((x+t*(u-x),y+t*(v-y)))
        poly=result
    return sum(x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]))/2 if poly else Q(0)


def old_exclusion(poly):
    three=[(0,1,e),(0,-1,-Q(1,24)),(1,-1,half+2*e-delta),(-1,0,-half)]
    five=[(1,0,Q(1,5)),(-1,0,-Q(2,5)),(0,1,e),(0,-1,-Q(7,40))]
    return (clipped_area(poly,three)+clipped_area(poly,five+[(0,-1,-Q(1,20))])+
            clipped_area(poly,five+[(0,1,Q(1,20)),(1,-1,Q(3,20)+T)]))


def raw_ceiling():
    breaks=[L,L+delta,Q(1),Q(13,12)]
    low=sum((r-l)*(min(1,(r+l)/2)-max(half,half+delta+L-(r+l)/2)) for l,r in zip(breaks,breaks[1:]))
    upper=(Q(29,24)-Q(13,12)-e)*(half-e)
    points=[0,T,T+H-h,L-H,half]
    odd=sum((r-l)*(min(L-(r+l)/2,H,max(h,h+(r+l)/2-T))-e) for l,r in zip(points,points[1:]))
    return low+upper+3*odd/4


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('json_file',type=Path)
    args=parser.parse_args()
    raw=args.json_file.read_bytes()
    data=json.loads(raw); s=data['size']
    use_zero=data.get('use_zero',False)
    assert type(use_zero)==bool
    assert type(s)==int and s>0
    keys=set(); used=Counter(); not_prior=0; overlap=Q(0); mincore=None
    for i,j,m in data['boxes']:
        assert all(type(x)==int for x in (i,j,m)) and m in data['orders'] and m>1
        assert (i,j) not in keys;keys.add((i,j))
        a,b,n,v=map(lambda x:Q(x,s),(i,i+1,j,j+1))
        assert 0<=a<b<=half and e<=n<v<=H and b+v<=L and (v<=h or a>=v+T-h)
        cc=obstruction(occupied(s,m,i,j,use_zero))
        assert cc,(i,j,m,'no obstruction')
        mincore=cc if mincore is None else min(mincore,cc)
        used[m]+=1
        piece=old_exclusion([(a,n),(b,n),(b,v),(a,v)])/4
        overlap+=piece;not_prior+=piece==0
    covered=Q(len(keys),4*s*s); incremental=covered-overlap
    original=old_exclusion([(Q(0),Q(0)),(half,Q(0)),(half,H),(Q(0),H)])/4
    ceiling=raw_ceiling()-original-incremental
    print('verified JSON SHA256',sha256(raw).hexdigest())
    print('verified core-bearing boxes',len(keys),'size',s,'physical union area',covered)
    print('whole boxes outside prior excluded patches',not_prior,'area',Q(not_prior,4*s*s))
    print('new excluded area counting partially overlapping boxes exactly',incremental)
    print('raw ceiling',raw_ceiling(),'union with earlier two patches',original+incremental)
    scope='old, both odd and the full original zero sheet' if use_zero else 'old polygons and both odd sheets'
    print('ceiling retaining',scope,ceiling,'upper trillionths',-int(-ceiling*10**12//1))
    print('witness orders',dict(sorted(used.items())),'minimum surviving site count',mincore)


if __name__=='__main__':
    main()
