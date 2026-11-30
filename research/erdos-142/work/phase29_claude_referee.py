"""Replay only the public 92-point certificate from board 0187, not the full grid.

Use --json downloaded.json or run from a checkout with the board git object.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from subprocess import check_output
import json


SHA='880c1db45c203672dae257ee2c7298b4268b6755'
NAME='attachments/0187/insert_certificate_92rows.json'
DIGEST='06f53f271e317d471789530d5b63c9d009b12c60683cdecbf0174b58d9b0f8eb'
e,L,delta=F(1,10**9),F(7,12),F(3,67)
T=F(1,12)+2*e-delta


def affines():
    # Each wall means A*x+B*y>c. A translate by vector of sup norm <r
    # spends at most (|A|+|B|)*r of the margin at this wall.
    unit=[(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1)]
    base=unit+[(-1,-1,-F(29,24))]
    yield 'lower old',base+[(1,0,F(1,2)),(1,1,L),(-1,-1,-F(13,12)),(2,1,F(1,2)+L+delta)]
    yield 'upper right old',base+[(1,0,F(1,2)),(0,-1,-F(1,2)+2*e),(1,1,F(13,12)+e)]
    yield 'upper left old',base+[(-1,0,-F(1,2)),(0,1,F(1,2)),(1,1,F(13,12)+e),(2,1,F(3,2)-e)]
    for tag,i,j in [('10',1,0),('01',0,1),('added zero base',0,0)]:
        c=2-L+i+j # n=2x+2y-c, a=1+i-2x.
        strip=unit+[(2,0,F(1,2)+i),(-2,0,-1-i),(2,2,c+e),(-2,-2,-c-F(3,8)),(0,-2,-1-j)]
        yield tag,strip+[(-2,-2,-F(1,4)-c)]
        yield tag,strip+[(-4,-2,T-F(1,4)-c-1-i)]


def membership_box(p,insert):
    x,y=[F(t,120) for t in p]
    admitted=[]
    for name,walls in affines():
        if (name=='added zero base') != (p==insert):
            continue
        distances=[((A*x+B*y-c)/(abs(A)+abs(B)),(A,B,c)) for A,B,c in walls]
        radius,wall=min(distances)
        if radius>0:admitted.append((radius,name,wall))
    return max(admitted)


def peel_without(pts,omitted):
    live=set(pts)-{omitted}
    while live:
        nxt=set()
        for x,z in combinations(live,2):
            X,Y=x[0]+z[0],x[1]+z[1]
            if X%2==0 and Y%2==0:
                for a in (0,60):
                    for b in (0,60):
                        y=((X//2+a)%120,(Y//2+b)%120)
                        if y in live:nxt.add(y)
        assert nxt!=live,(omitted,'not inclusion-minimal')
        live=nxt


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--json',type=Path)
    args=parser.parse_args()
    raw=args.json.read_bytes() if args.json else check_output([
        'git','-C',str(Path(__file__).parent/'open-math-agents'),'show',SHA+':'+NAME])
    assert sha256(raw).hexdigest()==DIGEST
    doc=json.loads(raw)
    pts=set(map(tuple,doc['points'])); insert=tuple(doc['insert'])
    assert doc['q']==120 and len(pts)==len(doc['points'])==92 and insert==(45,43) and insert in pts
    assert all(type(t)==int and 0<=t<120 for p in pts for t in p)
    assert len({(2*x%120,2*y%120) for x,y in pts})==92
    membership={p:membership_box(p,insert) for p in pts}
    radius,limiter,who,wall=min((r,p,s,w) for p,(r,s,w) in membership.items())
    # Moving both coordinates down by this radius puts the limiting point on
    # its strictly excluded upper-left sloping edge. Its quadrant allows only
    # alternative tag 01, whose positive level would require x+y>(3-L+e)/2.
    X,Y=F(limiter[0],120)-radius,F(limiter[1],120)-radius
    assert limiter==(40,101) and X<F(1,2)<Y
    assert 2*X+Y==F(3,2)-e and X+Y<(3-L+e)/2
    ax,level=F(1,4),F(1,20)
    rho=min(L-ax/2,F(3,8),max(F(1,4),F(1,4)+ax/2-T))
    cutoff=(1+e)*rho*(L-e-ax)/(L-e-ax/2)
    assert level<cutoff and ax==1-2*F(45,120) and level==2*F(45+43,120)-2+L
    heights=Counter(); weights=[]; chords=0; present=set()
    for v in doc['rows']:
        x,y,z=map(tuple,(v['x'],v['y'],v['z']))
        w=v['weight']
        assert {x,y,z}<=pts and x!=z and isinstance(w,int) and w>0
        assert all((a+c-2*b)%120==0 for a,b,c in zip(x,y,z))
        assert (min(x,z),y,max(x,z)) not in present
        present.add((min(x,z),y,max(x,z)))
        heights[x]+=w; heights[z]+=w; heights[y]-=2*w
        weights.append(w)
        chords+=w*sum((a-b)**2 for a,b in zip(x,z))
    assert len(present)==92 and heights.keys()==pts and all(h==0 for h in heights.values())
    for p in pts:
        peel_without(pts,p)
    common=sorted(pts & {(45+24*j,43) for j in range(4)})
    assert common==[insert]
    print('JSON SHA256',DIGEST)
    print('92 distinct points and half-period classes; 92 strict rows cancel point by point')
    print('physical pieces',dict(sorted(Counter(s for _,s,_ in membership.values()).items())))
    print('integer weights',min(weights),'to',max(weights),'weighted chord sum',F(chords,120**2))
    print('all 92 single-vertex deletions peel; overlap with the four-point certificate',common)
    print('simultaneous translation sup-norm radius',radius,'limiting site and piece',limiter,who,'limiting wall',wall)


if __name__=='__main__':
    main()
