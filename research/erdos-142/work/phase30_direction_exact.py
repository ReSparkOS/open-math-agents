"""Exact Haar section profiles of the retained-tile completion envelope.

Run after phase29_cover_referee.py on the same JSON file.
A primitive integer (u,v) represents the slice parameter (u*x+v*y) mod 1.
The output measures excess above 1/2 in its conditional section lengths.
"""
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
import argparse,json
from math import gcd
from phase30_horizontal_capacity import clip,area,raw_polygons
from phase29_cover_referee import e,T,L,delta,H

def runs(values):
    start=last=None
    for x in sorted(values):
        if start is None:start=x
        elif x!=last+1:
            yield start,last+1
            start=x
        last=x
    if start is not None:yield start,last+1

def exclusions(p):
    for facets in [[(0,1,e),(0,-1,-Q(1,24)),(1,-1,Q(1,2)+2*e-delta),(-1,0,-Q(1,2))],
          [(1,0,Q(1,5)),(-1,0,-Q(2,5)),(0,1,e),(0,-1,-Q(1,20))],
          [(1,0,Q(1,5)),(-1,0,-Q(2,5)),(0,1,Q(1,20)),(0,-1,-Q(7,40)),(1,-1,Q(3,20)+T)]]:
        p1=p
        for u,v,c in facets:p1=clip(p1,u,v,c)
        if area(p1):yield p1

def decompose(data):
    def rectangle(l,r,b,t):return [(l,b),(r,b),(r,t),(l,t)]
    def physical(poly):return [((1-a)/2,(Q(5,12)+a+n)/2) for a,n in poly]
    yield from ((1,p) for p in raw_polygons())
    for ex in exclusions(rectangle(Q(0),Q(1,2),Q(0),H)):yield -1, physical(ex)
    cols=defaultdict(list)
    for i,j,_ in data['boxes']:cols[i].append(j)
    bands=defaultdict(list)
    for i,jlist in cols.items():
        for b,t in runs(jlist):bands[b,t].append(i)
    s=data['size']
    for (b,t),ilist in bands.items():
        for l,r in runs(ilist):
            box=rectangle(Q(l,s),Q(r,s),Q(b,s),Q(t,s))
            yield -1,physical(box)
            for ex in exclusions(box):yield 1,physical(ex)

def profile(pieces,u,v):
    assert gcd(abs(u),abs(v))==1
    events=defaultdict(lambda:[0,0])
    def add(start,stop,m,c):
        if start>=stop:return
        for shift in range(start//1,-(-stop//1)):
            l=max(0,start-shift); r=min(1,stop-shift); c0=c+m*shift
            events[l][0]+=m;events[l][1]+=c0
            events[r][0]-=m;events[r][1]-=c0
    for weight,pp in pieces:
        for j in range(1,len(pp)-1):
            tri=[pp[0],pp[j],pp[j+1]]
            double=2*weight*area(tri)
            if not double:continue
            a,b,c=sorted(u*x+v*y for x,y in tri)
            peak=double/(c-a)
            if a<b:add(a,b,peak/(b-a),-a*peak/(b-a))
            if b<c:add(b,c,-peak/(c-b),c*peak/(c-b))
    m=c=0
    events[0];events[1];points=sorted(events)
    for l,r in zip(points,points[1:]):
        mm,cc=events[l];m+=mm;c+=cc
        yield l,r,m,c

def stats(pieces,u,v):
    cap=Q(1,2); over=total=top=Q(0); hot=[]
    for l,r,m,c in profile(pieces,u,v):
        a,b=m*l+c,m*r+c
        top=max(top,a,b)
        total+=(a+b)*(r-l)/2
        if max(a,b)<=cap:continue
        if a<cap:l=(cap-c)/m;a=cap
        if b<cap:r=(cap-c)/m;b=cap
        over+=((a+b)/2-cap)*(r-l)
        if hot and hot[-1][1]==l:hot[-1]=(hot[-1][0],r)
        else:hot.append((l,r))
    return over,top,total,hot


def section_by_chords(polygon, u, v, level):
    """Direct line intersections at a level avoiding the vertices modulo one."""
    heights=[u*x+v*y for x,y in polygon]
    assert all((h-level).denominator!=1 for h in heights)
    length=Q(0)
    for carry in range((min(heights)-level)//1, (max(heights)-level)//1+1):
        target=level+carry
        hits=[]
        for i,(x,y) in enumerate(polygon):
            j=(i+1)%len(polygon)
            if (heights[i]-target)*(heights[j]-target)>=0:continue
            z=(target-heights[i])/(heights[j]-heights[i])
            axis=0 if v else 1
            hits.append(polygon[i][axis]+z*(polygon[j][axis]-polygon[i][axis]))
        if hits:
            assert len(hits)==2
            length+=abs(hits[0]-hits[1])/(abs(v) if v else abs(u))
    return length

def width(poly,axis):
    return max(p[axis] for p in poly)-min(p[axis] for p in poly)

def all_directions():
    raw=[(1,p) for p in raw_polygons()]
    total=sum(area(p) for _,p in raw)
    assert total==Q(13087574170773812540401,40401000000000000000000)
    widths=sum(width(p,0) for _,p in raw)
    heights=sum(width(p,1) for _,p in raw)
    assert widths==Q(937499999,500000000)
    assert heights==Q(11124999973,3000000000)
    assert total+widths/11<Q(1,2) and total+heights/22<Q(1,2)
    max_section={}
    for u in range(1,22):
        for v in range(-10,11):
            if gcd(u,abs(v))!=1:continue
            excess,maximum,mass,_=stats(raw,u,v)
            assert mass==total and excess==0 and maximum<=Q(1,2),(u,v,maximum)
            max_section[u,v]=maximum
            level=Q(1,103)
            value=next(m*level+c for lo,hi,m,c in profile(raw,u,v) if lo<level<hi)
            assert value==sum(section_by_chords(p,u,v,level) for _,p in raw)
    assert len(max_section)==267
    assert {d for d,mass in max_section.items() if mass==Q(1,2)}=={(1,0),(1,1)}
    best=max(v for v in max_section.values() if v<Q(1,2))
    assert best==Q(499999999,1000000000)
    print('raw polygon area',total)
    print('large |v| bound',total+widths/11,'at |v| >= 11')
    print('large |u| bound',total+heights/22,'at |u| >= 22')
    print(len(max_section),'small nonhorizontal primitive normals checked: only (1,0) and (1,1) reach 1/2')
    print('largest remaining maximum',best)

def horizontal(data):
    assert data['size']==384 and data['use_zero']
    raw=list(decompose(data))
    gross=sum(w*area(p) for w,p in raw)
    excess,top,total,hot=stats(raw,0,1)
    assert gross==total==Q(96915414702307712621203,323208000000000000000000)
    # Independently integrate each positive interval by direct polygon clipping.
    clipping=Q(0)
    for a,b in hot:
        clipping+=sum(w*area(clip(clip(p,0,1,a),0,-1,-b)) for w,p in raw)-(b-a)/2
    assert clipping==excess
    bound=gross-excess
    assert bound==Q(997249606527249401413379,3339816000000000000000000)
    print('remaining envelope mass',total,'signed pieces',len(raw))
    print('horizontal excess intervals',[(str(l),str(r)) for l,r in hot])
    print('exact excess',excess,'maximum section length',top)
    print('all-direction slice capacity',bound,'upper in trillionths',-(-bound*10**12//1))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    args=parser.parse_args()
    all_directions()
    horizontal(json.loads(args.certificate.read_bytes()))
