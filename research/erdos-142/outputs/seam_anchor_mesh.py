"""Include the exact two rows and their full dyadic chord from board 0363."""
from fractions import Fraction as F
from math import lcm
from seam_height_range import grid_points

Q=F(3,10),F(83,160)
L=F(215979,430000),F(6057,215000)
R=F(8001,10000),F(283,5000)
P=F(5001,10000),F(10757,20000)
T=F(103583,172000),F(42989,86000)


def anchor_instance(n,extend,relative,geometry=False):
    assert extend and not relative and n%2==0
    pts={((Q[0]+F(i,n))%1,(Q[1]+F(j,n))%1) for i,j in grid_points(n,*Q)}
    chord=[tuple(((64-i)*l+i*r)/128 for l,r in zip(L,R)) for i in range(65)]
    assert chord[21]==(Q[0],Q[1]-F(1,2))
    for p in chord+[P,T]:
        assert (0,0) in grid_points(1,*p),('missing from actual finite witness',p)
        for dx in (0,F(1,2)):
            for dy in (0,F(1,2)):
                s=((p[0]+dx)%1,(p[1]+dy)%1)
                if (0,0) in grid_points(1,*s):
                    pts.add(s)
    assert Q not in pts
    pts.add(Q)
    den=lcm(*(t.denominator for p in pts for t in p))
    scaled=sorted((int(x*den),int(y*den)) for x,y in pts)
    keys=sorted({(2*x%den,2*y%den) for x,y in scaled})
    ids={key:i for i,key in enumerate(keys)}
    sites=[(x,y,ids[2*x%den,2*y%den]) for x,y in scaled]
    strongest={}
    for i,(x,y,a) in enumerate(sites):
        for z,w,b in sites[i+1:]:
            m=ids.get(((x+z)%den,(y+w)%den))
            if m is not None:
                key=(m,min(a,b),max(a,b))
                c=(x-z)**2+(y-w)**2
                strongest[key]=max(strongest.get(key,0),c)
    # Rational chord costs are kept in actual physical units.
    rows=[(m,a,b,F(c,den**2)) for (m,a,b),c in sorted(strongest.items())]
    def idx(p):
        return ids[int(2*p[0]*den)%den,int(2*p[1]*den)%den]
    if geometry:
        return den,sites,keys,rows
    return len(sites),keys,rows,[idx(p) for p in (P,T,chord[-1])]


def check(record):
    count,keys,rows,anchors=anchor_instance(record['n'],True,False)
    v=list(map(F,record['v']))
    assert len(v)==len(keys) and min(v)==0
    scale=lcm(*(t.denominator for t in v),*(r[3].denominator for r in rows))
    z=[int(t*scale) for t in v]
    tight=[]
    for m,a,b,c in rows:
        slack=2*z[m]-z[a]-z[b]-c.numerator*(scale//c.denominator)
        assert slack>=0
        if slack==0:tight.append((m,a,b))
    live={i for i,t in enumerate(z) if t==0}
    while True:
        nxt=live|{m for m,a,b in tight if a in live or b in live}
        if nxt==live:break
        live=nxt
    assert len(live)==len(keys)
    p,t,r=anchors
    reversal=v[r]-min(v[p],v[t])
    assert reversal>0
    return count,len(rows),max(v),reversal


if __name__=='__main__':
    import json
    from pathlib import Path
    for rec in json.loads(Path(__file__).with_name('seam_anchor_mesh_scores.json').read_text()):
        print(rec['n'],check(rec))
