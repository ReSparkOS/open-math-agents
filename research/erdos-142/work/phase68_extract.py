from fractions import Fraction as F
from itertools import combinations,product
from collections import defaultdict
from pathlib import Path
import json,sys

def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def weights(pts,z):
    a=pts[0]
    if len(pts)==1:return [F(1)] if a==z else []
    b=pts[1]
    if len(pts)==2:
        if a==b or cross(a,b,z):return []
        axis=int(a[0]==b[0])
        t=F(z[axis]-a[axis],b[axis]-a[axis])
        return [1-t,t] if 0<t<1 else []
    c=pts[2];d=cross(a,b,c)
    if not d:return []
    ws=[F(cross(z,b,c),d),F(cross(a,z,c),d),F(cross(a,b,z),d)]
    return ws if min(ws)>0 else []

def extract(src,dest):
    lines=Path(src).read_text().splitlines();den,ng,_=map(int,lines[0].split())
    sites=[];groups=defaultdict(list)
    for line in sorted(lines[1:]):
        x,y,_,*ids=map(int,line.split());i=len(sites)
        sites.append([x,y,ids[0]])
        for g in ids:groups[g].append(i)
    cert=[]
    for k,(x,y,_) in enumerate(sites):
        opts=[]
        for g1,g2 in product(groups,repeat=2):
            if g1>g2:continue
            pairs=list(product(groups[g1],groups[g2]))
            sums=[tuple(sites[i][j]+sites[h][j] for j in [0,1]) for i,h in pairs]
            for dx,dy in product((0,den),repeat=2):
                z=((2*x)%den+dx,(2*y)%den+dy)
                if any(z[j]<min(s[j] for s in sums) or z[j]>max(s[j] for s in sums) for j in (0,1)):continue
                for length in (1,2,3):
                    if opts and length>min(o[0] for o in opts):break
                    for inds in combinations(range(len(pairs)),length):
                        ws=weights([sums[i] for i in inds],z)
                        if not ws:continue
                        pp=[pairs[i] for i in inds]
                        if len({i for pair in pp for i in pair})<2:continue
                        aa=tuple(sum(w*sites[i][j] for w,(i,h) in zip(ws,pp)) for j in (0,1))
                        bb=tuple(sum(w*sites[h][j] for w,(i,h) in zip(ws,pp)) for j in (0,1))
                        opts.append((length,int(aa==bb),max(w.denominator for w in ws),g1,g2,pp,ws))
        assert opts,k
        _,_,_,g1,g2,ps,ws=min(opts)
        cert.append(dict(left=g1,right=g2,terms=[[i,j,str(w)] for (i,j),w in zip(ps,ws)]))
    Path(dest).write_text(json.dumps(dict(denominator=den,sites=sites,rows=cert),indent=1)+'\n')
if __name__=='__main__':extract(*sys.argv[1:3])
