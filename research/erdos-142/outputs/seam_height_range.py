"""Exact grid geometry and certificates for the height range of the finite G10 witness."""
import argparse
import json
import re
from fractions import Fraction as F
from pathlib import Path
from math import lcm
from seam_seven_point_referee import ROOT, read_trapezoids


def grid_points(n, qx, qy):
    flat = read_trapezoids('HorizonCornerBase.lean')
    outer = read_trapezoids('SeamPoleMass.lean')
    src = (ROOT/'HorizonCornerCurves.lean').read_text(encoding='utf8')
    curves = [tuple(map(F, re.findall(r'\(([-\d/]+)\)', line)))
              for line in src.splitlines() if re.match(r'def c[1-6] : Cell', line)]
    assert len(curves) == 6
    k, eps, slope = F(15,19), F(1,10**8), F(2995820000019,38000000000000)
    for i,j in [(0,0),(0,1),(1,0)]:
        mid = (k+slope/2+i)/2
        floor = (1+k+eps+i+j)/2
        flat.extend([((k+eps+i)/2,mid,-1,floor,0,F(1+j,2)),
                     (mid,(k+F(21,380)+i)/2,-1,floor,-2,(1+2*k+slope+2*i+j)/2)])
    ys = [(qy+F(j,n))%1 for j in range(n)]
    points = {}
    for i in range(n):
        x = (qx+F(i,n))%1
        crop = F(13,50)*(x-F(191,300))
        slices = [(max(a*x+b,crop),c*x+d) for l,r,a,b,c,d in flat if l<x<r]
        slices.extend((max(c*x+d-g/(x+p),crop),a*x+b) for l,r,a,b,c,d,g,p in curves if l<x<=r)
        slices.extend((a*x+b,c*x+d) for l,r,a,b,c,d in outer if l<x<r)
        for j,y in enumerate(ys):
            if any(lo<y<hi for lo,hi in slices):
                points[i,j]=(int(x*n),int(y*n))
    return points


def instance(n, extend, relative=False, qx=F(3,10), qy=F(83,160), hard=False):
    points = grid_points(n,qx,qy)
    assert (0,0) not in points
    if hard:
        assert extend and relative and n%2==0
        shifts=[(i,j) for i in (0,n//2) for j in (0,n//2) if (i,j) in points]
        uncovered={p for p in points if not any(((p[0]+i)%n,(p[1]+j)%n) in points
                                                 for i,j in shifts)}
    if extend:
        points[0,0] = (int(qx*n),int(qy*n))
    keys = sorted({(2*i%n,2*j%n) for i,j in points})
    ids = {key:i for i,key in enumerate(keys)}
    # All occupied lifts with the same double have the same height by repeated-endpoint rows.
    sites = [(i,j,x,y,ids[2*i%n,2*j%n]) for (i,j),(x,y) in points.items()]
    strongest = {}
    for pos,(i,j,x,y,a) in enumerate(sites):
        for k,l,z,w,b in sites[pos+1:]:
            m = ids.get(((i+k)%n,(j+l)%n))
            if m is not None:
                key = (m,min(a,b),max(a,b))
                cost = int((i,j)==(0,0) or (k,l)==(0,0)) if relative else (x-z)**2+(y-w)**2
                if hard and cost:
                    cost=int((i,j) in uncovered or (k,l) in uncovered)
                strongest[key] = max(strongest.get(key,0),cost)
    rows = [(m,a,b,c) for (m,a,b),c in sorted(strongest.items())]
    return len(points),keys,rows


def strip_instance(n,extend=True,relative=True):
    assert extend and relative
    x0,y0=F(3,10),F(83,160)
    offsets=[(0,0),(F(1,320),-F(1,512)),(-F(1,320),F(1,512)),
             (0,F(1,16000)),(0,-F(1,16000))]
    den=lcm(n,16000,512)
    points={}
    for dx,dy in offsets:
        x,y=x0+dx,y0+dy
        for i,j in grid_points(n,x,y):
            p=(int(x*den)+i*(den//n))%den,(int(y*den)+j*(den//n))%den
            points[p]=False
        for i in range(n):
            xx=(x+F(i,n))%1
            if F(37,125)<xx<F(38,125):
                for j in range(n):
                    yy=(y+F(j,n))%1
                    if abs(yy-y0+F(5,8)*(xx-x0))<F(1,8000):
                        p=int(xx*den),int(yy*den)
                        assert p not in points or points[p]
                        points[p]=True
    keys=sorted({(2*x%den,2*y%den) for x,y in points})
    ids={key:i for i,key in enumerate(keys)}
    sites=[(x,y,ids[2*x%den,2*y%den],new) for (x,y),new in points.items()]
    strongest={}
    for idx,(x,y,a,ad) in enumerate(sites):
        for z,w,b,bd in sites[idx+1:]:
            m=ids.get(((x+z)%den,(y+w)%den))
            if m is not None:
                key=m,min(a,b),max(a,b)
                strongest[key]=max(strongest.get(key,0),int(ad!=bd))
    return len(sites),keys,[(m,a,b,c) for (m,a,b),c in sorted(strongest.items())]


def collect(n,extend,relative,strip,hard):
    if strip:
        assert not hard
        return strip_instance(n,extend,relative)
    return instance(n,extend,relative,hard=hard)


def verify(n, extend, values, relative=False, strip=False, hard=False):
    count,keys,rows = collect(n,extend,relative,strip,hard)
    v = list(map(F,values))
    assert len(v)==len(keys) and min(v)==0
    scale=lcm(*(t.denominator for t in v))
    z=[int(t*scale) for t in v]
    tight = []
    for m,a,b,cost in rows:
        slack = 2*z[m]-z[a]-z[b]-scale*cost
        assert slack >= 0
        if slack == 0:
            tight.append((m,a,b))
    live = {i for i,t in enumerate(v) if t==0}
    while True:
        nxt = live | {m for m,a,b in tight if a in live or b in live}
        if nxt==live:
            break
        live=nxt
    assert len(live)==len(keys)
    return count,len(rows),max(v)/(1 if relative else n**2)


def policy_estimate(size, columns):
    """For positive costs, finite feasibility makes every stationary row policy transient."""
    import numpy as np
    from scipy.sparse import coo_matrix
    from scipy.sparse.linalg import spsolve
    m,a,b,cost=columns
    first=np.r_[0,np.flatnonzero(np.diff(m))+1]
    heads=m[first]
    pick=first.copy()
    while True:
        src=m[pick]
        row=np.r_[np.arange(size),src,src]
        col=np.r_[np.arange(size),a[pick],b[pick]]
        vals=np.r_[np.ones(size),np.full(2*len(pick),-.5)]
        system=coo_matrix((vals,(row,col)),shape=(size,size)).tocsc()
        rhs=np.zeros(size)
        rhs[src]=cost[pick]/2
        v=spsolve(system,rhs)
        options=(cost+v[a]+v[b])/2
        top=np.maximum.reduceat(options,first)
        choice=np.full(size,len(m))
        maxima=np.flatnonzero(options>=np.repeat(top,np.diff(np.r_[first,len(m)])))
        np.minimum.at(choice,m[maxima],maxima)
        better=top>v[heads]+1e-8+1e-12*np.abs(v[heads])
        if not better.any():
            return v
        pick[better]=choice[heads[better]]


def discover(n,extend,relative=False,policy=False,strip=False,hard=False):
    import highspy
    import numpy as np
    import z3
    _,keys,rows = collect(n,extend,relative,strip,hard)
    size = len(keys)
    mcol,acol,bcol,cost=np.array(rows,dtype=np.int32).T
    first=np.r_[0,np.where(np.diff(mcol)!=0)[0]+1]
    lp = highspy.Highs()
    lp.setOptionValue('output_flag',False)
    lp.addVars(size,np.zeros(size),np.full(size,highspy.kHighsInf))
    lp.changeColsCost(size,np.arange(size,dtype=np.int32),np.ones(size))
    used=np.zeros(len(rows),dtype=bool)
    approx=np.zeros(size)
    if policy:
        assert not relative, 'Zero-cost rows can require a proper-policy initialization'
        approx=policy_estimate(size,(mcol,acol,bcol,cost))
    while not policy:
        residual=cost+approx[acol]+approx[bcol]-2*approx[mcol]
        residual[used]=-np.inf
        worst=np.full(size,-np.inf)
        worst[mcol[first]]=np.maximum.reduceat(residual,first)
        active=np.flatnonzero((residual>1e-7)&(residual>=.85*worst[mcol]))
        if not len(active):
            break
        starts,indices,coefs,rhs=[],[],[],[]
        for idx in active:
            m,a,b,c=rows[idx]
            starts.append(len(indices))
            for i in sorted({m,a,b}):
                coef = 2*(i==m)-(i==a)-(i==b)
                if coef:
                    indices.append(i)
                    coefs.append(coef)
            rhs.append(c)
        used[active]=True
        lp.addRows(len(rhs),rhs,np.full(len(rhs),highspy.kHighsInf),len(indices),starts,indices,coefs)
        lp.run()
        if lp.getModelStatus()!=highspy.HighsModelStatus.kOptimal:
            raise ValueError(lp.modelStatusToString(lp.getModelStatus()))
        approx=np.asarray(lp.getSolution().col_value)
    tight=[(m,a,b,c) for m,a,b,c in rows
           if abs(2*approx[m]-approx[a]-approx[b]-c) <= 1e-6+1e-12*abs(approx[m])]
    live={i for i,v0 in enumerate(approx) if v0<1e-8}
    best={}
    while len(live)<size:
        prev=len(live)
        for m,a,b,c in tight:
            if m not in live and (a in live or b in live):
                best[m]=(a,b,c)
                live.add(m)
        if len(live)==prev:
            raise ValueError('Could not reconstruct tight policy')
    v=[z3.Real('v'+str(i)) for i in range(size)]
    eq=z3.SolverFor('QF_LRA')
    for m in range(size):
        if m not in best:
            eq.add(v[m]==0)
        else:
            a,b,c=best[m]
            eq.add(2*v[m]==v[a]+v[b]+c)
    assert eq.check()==z3.sat
    sol=eq.model()
    exact=[str(F(sol.eval(t).numerator_as_long(),sol.eval(t).denominator_as_long())) for t in v]
    verify(n,extend,exact,relative,strip,hard)
    return exact


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    parser.add_argument('--generate',nargs='+',type=int)
    parser.add_argument('--relative',action='store_true')
    parser.add_argument('--policy',action='store_true')
    parser.add_argument('--strip',action='store_true')
    parser.add_argument('--hard',action='store_true')
    args=parser.parse_args()
    if args.generate:
        records=[]
        for n in args.generate:
            for extend in ((True,) if args.relative else (False,True)):
                v=discover(n,extend,args.relative,args.policy,args.strip,args.hard)
                records.append(dict(n=n,extend=extend,relative=args.relative,strip=args.strip,hard=args.hard,v=v))
                print(n,extend,verify(n,extend,v,args.relative,args.strip,args.hard),flush=True)
            args.certificate.write_text(json.dumps(records,separators=(',',':'))+'\n')
    else:
        for rec in json.loads(args.certificate.read_text()):
            print(rec['n'],rec['extend'],verify(rec['n'],rec['extend'],rec['v'],
                  rec.get('relative',False),rec.get('strip',False),rec.get('hard',False)))
