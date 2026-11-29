"""Find sparse finite-row lower bounds for common-curvature EHPS heights."""
from fractions import Fraction as F
from itertools import combinations, product
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.spatial import HalfspaceIntersection
from phase8_quadratic_transfer import Tile, ehps, dot


def build(delta):
    t=Tile(ehps(delta))
    rows={}
    for cells,c in t.branches():
        rr=t.constraints(cells,c)
        a=np.array([r[0] for r in rr],dtype=float); b=np.array([r[1] for r in rr],dtype=float)
        fit=linprog([0]*4+[-1],A_ub=np.c_[-a,np.ones(len(rr))],b_ub=-b,bounds=(None,None))
        if not fit.success or fit.x[-1]<1e-8:continue
        vertices=HalfspaceIntersection(np.c_[-a,b],fit.x[:4]).intersections
        for raw in vertices:
            v=tuple(F(float(x)).limit_denominator(10000000) for x in raw)
            if not all(dot(row,v)>=h for row,h in rr):continue
            x,z=v[:2],v[2:]; y=tuple((i+k-d)/2 for i,k,d in zip(x,z,c))
            q=lambda w:(w[0]**2,2*w[0]*w[1],w[1]**2)
            row=[u+v-2*w for u,v,w in zip(q(x),q(z),q(y))]+[F(0)]*9
            for p,site,scale in zip(cells,(x,y,z),(1,-2,1)):
                for j,entry in enumerate((*site,1)):row[3+3*p+j]+=scale*entry
            cost=sum((i-k)**2 for i,k in zip(x,z))
            rows[(tuple(row),cost)]=(cells,c,x,y,z)
    for i,j in product(range(-5,6),repeat=2):
        if i==0 and j==0:continue
        row=(i*i,2*i*j,j*j)+(0,)*9; cost=2*(i*i+j*j)
        rows[(row,cost)]=('curvature',i,j)
    return rows


def solve(delta):
    rows=build(delta); keys=list(rows); target=[1,0,1]+[0]*9
    data=np.array([k[0] for k in keys],dtype=float); b=np.array([k[1] for k in keys],dtype=float)
    res=linprog(target,A_ub=-data,b_ub=-b,bounds=(None,None),method='highs')
    print('delta',delta,'rows',len(rows),'objective',res.fun,'Q',res.x[:3] if res.success else '')
    supp=[]
    for ind,w in enumerate(res.ineqlin.marginals):
        if w < -1e-8:supp.append((keys[ind],rows[keys[ind]],F(float(-w)).limit_denominator(10**9)))
    for k,meta,w in supp: print(float(w),w,meta)
    return supp


if __name__=='__main__': solve(F(sys.argv[1]) if len(sys.argv)>1 else F(1,60))
