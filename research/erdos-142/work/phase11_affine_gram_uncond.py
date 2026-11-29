"""Search rational cuts with no assumption of fixed cardinality."""
from itertools import combinations
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog


def setup(p):
    from phase11_affine_gram_explore import affine_orbit
    reps=[];ids={}
    for d in range(5):
        for t in combinations(range(p),d):
            if t in ids:continue
            legal=all((x+y)*pow(2,-1,p)%p not in t for x,y in combinations(t,2))
            i=len(reps) if legal else -1
            if legal:reps.append(t)
            for a in affine_orbit(t,p):ids[a]=i
    mon=[()]+[(x,) for x in range(p)]+list(combinations(range(p),2))
    orbit=lambda i,t: min(tuple(sorted((x+b)%p for x in t)) for b in range(p)) if i==0 else min(tuple(sorted(a*x%p for x in t)) for a in range(1,p))
    mats=[]
    for i in range(2):
        orb=[orbit(i,x) for x in mon];keys=sorted(set(orb),key=lambda t:(len(t),t))
        ix=[keys.index(x) for x in orb]
        mat=np.zeros((len(reps),len(keys),len(keys)),dtype=int)
        for j,x in enumerate(mon):
            for k,y in enumerate(mon):
                idx=ids[tuple(sorted(set(x+y)))]
                if idx>=0:mat[idx,ix[j],ix[k]]+=1
        mats.append((keys,mat))
    return reps,mats


def run():
    import sys
    prime=int(sys.argv[2]) if len(sys.argv)>2 else 13
    reps,mats=setup(prime);d=len(reps)
    cuts=list(np.eye(d,dtype=int));description=[('mon',x) for x in reps]
    cost=[0,-1]+[0]*(d-2)
    target=float(sys.argv[1]) if len(sys.argv)>1 else 1/3
    for it in range(250):
        R=np.array(cuts)
        res=linprog(cost,A_ub=-R,b_ub=np.zeros(len(R)),A_eq=[[1]+[0]*(d-1)],b_eq=[1],bounds=(None,1))
        vals=res.x
        if it%5==0 or vals[1]<target:print('iteration',it,'upper bound',vals[1],flush=True)
        if vals[1]<target-1e-7:
            scale=np.maximum(1,np.abs(R).max(axis=1))
            normalized=R/scale[:,None]
            dual=linprog(normalized[:,0],A_eq=normalized[:,1:].T,b_eq=[-1]+[0]*(d-2))
            assert dual.success
            items=[]
            for i,v in enumerate(dual.x):
                if v>1e-11:
                    print(description[i],R[i].tolist(),v)
                    items.append(i)
            import sympy as sp
            B,free=sp.Matrix(R[items,1:].T).gauss_jordan_solve(sp.Matrix([-1]+[0]*(d-2)))
            assert not free and all(v>0 for v in B)
            den=sp.ilcm(*(v.q for v in B));ws=[int(v*den) for v in B]
            bound=sum(sp.Rational(w,den)*int(R[i][0]) for w,i in zip(ws,items))
            print('exact',bound,'den',den, 'weights',ws,flush=True)
            import json
            from pathlib import Path
            result='phase11_affine_gram_search_result.json' if prime==13 else f'phase11_affine_gram_{prime}_result.json'
            Path(__file__).with_name(result).write_text(json.dumps(dict(
                bound=str(bound),keys=[k for k,_ in mats],reps=reps,terms=[dict(mode=description[i][0],co=description[i][1],weight=w) for i,w in zip(items,ws)]),indent=2)+'\n')
            break
        made=0
        for family,(keys,M) in enumerate(mats):
            G=vals@M.reshape(d,-1);G=G.reshape(M.shape[1:])
            eig,vec=np.linalg.eigh(G)
            for j in np.flatnonzero(eig<-1e-7):
                z=vec[:,j]/max(abs(vec[:,j]))
                for scale in (1,2,3,4,6,8,12,20,40,80,160,320,640):
                    t=np.rint(scale*z).astype(int)
                    row=np.einsum('i,kij,j->k',t,M,t)
                    if np.dot(row,vals)<-1e-7:
                        cuts.append(row);description.append((family,list(map(int,t))));made+=1;break
        if not made:print('PSD feasible',vals);break

if __name__=='__main__':run()
