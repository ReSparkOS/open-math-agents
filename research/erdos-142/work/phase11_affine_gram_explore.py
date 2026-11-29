"""Inspect symmetric moment matrices on finite prime hosts."""
from itertools import combinations
from collections import Counter
from fractions import Fraction
import sys
import sympy as sp


def affine_orbit(S,p):
    return {tuple(sorted((a*x+b)%p for x in S)) for a in range(1,p) for b in range(p)}


def solve(p,s):
    ids={}; reps=[];groups=[]
    def legal(t):
        return all((x+y)*pow(2,-1,p)%p not in t for x,y in combinations(t,2))
    for d in range(5):
        for tup in combinations(range(p),d):
            if tup in ids:continue
            orb=affine_orbit(tup,p);i=len(reps) if legal(tup) else -1
            if i>=0:reps.append(tup);groups.append(len(orb))
            for t in orb:ids[t]=i
    Y=sp.symbols('y:'+str(len(reps)))
    def val(t):
        i=ids[tuple(sorted(set(t)))]
        return Y[i] if i>=0 else sp.S.Zero
    eqs=[Y[0]-1]
    for t in reps:
        if len(t)<4:eqs.append(sum(val(t+(a,)) for a in range(p)) - s*val(t))
    result=list(sp.linsolve(eqs,Y))[0]
    print('p',p,'size',s,'representatives and moments')
    for t,z,sz in zip(reps,result,groups):print(t,sz,z)
    return reps,groups,ids,Y,result

def cut(p,s,structured=1):
    import numpy as np
    from scipy.optimize import linprog
    reps,_,ids,Y,R=solve(p,s)
    free=sorted(set.union(set(),*(r.free_symbols for r in R)),key=str)
    coeff=np.array([[float(r.subs({v:0 for v in free}))]+[float(r.coeff(v)) for v in free] for r in R]+[[0]*(1+len(free))])
    pairs=list(combinations(range(p),2)); n=len(pairs); H=np.zeros((len(R),n,n),dtype=int)
    for i,A in enumerate(pairs):
        for j,B in enumerate(pairs):
            m=ids[tuple(sorted(set(A+B)))]
            if m>=0:H[m,i,j]=1
    cuts=list(coeff[:-1]); descriptions=[('nonnegative',i) for i in range(len(R))]
    if structured:
        from itertools import product
        classes=[[],[]]
        for i,j in pairs:
            classes[0].append(min((j-i)%p,(i-j)%p))
            classes[1].append(min(tuple(sorted((a*i%p,a*j%p))) for a in range(1,p)))
        for family,ls in enumerate(classes):
            keys=sorted(set(ls)); lift=np.array([[int(x==y) for y in keys] for x in ls])
            small=np.einsum('ra,krs,sb->kab',lift,H,lift)
            for z in product((-1,0,1),repeat=len(keys)):
                if not any(z) or next(x for x in z if x)<0:continue
                if len(sys.argv)>3 and sum(x!=0 for x in z)>int(sys.argv[3]):continue
                counts=np.einsum('i,kij,j->k',z,small,z)
                cuts.append(np.dot(counts,coeff[:-1]));descriptions.append((family,z,list(map(int,counts))))
        from math import gcd
        records={}
        for desc,cutrow in zip(descriptions[len(R):],cuts[len(R):]):
            # Recover the (constant, two free variables) row over Q.
            exact=[sum(k*r.subs({v:0 for v in free}) for k,r in zip(desc[2],R))]
            exact.extend(sum(k*r.coeff(v) for k,r in zip(desc[2],R)) for v in free)
            if len(exact)!=3:break
            c,a,b=exact;scale=sp.gcd(a,b)
            if not scale:continue
            key=(a/scale,b/scale)
            if key not in records or (c/scale)<records[key][0]:
                records[key]=(c/scale,scale,desc)
        for key,(lo,scale,desc) in records.items():
            if tuple(-x for x in key) in records:
                lo2,scale2,desc2=records[tuple(-x for x in key)]
                if lo+lo2<0:
                    print('two square',desc,'plus',desc2,'scales',scale,scale2,'constant',lo+lo2)
                    return
    for iteration in range(45):
        array=np.array(cuts)
        res=linprog(np.zeros(len(free)),A_ub=-array[:,1:],b_ub=array[:,0],bounds=(None,None))
        if not res.success:
            # Normalize a returning Farkas row to value -1 and sparsify.
            dual=linprog(np.ones(len(cuts)),A_eq=array.T,b_eq=[-1]+[0]*len(free),bounds=(0,None))
            assert dual.success
            print('infeasible; Farkas support')
            selected=[]
            for i,t in enumerate(dual.x):
                if t>1e-8:
                    print(t,descriptions[i])
                    selected.append((float(t),descriptions[i]))
            return selected
        vals=np.dot(coeff[:-1],[1,*res.x])
        gram=np.einsum('i,ijk->jk',vals,H)
        ew,ev=np.linalg.eigh(gram)
        print('iteration',iteration,'lowest',ew[0],'point',res.x,flush=True)
        if ew[0]>=-1e-8:
            print('second degree feasible');return
        for k in np.flatnonzero(ew<-1e-6)[::3]:
            v=ev[:,k]
            for scale in (1,2,4):
                t=np.rint(v*scale/max(abs(v))).astype(int)
                multiplicities=np.einsum('i,kij,j->k',t,H,t)
                inequality=np.dot(multiplicities,coeff[:-1])
                if np.dot(inequality,[1,*res.x])<-1e-8:
                    cuts.append(inequality);descriptions.append((list(map(int,multiplicities)),list(map(int,t))));break
    print('iteration limit')

if __name__=='__main__':cut(*map(int,sys.argv[1:3]))
