"""Search pair-Gram squares without monomial-positivity dual multipliers."""
from pathlib import Path
import json
import sys
import numpy as np
from scipy.optimize import linprog
import sympy as sp
from phase11_affine_gram_uncond import setup


def search(p):
    reps,mats=setup(p); d=len(reps)
    cuts=[];descriptions=[];seen=set()
    root=Path(__file__).resolve().parent
    def add(i,vector):
        vec=np.array(vector,dtype=int)
        row=np.einsum('i,kij,j->k',vec,mats[i][1],vec)
        # Normalize the numeric LP coefficients but retain exact integer rows.
        sig=tuple(map(int,row))
        if sig not in seen:
            cuts.append(row); descriptions.append((i,list(map(int,vec))));seen.add(sig)
    old=json.loads((root/f'phase11_affine_gram_{p}_result.json').read_text())
    for term in old['terms']:
        if term['mode']!='mon':add(term['mode'],term['co'])
    for i,(keys,M) in enumerate(mats):
        for j in range(len(keys)):
            z=np.zeros(len(keys),dtype=int);z[j]=1;add(i,z)
    target_exact=sp.Rational(sys.argv[2]) if len(sys.argv)>2 else sp.Rational(1,3)
    target=float(target_exact)
    for it in range(350):
        R=np.array(cuts); scales=np.maximum(1,abs(R).max(axis=1))
        C=R/scales[:,None]
        obj=[0,-1]+[0]*(d-2)
        pr=linprog(obj,A_ub=-C,b_ub=np.zeros(len(R)),A_eq=[[1]+[0]*(d-1)],b_eq=[1],
                   bounds=(-3,3),options={'primal_feasibility_tolerance':1e-9})
        assert pr.success
        y=pr.x
        if it%15==0:print(p,it,y[1],flush=True)
        if y[1]<target-1e-7:
            du=linprog(C[:,0],A_eq=C[:,1:].T,b_eq=[-1]+[0]*(d-2))
            if du.success and du.fun<target:
                active=np.flatnonzero(du.x>1e-9)
                mat=sp.Matrix(R[active,1:].T)
                sol=sp.linsolve((mat,sp.Matrix([-1]+[0]*(d-2))))
                if sol:
                    weights=list(next(iter(sol)))
                    pars=set.union(set(),*(w.free_symbols for w in weights))
                    weights=[w.subs({t:0 for t in pars}) for w in weights]
                    if all(w>=0 for w in weights):
                        den=sp.ilcm(*(w.q for w in weights))
                        bound=sum(z*int(R[i,0]) for z,i in zip(weights,active))
                        if bound<target_exact:
                            terms=[dict(mode=descriptions[i][0],co=descriptions[i][1],weight=int(w*den)) for i,w in zip(active,weights) if w]
                            data=dict(bound=str(bound),keys=[k for k,_ in mats],reps=reps,terms=terms)
                            (root/f'phase11_affine_pure_{p}.json').write_text(json.dumps(data,indent=2)+'\n')
                            print(p,'certified',float(bound),'squares',len(terms),flush=True)
                            return
        before=len(cuts)
        for i,(keys,M) in enumerate(mats):
            G=np.einsum('k,kij->ij',y,M)
            vals,vecs=np.linalg.eigh(G)
            for j in np.flatnonzero(vals<-1e-8):
                z=vecs[:,j]/max(abs(vecs[:,j]))
                for scale in (1,2,3,4,6,8,15,30,60,120,240,480):
                    t=np.rint(scale*z).astype(int)
                    if t@G@t<-1e-7:
                        add(i,t);break
        if before==len(cuts):
            print(p,'stopped',it,y[1],flush=True);return

if __name__=='__main__':search(int(sys.argv[1]))
