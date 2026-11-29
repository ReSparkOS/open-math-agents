from itertools import combinations,product
import numpy as np


def small():
    p=13
    pairs=list(combinations(range(p),2))
    keys=[(0,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,12)]
    reps=[(0,1),(0,1,3),(0,1,4),(0,1,3,4),(0,1,3,9),(0,1,3,11)]
    def key(t):
        return min(tuple(sorted((a*x+b)%p for x in t)) for a in range(1,p) for b in range(p))
    ind={t:i for i,r in enumerate(reps) for t in {tuple(sorted((a*x+b)%p for x in r)) for a in range(1,p) for b in range(p)}}
    labels=[keys.index(min(tuple(sorted((a*x)%p for x in ij)) for a in range(1,p))) for ij in pairs]
    H=np.zeros((6,7,7),dtype=int)
    for i,x in enumerate(pairs):
        for j,y in enumerate(pairs):
            c=ind.get(tuple(sorted(set(x+y))))
            if c is not None:H[c,labels[i],labels[j]]+=1
    tables={}; M=np.array([[20,0,0],[5,2,3],[15,-6,-9],[10,-8,-6],[0,12,0],[0,0,12]])
    for z in product((-1,0,1),repeat=7):
        if not any(z) or next(x for x in z if x)<0:continue
        cardinal=sum(v!=0 for v in z)
        row=np.einsum('i,kij,j->k',z,H,z)
        c,a,b=map(int,row@M)
        if c>8000:continue
        vals=tables.setdefault((a,b),{})
        if cardinal not in vals or c<vals[cardinal][0]:vals[cardinal]=(c,z)
    ans=None
    for (a,b),xs in tables.items():
        for (i,j),ys in tables.items():
            k=(-a-i,-b-j)
            for t,(c,z) in xs.items():
                for u,(d,w) in ys.items():
                    for v,(e,h) in tables.get(k,{}).items():
                        if c+d+e<0:
                            value=(t+u+v,max(t,u,v),c+d+e)
                            if ans is None or value<ans[0]:ans=(value,[z,w,h])
    print(ans)
    for z in ans[1]:
        row=np.einsum('i,kij,j->k',z,H,z)
        print(row,(row@M))

if __name__=='__main__':small()
