# restrict2.py -- density-increment probe with a placement null.
# f: integer sequence of length m with no zero second difference; units = {(j,d): f(j-d)+f(j+d)-2f(j) = 1}.
# rho(f) = #units / P(m), P(l) = floor((l-1)^2/4) = number of index triples in a length-l progression.
# Restriction to Q = {a, a+s, ..., a+(l-1)s}: its units are the units of f with s | d whose 3 points lie in Q.
# Statistic G = max over proper progressions Q with l >= lmin of rho(f|Q)/rho(f)   (Q = whole [0,m) excluded).
# Null: same number of units at every step d, centres placed uniformly at random in [d, m-1-d];
#       this keeps the scale profile, so a G that the null also produces is a scale/fluctuation effect, not structure.
import sys, json, math, random
import numpy as np

def P(l): return (l-1)*(l-1)//4

def units_of(f):
    m=len(f); U=[]
    for j in range(m):
        for d in range(1,min(j,m-1-j)+1):
            D=f[j-d]+f[j+d]-2*f[j]
            assert D!=0, "zero second difference"
            if D==1: U.append((j,d))
    return U

PT={}
def ptab(L):
    if L not in PT:
        l=np.arange(L)[None,:]-np.arange(L)[:,None]+1       # length of [b,c]
        PT[L]=(l, np.where(l>=3,(l-1)**2//4,1))
    return PT[L]

def G(U, m, lmin):
    nU=len(U); rho=nU/P(m)
    if nU==0: return 0.0, None
    best=0.0; arg=None
    smax=(m-1)//(lmin-1)
    for s in range(1,smax+1):
        for a in range(s):
            L=len(range(a,m,s))
            if L<lmin: continue
            A=np.zeros((L,L))
            for (j,d) in U:
                if d%s==0 and (j-a)%s==0:
                    A[(j-d-a)//s,(j+d-a)//s]+=1
            S=np.cumsum(np.cumsum(A[::-1,:],axis=0)[::-1,:],axis=1)  # S[b,c] = #units with left>=b, right<=c
            lens,pt=ptab(L)
            ok=(lens>=lmin)
            if s==1: ok[0,L-1]=False                      # exclude the whole sequence
            if not ok.any(): continue
            R=np.where(ok,S/pt,-1.0)
            i=np.unravel_index(np.argmax(R),R.shape)
            if R[i]>best: best=float(R[i]); arg=(int(s),int(a+i[0]*s),int(lens[i]))
    return best/rho, arg

def null_G(U, m, lmin, reps, rng):
    prof={}
    for j,d in U: prof[d]=prof.get(d,0)+1
    out=[]
    for _ in range(reps):
        V=[]
        for d,k in prof.items():
            for j in rng.sample(range(d,m-d),k): V.append((j,d))
        out.append(G(V,m,lmin)[0])
    return out

if __name__=="__main__":
    seqfile=sys.argv[1]; reps=int(sys.argv[2]) if len(sys.argv)>2 else 200
    rng=random.Random(20261130)
    for line in open(seqfile):
        line=line.strip()
        if not line: continue
        f=[int(x) for x in line.split()]; m=len(f)
        U=units_of(f)
        rec={"m":m,"units":len(U),"rho":len(U)/P(m)}
        for th in (0.5,1/3):
            lmin=max(3,math.ceil(th*m))
            g,arg=G(U,m,lmin)
            nl=null_G(U,m,lmin,reps,rng)
            rec[f"lmin={lmin}"]={"G":g,"arg":arg,"null_mean":float(np.mean(nl)),"null_p95":float(np.percentile(nl,95)),
                                 "pct_null_below":float(np.mean([x<g-1e-12 for x in nl])),"null_min":float(min(nl))}
        print(json.dumps(rec),flush=True)
