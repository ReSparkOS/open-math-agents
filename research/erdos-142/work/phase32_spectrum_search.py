"""Exact minimum centered-difference spectrum on mixed prime cycles; standard Python."""
from argparse import ArgumentParser
from itertools import combinations
from math import isqrt


def prime(n):
    return n >= 2 and all(n%i for i in range(2,isqrt(n)+1))


def spectrum(f,p):
    q=len(f)
    return {(f[(x+d)%q]+f[(x-d)%q]-2*f[x])%p
            for x in range(q) for d in range(1,(q+1)//2)}


def recover(delta,p):
    q=len(delta)
    slopes=[0]
    for j in range(1,q):
        slopes.append((slopes[-1]+delta[j])%p)
    shift=-sum(slopes)*pow(q,-1,p)%p
    f=[0]
    for s in slopes[:-1]:
        f.append((f[-1]+s+shift)%p)
    assert all((f[(i+1)%q]-2*f[i]+f[i-1])%p==delta[i] for i in range(q))
    return tuple(f)


def witness(q,p,target):
    allowed=set(target)
    tri=[(m,tuple(range(1,m+1))+tuple(range(m-1,0,-1))) for m in range(2,(q+1)//2)]
    adj={(a,b):tuple(c for c in target if (a+2*b+c)%p in allowed)
         for a in target for b in target}
    path=[]
    def scan():
        if len(path)==q:
            if sum(path)%p or path[0] not in adj[path[-2],path[-1]] or path[1] not in adj[path[-1],path[0]]:
                return None
            f=recover(path,p)
            return f if spectrum(f,p)<=allowed else None
        options=target if len(path)<2 else adj[path[-2],path[-1]]
        for v in options:
            path.append(v)
            ok=True
            for m,weights in tri[1:]:
                if len(weights)>len(path):
                    break
                if sum(x*y for x,y in zip(weights,path[-len(weights):]))%p not in allowed:
                    ok=False
                    break
            if ok:
                ans=scan()
                if ans is not None:
                    return ans
            path.pop()
        return None
    return scan()


def multiplicative_orbits(p,size):
    seen=set()
    for tail in combinations(range(2,p),size-1):
        s=(1,*tail)
        if s in seen:
            continue
        for a in s:
            scale=pow(a,-1,p)
            seen.add(tuple(sorted(x*scale%p for x in s)))
        yield s


def solve(q,p,max_size,list_all):
    assert q!=p and q>=5 and p>=7 and prime(q) and prime(p)
    for size in range(1,min(p-1,max_size)+1):
        tested=0
        worked=[]
        for s in multiplicative_orbits(p,size):
            tested+=1
            f=witness(q,p,s)
            if f is not None:
                assert spectrum(f,p)==set(s)
                worked.append((s,f))
                if not list_all:
                    break
        if worked:
            print("q",q,"p",p,"min",size,"first spectrum and f",worked[0],
                  "optimal spectrum orbits",len(worked) if list_all else "not tallied",flush=True)
            return size,tested,worked
    print("q",q,"p",p,"excluded sizes through",max_size,flush=True)
    return None


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--pair",nargs=2,action="append",type=int)
    parser.add_argument("--cap",type=int,default=8)
    parser.add_argument("--all",action="store_true")
    args=parser.parse_args()
    for q,p in args.pair or [(5,7),(5,11),(5,13),(5,17),(7,11),(7,13),(11,7),(11,13)]:
        solve(q,p,args.cap,args.all)
