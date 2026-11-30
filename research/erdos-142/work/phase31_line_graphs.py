"""Enumerate scalar maps whose graphs contain no proper AP, modulo affine additions."""
import argparse
from collections import Counter
from itertools import combinations

def scan(p,limit=0):
    if p<3 or any(p%i==0 for i in range(2,int(p**.5)+1)):
        raise ValueError("odd prime required")
    h=(p+1)//2
    rules=[[] for _ in range(p)]
    for x,z in combinations(range(p),2):
        y=(x+z)*h%p
        pos=max(x,y,z)
        if y==pos: rules[pos].append((x,z,h,h))
        elif x==pos: rules[pos].append((y,z,2,-1))
        else: rules[pos].append((y,x,2,-1))
    # Interpolate through the normalized f(0)=f(1)=0 by Newton differences.
    counts=Counter(); specs=Counter(); example={};f=[0]*p
    nodes=0
    def rec(i):
        nonlocal nodes
        if i==p:
            col=f.copy();degree=0
            for j in range(1,p):
                col=[(b-a)%p for a,b in zip(col,col[1:])]
                if col[0]:degree=j
            counts[degree]+=1
            spectrum={(f[x]+f[z]-2*f[(x+z)*h%p])%p for x,z in combinations(range(p),2)}
            assert 0 not in spectrum
            specs[len(spectrum)]+=1
            example.setdefault(degree,tuple(f))
            return
        nodes+=1
        bans={(c*f[a]+d*f[b])%p for a,b,c,d in rules[i]}
        for value in range(p):
            if value not in bans:
                f[i]=value;rec(i+1)
            if limit and sum(counts.values())>=limit:return
    rec(2)
    return counts,specs,example,nodes

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('prime',type=int,nargs='+')
    a.add_argument('--limit',type=int,default=0)
    args=a.parse_args()
    for p in args.prime:
        c,s,ex,n=scan(p,args.limit)
        print('p',p,'degree counts',dict(sorted(c.items())),'nonzero second difference spectrum sizes',dict(sorted(s.items())),'search nodes',n,flush=True)
        for d in sorted(ex):
            if d>2:print('sample at degree',d,ex[d],flush=True)

