"""Enumerate maximum three-progression-free sets in intervals and their one-site repairs."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations


def masks(n):
    rows=[[] for _ in range(n)]
    for y in range(n):
        for d in range(1,min(y,n-1-y)+1):
            triple=(y-d,y,y+d)
            for z in triple:
                rows[z].append(sum(1<<a for a in triple if a!=z))
    def rec(i,a,need):
        if need==0:
            yield a
            return
        while i<=n-need:
            if all(a&r!=r for r in rows[i]):
                yield from rec(i+1,a|1<<i,need-1)
            i+=1
    return rows,rec


def data(n,start):
    rows,rec=masks(n)
    size=start
    if next(rec(0,0,start+1),None) is not None:size+=1
    stats=[]
    for a in rec(0,0,size):
        pts=[i for i in range(n) if a>>i&1]
        donors={x:[] for x in pts}
        multi=[]
        for h in range(n):
            if a>>h&1:continue
            obs=[r for r in rows[h] if a&r==r]
            common=a
            for r in obs:common &= r
            assert obs
            for x in pts:
                if common>>x&1:donors[x].append(h)
            multi.append(len(obs))
        for x,priv in donors.items():
            kept=a^(1<<x)
            for y,z in combinations(priv,2):
                assert any((r&(1<<z)) and (r&kept) for r in rows[y])
        stats.append((multi.count(1),max(map(len,donors.values())),
                      sum(map(len,donors.values())),min(multi,default=0)))
    return size,stats


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('N',type=int,default=28,nargs='?')
    nmax=parser.parse_args().N
    size=0
    for n in range(1,nmax+1):
        size,stats=data(n,size)
        if n>=4:
            print(n,size,len(stats),[(min(v),max(v)) for v in zip(*stats)],flush=True)
