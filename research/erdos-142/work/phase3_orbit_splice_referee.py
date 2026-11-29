"""Independent all-epsilon splice referee. Run with Python, without arguments.

No imports from the splice program or its phase-partition / peeling modules.
Integrate independent sets from a vertical sweep, move by ordinary tuple
arithmetic, group genuine endpoint pairs by midpoint, and erase live rows
as their endpoints are peeled. Checks all 95,238 choices, including ties.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,product

from phase3_orbit_referee import vertical_sweep


@lru_cache(maxsize=30000)
def feasible(q,S):
    n=q//2
    groups=defaultdict(list)
    for x,y in S:groups[x%n,y%n].append((x,y))
    endpoints=defaultdict(list)
    total=Counter()
    for (a,b),(c,d) in combinations(S,2):
        i,j=a+c,b+d
        if i%2 or j%2:continue
        middle=(i//2%n,j//2%n)
        if middle not in groups:continue
        endpoints[a,b].append(((c,d),middle))
        endpoints[c,d].append(((a,b),middle))
        total[middle]+=1
    queue=deque(group for group in groups if not total[group])
    alive=set(S)
    while queue:
        for p in groups[queue.popleft()]:
            alive.remove(p)
            for partner,middle in endpoints[p]:
                if partner in alive:
                    total[middle]-=1
                    if total[middle]==0:queue.append(middle)
    return not alive


def variations(q,eps):
    weights=vertical_sweep(q,eps)
    windows=[set() for _ in range(36)]
    for x,y in product(range(q),repeat=2):
        windows[((12*x//q)%6)*6+(12*y//q)%6].add((x,y))
    def move(dx,dy):
        rows=[]
        for S,weight in weights.items():
            B=frozenset(((x+dx*(q//12))%q,(y+dy*(q//12))%q) for x,y in S)
            flips=[(B^S)&W for W in windows]
            rows.append((weight,S,flips))
        return rows
    return move,weights


def changed(rows,selection):
    for weight,S,flips in rows:
        for w in selection:S^=flips[w]
        yield weight,S


def main():
    eps=F(1,10000)
    zero,weights=variations(12,F(0))
    assert sum(weight*len(S) for S,weight in weights.items())/144==F(7,24)
    assert all(max(Counter((x%6,y%6) for x,y in S).values())<=2 for S in weights)
    cutoff,_=variations(12,F(1,36))
    late,late_weights=variations(12,F(1,12))
    assert sum(weight*len(S) for S,weight in late_weights.items())/144+F(4,144)==F(53,192)<F(7,24)
    stages={q:variations(q,eps)[0] for q in (12,24,36)}
    cnt=Counter()
    limit=F(0)
    for dx,dy in product(range(12),repeat=2):
        if dx==dy==0:continue
        base=zero(dx,dy)
        gains=[sum(weight*(len(S^flips[w])-len(S)) for weight,S,flips in base)
               for w in range(36)]
        tests={q:make(dx,dy) for q,make in stages.items()}
        mid=cutoff(dx,dy)
        for k in (1,2):
            for choice in combinations(range(36),k):
                cnt[k,'total']+=1
                if sum(gains[w] for w in choice)<=0:continue
                cnt[k,0]+=1
                for q,rows in tests.items():
                    if any(not feasible(q,S) for _,S in changed(rows,choice)):
                        break
                    cnt[k,q]+=1
                    if q==12:
                        midarea=sum(w*len(S) for w,S in changed(mid,choice))/144
                        limit=max(limit,midarea)
    assert [cnt[1,i] for i in ('total',0,12,24,36)]==[5148,980,100,10,0]
    assert [cnt[2,i] for i in ('total',0,12,24,36)]==[90090,26684,978,102,0]
    assert limit==F(1501,5184)<F(7,24)
    print('Independent PASS.',dict(cnt),'cutoff bound',limit)


if __name__=='__main__':
    main()
