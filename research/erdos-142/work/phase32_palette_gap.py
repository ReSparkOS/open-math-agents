"""Full mixed-prime graph and independent cap-palette tests using only integer arithmetic."""
from collections import Counter
from itertools import combinations

def cap_catalogue(n, keep_min=6):
    mid = pow(2,-1,n)
    conflict = [[0]*n for _ in range(n)]
    for x,y in combinations(range(n),2):
        forbidden={(2*x-y)%n,(2*y-x)%n,((x+y)*mid)%n}
        conflict[x][y]=conflict[y][x]=sum(1<<t for t in forbidden)
    caps=[]
    counts=Counter()
    def expand(mask, remaining, used):
        counts[len(used)]+=1
        if len(used)>=keep_min:
            caps.append(mask)
        while remaining:
            bit=remaining & -remaining
            remaining ^= bit
            x=bit.bit_length()-1
            allowed=remaining
            for y in used:
                allowed &= ~conflict[x][y]
            expand(mask|bit,allowed,used+[x])
    expand(0,(1<<n)-1,[])
    return caps,counts

def audit_partitions(caps):
    n=35
    maximum=[c for c in caps if c.bit_count()==9]
    accepted=set(caps)
    all_sites=(1<<n)-1
    rows={tuple(sorted((x,(x+t)%n,(x+2*t)%n))) for x in range(n) for t in range(1,n)}
    row_bits=[sum(1<<x for x in triple) for triple in rows]
    pairs=0
    residual_histogram=Counter()
    partition=None
    for i,a in enumerate(maximum):
        for j,b in enumerate(maximum[:i]):
            if a&b: continue
            pairs+=1
            for c in maximum[:j]:
                if (a|b)&c: continue
                rest=all_sites^(a|b|c)
                assert rest.bit_count()==8 and rest not in accepted
                bad=[e for e in row_bits if e&rest==e]
                assert bad
                residual_histogram[len(bad)]+=1
                if partition is None:
                    sub=rest
                    while sub:
                        if all((e&sub)!=e and (e&(rest^sub))!=e for e in bad):
                            partition=(a,b,c,sub,rest^sub)
                            break
                        sub=(sub-1)&rest
    assert partition is not None
    print("disjoint pairs of 9-caps",pairs,"remaining 8-site progression counts",dict(sorted(residual_histogram.items())))
    # On 34 retained sites at least two classes must have size nine and a third at least eight.
    large=[c for c in caps if c.bit_count()>=8]
    tested=0
    for i,a in enumerate(maximum):
        for b in maximum[:i]:
            if a&b: continue
            rest=all_sites^(a|b)
            for c in large:
                if c&rest!=c: continue
                left=rest^c
                for j in range(n):
                    if (left>>j)&1:
                        tested+=1
                        assert left^(1<<j) not in accepted
    w33=[0x28802836,0x581440141,0x141b0288,0x20220d000]
    assert all(x in accepted for x in w33)
    assert all((a&b)==0 for a,b in combinations(w33,2))
    assert sum(x.bit_count() for x in w33)==33
    print("34-site fourth-class failures",tested,"33-site witness masks",list(map(hex,w33)))
    print("a five-color cap partition",[[i for i in range(n) if c>>i&1] for c in partition])
    assert set.union(*(set(i for i in range(n) if m>>i&1) for m in partition))==set(range(n))
    for part in partition: assert all((e&part)!=e for e in row_bits)

def audit(q,p,f):
    n=q*p
    w=[i for i in range(n) if i%p==f[i%q]]
    checked=0
    for x,z in combinations(w,2):
        y=((x+z)*pow(2,-1,n))%n
        assert y not in w
        checked+=1
    assert len(w)==q
    print("input",q,"output",p,"tag histogram",dict(sorted(Counter(f).items())),"cyclic endpoint pairs checked",checked)
    return w

def main():
    logs={pow(3,j,17):j for j in range(16)}
    f=[0]+[pow(3,logs[x],5) for x in range(1,17)]
    print("17-term CRT witness",audit(17,5,f))
    cs17,counts17=cap_catalogue(17,1)
    m17=max(counts17)
    big=[a for a in cs17 if a.bit_count()==m17]
    pair=next((a,b) for a,b in combinations(big,2) if a&b==0)
    print("17-site maximum for two cap classes",2*m17,"witness masks",list(map(hex,pair)))
    a=(0,5,0,7,7)
    b=(0,1,0,1,1,-1,0)
    f=[(a[x%5]+8*b[x%7])%11 for x in range(35)]
    audit(35,11,f)
    assert all(t in f for t in (8,0,3))
    for n in (5,11,35):
        caps,counts=cap_catalogue(n)
        maximum=max(counts)
        print("cyclic modulus",n,"maximum cap",maximum,"number of maximum caps",counts[maximum])
        if n==35:
            assert maximum==9
            audit_partitions(caps)
if __name__=='__main__':
    main()

