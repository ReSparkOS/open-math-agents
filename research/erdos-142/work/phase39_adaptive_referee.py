"""Independent parity-split enumeration and exact character-sum verifier on [0,27)."""
from collections import Counter
from itertools import combinations,product

def thirds(x):
    return (x%3,x//3%3,x//9)
def cap(S):
    doubled={2*x for x in S}
    return all(a+b not in doubled for a,b in combinations(S,2))
def candidates(n):
    out=[]
    for bits in range(1<<n):
        S=[x for x in range(n) if bits>>x&1]
        if cap(S):out.append((bits,S))
    return out
def sites():
    odds=[]
    for mask,O in candidates(13):
        forbidden=0
        for a,b in combinations(O,2):
            if (a+b)%2:forbidden|=1<<((a+b+1)//2)
        odds.append((mask,O,forbidden))
    for e,E in candidates(14):
        excluded=0
        for a,b in combinations(E,2):
            if (a+b)%2:excluded|=1<<((a+b-1)//2)
        for o,O,forbidden in odds:
            if len(E)+len(O)>=9 and not (e&forbidden or o&excluded):
                yield sorted([2*x for x in E]+[2*x+1 for x in O])
def line_data():
    out={}
    for a,b,c in combinations(range(27),3):
        u,v,w=map(thirds,(a,b,c))
        if any((x+y+z)%3 for x,y,z in zip(u,v,w)):continue
        I=tuple(i for i in range(3) if u[i]!=v[i])
        d=tuple((v[i]-u[i])%3 for i in range(3))
        out[(a,b,c)]=(I,d,u)
    return out
axes=list(combinations(range(3),2))+[(0,1,2)]
frequencies=list(product(range(3),repeat=3))
def code(t,x):return sum(f*d for f,d in zip(t,thirds(x)))%3
phase={t:[sum(1<<x for x in range(27) if code(t,x)==j) for j in range(3)] for t in frequencies}
def contribution(t,I,d,u):
    if any(t[j] and j not in I for j in range(3)) or sum(x*y for x,y in zip(t,d))%3:return 0
    z=sum(t[i]*(1-u[i]) for i in I)%3
    return 3**(3-len(I))*(2 if z==0 else -1)
def main():
    line=line_data()
    tables={J:{tuple(xs):[(t,contribution(t,I,d,u)) for t in frequencies if any(t) and all(t[i]==0 for i in set(range(3))-set(J))]
                     for xs,(I,d,u) in line.items() if set(I)<=set(J)} for J in axes}
    table=Counter()
    for A in sites():
        triples=[z for z in combinations(A,3) if z in line]
        bits=sum(1<<x for x in A)
        best=0
        for J in axes:
            hit=[tables[J][z] for z in triples if z in tables[J]]
            if not hit:continue
            scores=[(col[0][0],sum(v for _,v in col)) for col in zip(*hit)]
            low=min(v for _,v in scores)
            assert low<0
            best=max(best,*[(bits&ph).bit_count() for t,v in scores if v==low for ph in phase[t]])
        table[len(A),best]+=1
    print('independent counts by (cap size, best phase count):',sorted(table.items()))
    assert table==Counter({(9,0):60,(9,3):72,(9,4):2614,(9,5):6620,(9,6):1044,
                           (10,4):68,(10,5):470,(10,6):120,(11,5):6,(11,6):6})
    ev=max(len(s) for _,s in candidates(14));od=max(len(s) for _,s in candidates(13))
    print('largest even- and odd-part sizes:',ev,od)
if __name__=='__main__':main()

