"""Exact finite referees for asymmetric sheets, using only the standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from phase35_asymmetric_cells import bad_rows, check


def certify_centres(modulus):
    sites=list(product(range(modulus),repeat=2))
    o=(0,0)
    def double(x):
        return tuple(2*t % modulus for t in x)
    def row(x,y,z):
        return all((a+c-2*b)%modulus == 0 for a,b,c in zip(x,y,z))
    totals=Counter()
    for u,v in combinations(sites[1:],2):
        c=[o,u,v]
        doubles=list(map(double,c))
        sizes=sorted(Counter(doubles).values(),reverse=True)
        rows=[(i,j,k) for j in range(3)
              for i,k in combinations([a for a in range(3) if a!=j],2)
              if row(c[i],c[j],c[k])]
        if sizes == [2,1]:
            d=[int(doubles.count(double(x))==2) for x in c]
            assert all(d[i]+d[k]>2*d[j] for i,j,k in rows)
        if sizes == [3]:
            assert not rows
        totals[tuple(sizes)]+=1
    print('all normalized centre triples modulo',modulus,'double classes',dict(sorted(totals.items())))


def exact_grid_gate(m,pole,ratio):
    """Rule out m^2+1 occupied cells by exhaustive break on the larger sheet."""
    n=m*m
    fs=bad_rows(m,pole,ratio)
    full=(1<<n)-1
    ban=[0]*(1<<n)
    edges=[[] for i in range(n)]
    for f in fs:
        xs=[v for v in f if v<n]
        ys=[v-n for v in f if v>=n]
        assert xs and ys
        if len(ys)==1:
            ban[sum(1<<v for v in xs)] |= 1<<ys[0]
        else:
            assert len(xs)==1 and len(ys)==2
            edges[xs[0]].append(tuple(ys))
    # For every choice of P0, forbid the P1 cells excluded by its subsets.
    for i in range(n):
        bit=1<<i
        for start in range(bit,1<<n,bit*2):
            for k in range(start,start+bit):
                ban[k] |= ban[k^bit]
    remain=0
    for a in range(1<<n):
        na=a.bit_count()
        if 2*na < n+1: continue  # sheet labels can be swapped
        need=n+1-na
        b=full^ban[a]
        if b.bit_count()<need: continue
        adj=[0]*n
        for i in range(n):
            if a>>i&1:
                for x,y in edges[i]:
                    adj[x]|=1<<y
                    adj[y]|=1<<x
        def independent(mask):
            if mask.bit_count()<need: return False
            for i in range(n):
                if mask>>i&1 and (other:=adj[i]&mask):
                    bit=other&-other
                    return independent(mask^(1<<i)) or independent(mask^bit)
            return True
        remain+=1
        assert not independent(b), (m,pole,ratio,a)
    assert check(m,fs,set(range(n)))==(full,0)
    print(f'm={m}, pole={pole}, ratio={ratio}, {len(fs)} exact forbidden subsets, '
          f'{remain} residual independence searches, sharp area 1/4')


if __name__=='__main__':
    for q in (4,6,9,12):
        certify_centres(q)
    for m in (2,3,4):
        for pole,ratio in [((F(1,2),F(1,2)),F(1)),((F(-1),F(0)),F(4)),
                           ((F(-3),F(-1)),F(1))]:
            exact_grid_gate(m,pole,ratio)
