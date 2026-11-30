"""Construct and check matched packets with equal digit moments through degree 3."""
from collections import Counter, defaultdict
from itertools import product
from math import isqrt

from phase31_defect_packets import encode, four_squares, words


def packet(q, k, free_steps, free_offsets):
    assert q >= 65536 and 43 <= k <= q // 200
    assert len(free_steps) == len(free_offsets) == k - 43
    bound = isqrt(q // (100*k))
    assert all(1 <= x <= bound for x in free_steps)
    assert all(abs(x) <= q // 100 for x in free_offsets)
    v = q // 2 + 2
    R = q + v - 3
    W = ((q-1)*(q-2) + v*(v-1)) // 2
    b0 = W // R
    need = R - sum(x*x for x in free_steps) - 39
    j = next(j for j in range(8) if (need-3*j) % 8 == 4)
    a,b,c,d = four_squares((need-3*j)//4)
    roots = tuple(map(abs, (a+b+c+d,a-b+c-d,a+b-c-d,a-b-c+d)))
    largest = max(range(4), key=roots.__getitem__)
    steps = tuple(free_steps) + (2,)*j + (1,)*(39-j) + roots
    assert sum(x*x for x in steps) == R and roots[largest]**2 > q//4
    centers = [b0 + x for x in free_offsets] + [b0]*43
    residual = W - sum(b*x*x for b,x in zip(centers,steps))
    delta, rem = divmod(residual, roots[largest]**2)
    assert abs(delta) <= q//100
    centers[k-4+largest] += delta
    for i in range(k-43+j,k-4):
        add=min(rem,q//16-2)
        centers[i]+=add
        rem-=add
    assert rem == 0 and sum(b*x*x for b,x in zip(centers,steps)) == W
    assert all(0 <= b-x < b < b+x < q/2 for b,x in zip(centers,steps))
    return steps, tuple(centers)


def signature(steps,centers):
    return (sum(steps),sum(t*b for t,b in zip(steps,centers)),
            sum(3*b*b*t+t**3 for t,b in zip(steps,centers)))


def small_replay():
    q,k=65536,45
    pools=defaultdict(list)
    for steps in product(range(1,4),repeat=2):
        for offsets in product((-250,0,250),repeat=2):
            t,b=packet(q,k,steps,offsets)
            pools[signature(t,b)].append((t,b))
    shells=Counter()
    triples=set()
    distinct_steps=0
    for pool in pools.values():
        for t,b in pool:
            for u,c in pool:
                X,Y,Z=words(q,t,u,b,c)
                for row in (X,Y,Z):
                    for i in (4,6):
                        row[i]-=q-1-(q//2+2)
                    assert sum(2*x>=q for x in row)==4
                moments={tuple(sum(x**a for x in row) for a in (1,2,3)) for row in (X,Y,Z)}
                assert len(moments)==1
                triple=tuple(encode(q,row) for row in (X,Y,Z))
                assert triple[0]<triple[1]<triple[2] and triple[0]+triple[2]==2*triple[1]
                assert triple not in triples
                triples.add(triple)
                shells[next(iter(moments))]+=1
                distinct_steps+=t!=u
    assert distinct_steps and len(triples)*len(pools)>=81**2
    print("81 packets,",len(triples),"distinct integer progressions on",len(shells),
          "triple-moment shells,",distinct_steps,"with unequal step vectors.")


def log_bounds(m):
    q=2**m
    k=m//2
    d=2*k+8
    U=isqrt(2*q)+1
    sig=(k*U+1)*(k*q*U+1)*(k*(3*q*q*U+U**3)+1)
    shells=(d*q+1)*(d*q*q+1)*(d*q**3+1)
    L=2*(q//100)+1
    B=isqrt(q//(100*k))
    nlog=m*d
    size=2*(k-43)*(L.bit_length()-1)-(sig*shells-1).bit_length()
    rows=size+2*(k-43)*(B.bit_length()-1)
    return size, (10**6*(rows-nlog))//nlog


if __name__=="__main__":
    small_replay()
    for m in (100,200,800,2000,10000):
        size,exponent=log_bounds(m)
        print("log2 q",m,"d",2*(m//2)+8,"log2 |S| >=",size,
              "log(AP count / |S|) / log(N) >=",str(exponent)+"/1000000")
