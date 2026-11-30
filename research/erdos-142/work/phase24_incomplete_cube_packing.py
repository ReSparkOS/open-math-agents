"""Three-direction packing referee and maxima in short integer intervals; no dependencies."""
from itertools import combinations
from collections import Counter
from fractions import Fraction
from functools import lru_cache


def qset(ds):
    out={0}
    for d in ds:
        out |= {x+d for x in out}
    return out


def parts(A,ds):
    Q=qset(ds)
    return [x for x in A if all(x+u in A for u in Q)]


def certify(A,ds):
    n=len(A)
    for k in ds:
        others=[i for i in ds if i!=k]
        Q=qset(others)
        ts=parts(A,others)
        owner={t+u:t for t in ts for u in Q}
        assert len(owner)==len(ts)*len(Q)
        full=len(parts(A,ds))*2**len(ds)
        b=n-len(owner)
        E=n-2*sum(x+k in A for x in A)
        for t in ts:
            cube={t+u for u in Q}
            neigh={(x,side,y) for x in cube for side in (-1,1) if (y:=x+side*k) in A}
            good=[(x,side,owner[y]) for x,side,y in neigh if y in owner]
            if not good: continue
            x,side,target=good[0]
            dest={target+u for u in Q}
            assert all(d==side and y in dest for _,d,y in neigh)
            if target!=t+side*k: assert len(neigh)<=len(Q)//2
        assert n-full<=2*E+2*b


def maxima(N):
    best=0
    found=[]
    def search(mask,remaining,chosen):
        nonlocal best,found
        if chosen>best: best=chosen; found=[]
        if chosen==best: found.append(mask)
        while chosen+remaining.bit_count()>=best and remaining:
            v=remaining&-remaining; y=v.bit_length()-1; remaining^=v
            rx=mask; child=remaining
            while rx:
                b=rx&-rx; rx^=b
                child &= ~(1<<(2*y-b.bit_length()+1))
            search(mask|v,child,chosen+1)
    search(0,(1<<N)-1,0)
    return best,found


def main():
    # Exhaust small integer caps with three observable geometic shifts via
    # coordinate traces from full boxes, including large, unoccupied gaps.
    # Every tested subset of the binary 4-cube is a genuine integer cap.
    ds=(1,5,25,125)
    cube=sorted(qset(ds))
    for s in range(1<<len(cube)):
        # A deterministic sparse sample of larger masks plus all tiny/large masks.
        if s.bit_count() not in (0,1,2,13,14,15,16) and s%97: continue
        A={y for i,y in enumerate(cube) if s>>i&1}
        certify(A,ds)
        certify(A,ds[:3])
    # Twisted square-pair extremizer for exact first two colors.
    A={0,1,5,6,26,27,31,32}
    assert all((2*y-x not in A) for x,y in combinations(sorted(A),2))
    certify(A,(1,5,25))
    assert [len(A)-2*sum(x+d in A for x in A) for d in (1,5,25)]==[0,0,4]
    print("Anisotropic constant 2 attained by 8 points; recursive packing verified on defective binary-cube controls.")
    for N in (26,28,30,31,32,33,36,40,41):
        n,solutions=maxima(N)
        h=Counter()
        best=0; witness=None
        for m in solutions:
            A={x for x in range(N) if m>>x&1}
            certify(A,(1,5,25))
            overlaps=tuple((m&(m>>i)).bit_count() for i in (1,5,25))
            h[sum(overlaps)]+=1
            if min(overlaps)>best: best=min(overlaps);witness=(overlaps,sorted(A))
        print(f"N={N}, r3={n}, maximizers={len(solutions)}, max min(Ci)/n={Fraction(best,n)}, max sum(Ci)={max(h)}, attaining max sum={h[max(h)]}",flush=True)
        if N==41 and witness: print("Max-min witness for N=41:",witness)


if __name__=="__main__": main()
