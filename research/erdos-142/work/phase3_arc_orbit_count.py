"""Exhaust the quarter-grid midpoint tests on cyclic half-density words.

Generate one binary necklace representative, then weight by its period.
The test uses integer bit rotations to reflect the occupied 4N-grid sites.
No imports from either earlier checker. Run with the Python standard library.
"""
from math import comb


def necklaces(n):
    a = [0]*(n+1)
    def visit(t,p,ones):
        if ones > n//2 or ones+n-t+1 < n//2:
            return
        if t == n+1:
            if n%p == 0:
                yield a[1:],p
            return
        a[t] = a[t-p]
        yield from visit(t+1,p,ones+a[t])
        if a[t-p] == 0:
            a[t] = 1
            yield from visit(t+1,t,ones+1)
    yield from visit(1,1,0)


def gap_family(word):
    n = len(word)
    runs = {0:[],1:[]}
    for i,b in enumerate(word):
        if word[i-1] == b:
            continue
        length=1
        while word[(i+length)%n]==b:
            length+=1
        runs[b].append(length)
    return len(runs[1])==1 or (len(runs[1])==2 and sorted(runs[1])==sorted(runs[0]))


def inspect(n):
    m=n//2
    size=4*n
    full=(1<<size)-1
    def rotate(v,k):
        return ((v<<k)&full)|(v>>(size-k))
    def exposed(s):
        reflection=rotate(int(format(s,'0%db'%size)[::-1],2),1)
        centers=(s|(s>>(2*n)))&((1<<(2*n))-1)
        while centers:
            bit=centers&-centers
            centers-=bit
            y=bit.bit_length()-1
            fixed=bit|(bit<<(2*n))
            if not (s&rotate(reflection,2*y)&~fixed):
                yield fixed
    total=accepted=closed=0
    for w,period in necklaces(n):
        total+=period
        s=sum(15<<(4*i) for i,b in enumerate(w) if b)
        first=list(exposed(s))
        if not first:
            assert not gap_family(w)
            closed+=period
            continue
        while first:
            s &= ~sum(first)
            first=list(exposed(s)) if s else []
        assert not s and gap_family(w)
        accepted+=period
    assert total==comb(n,m)
    assert accepted==2*m*m-(m if m%2==0 else 0)
    assert total==accepted+closed
    return total,accepted,closed


if __name__=='__main__':
    combined=[0,0,0]
    for n in range(4,25,2):
        counts=inspect(n)
        print(n,*counts)
        combined=[x+y for x,y in zip(combined,counts)]
    assert combined==[3660538,1256,3659282]
    print('N=4..24:',*combined)
