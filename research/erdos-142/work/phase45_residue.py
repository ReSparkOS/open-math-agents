"""Exact finite examples and recurrence checks for integer second differences."""

from collections import Counter
from fractions import Fraction as Q
from math import gcd


def curv(f, j, d):
    return f[j-d] + f[j+d] - 2*f[j]


def counts(f):
    out = Counter()
    for d in range(1,(len(f)+1)//2):
        for j in range(d,len(f)-d):
            v = curv(f,j,d)
            assert v, (j,d)
            out[d] += v == 1
    return out


def height(vectors):
    # A finite integer linear form separates every nonzero coordinate curvature.
    maxval = max(abs(n) for v in vectors for n in v)
    base = 4*maxval+5
    quad = [sum(x*(x-1)//2 for x in v) for v in vectors]
    multiplier = 4*max(map(abs,quad))+5
    return [s+multiplier*sum(x*base**i for i,x in enumerate(v))
            for v,s in zip(vectors,quad)]


def integrate(a):
    f=[0,0]
    for delta in a:
        f.append(2*f[-1]-f[-2]+delta)
    return f


def two_steps(a,b,N):
    g = gcd(a,b)
    ap,bp=a//g,b//g
    coords=[]
    for x in range(N):
        h=x%g
        k=(x-h)//g
        i=k*pow(ap,-1,bp)%bp
        t=(k-ap*i)//bp
        coords.append((h,t,i))
    f=height(coords)
    hits=counts(f)
    assert hits[b]==N-2*b
    assert hits[a]==sum(0<coords[j][2]<bp-1 for j in range(a,N-a))
    print(f'globally zero-free, (a,b)=({a},{b}), radius-a units={hits[a]}/{N-2*a}, radius-b units={hits[b]}/{N-2*b}')


def digits(n, radices):
    out=[]
    for r in radices:
        out.append(n%r)
        n//=r
    assert not n
    return out


def dyadic(k):
    M=4**k
    coords=[(0,*digits(x,[4]*k),*([0]*(k+1))) for x in range(M)]
    coords.extend((1,*([0]*k),*digits(x,[2]+[4]*(k-1)+[2])) for x in range(M))
    hits=counts(height(coords))
    target=[hits[2**j] for j in range(2*k-1)]
    assert min(target)>=M//2
    print(f'all dyadic radii through {M//4}, N={2*M}, exact genuine counts={target}')


def rational_mask(m):
    a=[Q(1,4)+(-1)**i*(Q(3,4)-Q(3*i,2*m)) for i in range(m+1)]
    assert a[0]==a[-1]==1 and all(v and v.denominator%2 for v in a)
    f=integrate(a)
    hits=counts(f)
    assert hits[1]==2 and hits[2]==m-1
    for d in range(1,(len(f)+1)//2):
        for j in range(d,len(f)-d):
            expected=Q(d*d,4) if d%2==0 else Q(d*d-1,4)+a[j-1]
            assert curv(f,j,d)==expected
    for H in (3,5,8,16) if m==5 else (12,16):
        mod=2**H
        modf=[int(Q(u).numerator*pow(Q(u).denominator,-1,mod)%mod) for u in f]
        for d in range(1,(len(f)+1)//2):
            for j in range(d,len(f)-d):
                residue=curv(modf,j,d)%mod
                assert residue
                assert curv(f,j,d)!=1 or residue==1
    if m==5:
        print('eight-site rational curvatures',','.join(str(v) for v in a),'; all 6 requested units and all 12 nonzeros at h=3,5,8,16')


def finite_sieve(N,H):
    f=[2**H*j*j+int(j<N//5 or j>=4*N//5) for j in range(N)]
    hits=Counter()
    for d in range(1,(N+1)//2):
        for j in range(d,N-d):
            v=curv(f,j,d)
            assert v>1
            if v%2==1:
                hits['odd']+=1
            if v%2**H==1:
                hits['mod']+=1
    masks=[Counter(f[j]%2 for j in range(s,N,2)) for s in (0,1)]
    assert hits['odd']==sum(a[0]*a[1] for a in masks)
    # For N divisible by 10, both parity classes sample trapezoids without roundoff.
    assert hits['mod']==N*N//10
    print(f'N={N}, modulus={2**H}, odd={hits["odd"]}, modular units={hits["mod"]}, true units=0')


def recurrence():
    cases=0
    for length in range(2,18):
        for x in range(-18,19):
            for y in range(-18,19):
                a=[x,y]
                while len(a)<length:
                    a.append(1-2*a[-1]-a[-2])
                f=integrate(a)
                if all(curv(f,j,d) for d in range(1,(len(f)+1)//2)
                       for j in range(d,len(f)-d)):
                    sites=[i for i,v in enumerate(a) if v==1]
                    assert len(sites)<=2
                    assert len(sites)<2 or sites[1]==sites[0]+1
                    assert length<7 or len(sites)<=1
                    cases+=1
    print(f'{cases} globally zero-free integer run fixtures checked')


def parity_tree(k):
    N=2**k
    row_masks=[]
    for s in range(k-1):
        row_masks.append([(1 << x) | (1 << z) for x in range(N) for z in range(x+1,N)
                          if (z-x) % (2**(s+2)) == 2**(s+1)])
    # Store U_t in units of N^2 for integer checks.
    for mask in range(1<<N):
        level=[]
        for t in range(1,k+1):
            groups=2**t
            size=N//groups
            totals=[size-2*sum(mask >> j & 1 for j in range(r,N,groups)) for r in range(groups)]
            level.append(groups*sum(x*x for x in totals))
        cost=0
        for s,edges in enumerate(row_masks):
            odd=sum((mask & e).bit_count()==1 for e in edges)
            numer=N*N-2*level[s]+level[s+1]
            assert 2*N*N*odd == len(edges)*numer
            cost+=max(0,numer-N*N)
        assert cost<=N*N-level[0]
    print(f'all {1<<N} parity masks on {N} sites satisfy exact valuation balance')


if __name__=='__main__':
    for a,b in ((1,2),(1,3),(1,5),(4,6),(7,5),(12,8)):
        two_steps(a,b,120)
    dyadic(3)
    dyadic(4)
    for m in (5,7,11,13):
        rational_mask(m)
    for N,H in ((50,3),(100,16),(400,30)):
        finite_sieve(N,H)
    recurrence()
    parity_tree(4)
