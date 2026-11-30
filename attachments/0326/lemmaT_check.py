# G2: independent brute-force check of Lemma T (board 0316) and its corollary.
# Lemma T: digits in {0..t-1}, t=floor((b-1)/4)+1, base b, sphere sum v_j^2=R.
# Claim: no nonconstant k>=5 term sequence in S_R with vanishing third differences.
import itertools, math, sys
from collections import defaultdict
def spheres(b,d,t):
    S=defaultdict(list)
    for v in itertools.product(range(t),repeat=d):
        S[sum(x*x for x in v)].append(sum(x*b**j for j,x in enumerate(v)))
    return S
def count(Sset, L):
    # number of nonconstant L-term sequences with Delta^3=0 inside Sset (L>=4)
    n=0; Sl=sorted(Sset)
    for s0 in Sl:
        for s1 in Sl:
            for s2 in Sl:
                if s0==s1==s2: continue
                seq=[s0,s1,s2]; ok=True
                while len(seq)<L:
                    nx=3*seq[-1]-3*seq[-2]+seq[-3]
                    if nx not in Sset: ok=False;break
                    seq.append(nx)
                if ok: n+=1
    return n
tot5=tot4=ctrl_box=ctrl_digit=0; nsph=0
for b in range(4,22):
    for d in range(1,5):
        t=(b-1)//4+1
        if t**d>3000: continue
        S=spheres(b,d,t)
        for R,lst in S.items():
            st=set(lst); nsph+=1
            if len(st)**3>3e6: continue
            tot5+=count(st,5); tot4+=count(st,4)
        # control 1: whole digit box (no sphere) should have 5-term ones when t>=3
        if t>=3 and t**d<=400: ctrl_box+=count(set(x for l in S.values() for x in l),5)
        # control 2: one extra digit value (t+1) -> carries possible
        S2=spheres(b,d,t+1)
        for R,lst in S2.items():
            st=set(lst)
            if len(st)**3<=1e6: ctrl_digit+=count(st,5)
print(f"spheres checked={nsph}; nonconstant 5-term Delta3=0 sequences on spheres: {tot5}")
print(f"controls: 4-term on spheres={tot4}, 5-term in full boxes={ctrl_box}, 5-term on spheres with digit t+1 allowed={ctrl_digit}")
# Corollary: r_{k,2}(M) >= M*Lam^-1/2*2^-4sqrt(Lam) for M>=2^100, via exact pigeonhole size (exact integer/log arithmetic)
from fractions import Fraction
def iroot(M,d):
    lo,hi=1,1<<(M.bit_length()//d+2)
    while lo<hi:
        mid=(lo+hi+1)//2
        if mid**d<=M: lo=mid
        else: hi=mid-1
    return lo
worst=None
for e in list(range(100,400,7))+[1000,3000,10000,40000]:
    for M in [2**e, 3*2**e-1]:
        Lam=math.log2(M); d=math.isqrt(int(Lam)) 
        d=math.ceil(math.sqrt(Lam)); b=iroot(M,d); t=(b-1)//4+1
        # log2 of t^d/(d(t-1)^2+1) - log2 M  vs  -0.5log2 Lam -4 sqrt(Lam)
        lhs=d*math.log2(t)-math.log2(d*(t-1)**2+1)-Lam
        rhs=-0.5*math.log2(Lam)-4*math.sqrt(Lam)
        m=lhs-rhs; worst=m if worst is None else min(worst,m)
        assert b>=4 and b**d<=M
print(f"corollary: min margin (bits) over tested M in [2^100, 3*2^40000]: {worst:.3f}")
