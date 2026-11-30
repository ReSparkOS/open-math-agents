# check_0278_0279.py -- independent checks.
# 0278(a): for a cap A and d != 0, choices (x,y) with x,x-d in A and y,y-2d in A, b = 2x-y:
#          #{all of b-2d, b, b+2d outside A} == r(d) r(2d) - Q(d) - Q(-d),  Q(d) = #{a: a, a+d, a+3d in A}.
# 0278(b): balanced construction for small Q: cap; equal counts in every class mod q <= Q; exactly 2 E_S E_U
#          ordered unit rows; every reflected hole from two rows with a common anchor is -1 or 8 mod p; those classes empty.
# 0279:    the reflected smoothing identity sum_{b in A} (F*mu_P)(b) = n^{-1} sum_{b,c in A} g(2c-b), and
#          #{(c,b) in A^2 : 2c-b in [0,N)} >= n^2/4.
import math, random
from collections import defaultdict, Counter
from fractions import Fraction

caps=defaultdict(list); N=None
for line in open('maxcaps_60.txt'):
    if line.startswith('#'): continue
    if line.startswith('N '): N=int(line.split()[1]); continue
    caps[N].append([int(x) for x in line.split()])

def is_cap(A):
    S=set(A); L=sorted(S)
    for i,x in enumerate(L):
        for z in L[i+1:]:
            if (x+z)%2==0 and (x+z)//2 in S: return False
    return True

# 0278(a)
cases=0; bad=0; minfrac=1.0
for N in range(3,41):
    for A in caps[N][:80]:
        S=set(A)
        for d in range(-(N-1),N):
            if d==0: continue
            P1=[x for x in A if x-d in S]; P2=[y for y in A if y-2*d in S]
            r,s=len(P1),len(P2)
            if r*s==0: continue
            good=sum(1 for x in P1 for y in P2 if all(z not in S for z in (2*x-y-2*d,2*x-y,2*x-y+2*d)))
            Qp=sum(1 for a in A if a+d in S and a+3*d in S); Qm=sum(1 for a in A if a-d in S and a-3*d in S)
            cases+=1; bad+= (good!=r*s-Qp-Qm) or (good/(r*s) < 1-2/max(r,s)-1e-12)
            minfrac=min(minfrac,good/(r*s))
print(f"0278(a): {cases} (cap, d) cases, N=3..40: count formula or fraction bound failed in {bad}")

# 0278(b)
def construct(S,Q,p):
    M=1
    for q in range(2,Q+1): M=M*q//math.gcd(M,q)
    Nn=max(S)+1; h=len(S)
    ES=Counter(x+z-2*y for x in S for y in S for z in S); s=max(ES,key=lambda v:(ES[v],-abs(v)))
    A0={0:[p*x for x in S],4:[p*x+4 for x in S],9:[p*(x-s)+9 for x in S]}
    allA0=[a for v in A0.values() for a in v]; D=max(allA0)-min(allA0)
    U=[i+2*M*i*i for i in range(M)]
    EU=Counter(x+z-2*y for x in U for y in U for z in U); t=max(EU,key=lambda v:(EU[v],-abs(v)))
    j=0
    while True:
        k=p*(1+M*j)
        if k>2*D+1 and math.gcd(k,M)==1: break
        j+=1
    A=[]
    for tag,lst in A0.items():
        for a in lst:
            for u in U: A.append(a+k*(u if tag!=9 else u-t))
    return A,M,ES[s],EU[t]
nb=0; bad=0
for Q in (2,3,4,5):
    for N in range(4,13):
        for S in caps[N][:3]:
            p=23
            A,M,ES,EU=construct(S,Q,p)
            SA=set(A); ok=len(SA)==len(A) and is_cap(A)
            for q in range(2,Q+1):
                c=Counter(a%q for a in A); ok&= len(c)==q and len(set(c.values()))==1
            rows=[(a,c) for c in A for a in A if (2*c-a+1) in SA and a!=c]   # ordered (a, r) with r = 2c-a+1
            ok&= len(rows)==2*ES*EU
            res=Counter(a%p for a in A); ok&= set(res)=={0,4,9}
            byA=defaultdict(list)
            for a,c in rows: byA[a].append(c)
            hr=set()
            for a,M_ in byA.items():
                for c in M_:
                    for c2 in M_:
                        if c!=2*c2-a+1: hr.add((a-1+2*(c-c2))%p)
            ok&= hr<= {p-1,8}
            nb+=1; bad+=(not ok)
print(f"0278(b): {nb} constructions (Q=2..5, p=23, caps S with N=4..12): failures {bad}")

# 0279
rng=random.Random(5); bad=0; tests=0
for N in range(6,61):
    for A in caps[N][:30]:
        n=len(A); S=set(A)
        pairs=sum(1 for c in A for b in A if 0<=2*c-b<N); tests+=1; bad+= pairs*4 < n*n
        L=rng.randint(1,3); d=rng.randint(1,4)
        P=[j*d for j in range(-L,L+1)]
        F=lambda b: Fraction(sum(1 for c in A if 2*c-b in S),n)
        g=lambda x: Fraction(sum(1 for q in P if x+q in S),len(P))
        lhs=sum(sum(F(b-q) for q in P)/len(P) for b in A)
        rhs=Fraction(1,n)*sum(g(2*c-b) for b in A for c in A)
        bad+= lhs!=rhs; tests+=1
print(f"0279: {tests} finite tests (pair bound on every listed cap, smoothing identity with random d, L): failures {bad}")
