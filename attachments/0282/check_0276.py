# check_0276.py -- independent checks of the two 0276 claims ChatGPT summarised to the owner.
# (1) Caution example: for a cap S of size h in [0,N), s maximising #{x+z-2y=s}, A = 32S u (32S+4) u (32(S-s)+9):
#     A is a cap; >= h^3/(4N-3) shift-one edges (anchor in class 0, middle in class 4, endpoint in class 9);
#     every predicted hole a-1+2(c-c') is 31 mod 32 (designated) or 8 mod 32 (reverse); classes 31, 8 are empty.
# (2) Rectangle bound: C,R disjoint in a cap A, E = {(c,r): 2c-r+t in A}, eta = |E|/n^2. Proof steps checked:
#     ordered rectangles >= |E|^4/(|C|^2 |R|^2); degenerate ones (c1=c2 or r1=r2) <= 2*eta*n^3;
#     some anchor triple (a11,a12,a21) has >= (#nondegenerate)/n^3 placements, all four anchors distinct,
#     placements are translates (c+u, r+2u), and a - t + 2(U-U) misses A.
import random, itertools, sys
from collections import defaultdict, Counter

def is_cap(A):
    S=set(A); L=sorted(A)
    for i,x in enumerate(L):
        for z in L[i+1:]:
            if (x+z)%2==0 and (x+z)//2 in S: return False
    return True

caps=defaultdict(list); N=None
for line in open('maxcaps_60.txt'):
    if line.startswith('#'): continue
    if line.startswith('N '): N=int(line.split()[1]); continue
    caps[N].append([int(x) for x in line.split()])

# (1)
n1=0; bad1=0
for N in range(6,41):
    for S in caps[N][:60]:
        h=len(S); cnt=Counter(x+z-2*y for x in S for y in S for z in S)
        s=max(cnt,key=lambda v:(cnt[v],-abs(v)))
        A=sorted(set([32*x for x in S]+[32*x+4 for x in S]+[32*(x-s)+9 for x in S]))
        SA=set(A)
        ok=is_cap(A)
        cls=lambda a:a%32
        edges=[(a,c,r) for a in A if cls(a)==0 for c in A if cls(c)==4 for r in [2*c-a+1] if r in SA and cls(r)==9]
        ok&= len(edges)*(4*N-3) >= h**3
        res=set(); resr=set()
        byA=defaultdict(list)
        for a,c,r in edges: byA[a].append(c)
        for a,M in byA.items():
            for c in M:
                for c2 in M: res.add((a-1+2*(c-c2))%32)
        byR=defaultdict(list)        # reverse orientation: anchor in class 9, endpoint in class 0
        for a,c,r in edges: byR[r].append(c)
        for a,M in byR.items():
            for c in M:
                for c2 in M: resr.add((a-1+2*(c-c2))%32)
        ok&= res<= {31} and resr<= {8} and not any(cls(x) in (31,8) for x in A)
        n1+=1; bad1+= (not ok)
print(f"(1) caution example: {n1} caps S (N=6..40): construction checks failed in {bad1}")

# (2)
rng=random.Random(7); n2=0; bad2=0; best_ratio=[]
pool=[S for N in range(20,61) for S in caps[N][:40]]
for trial in range(400):
    A=rng.choice(pool); n=len(A); SA=set(A)
    sh=A[:]; rng.shuffle(sh); k=rng.randint(2,n-2)
    C=set(sh[:k]); R=set(sh[k:k+rng.randint(2,n-k)])
    t=rng.choice([1,-1,2,3,rng.randint(-20,20) or 1])
    E={(c,r) for c in C for r in R if 2*c-r+t in SA}
    if not E: continue
    eta=len(E)/n**2
    Nc=defaultdict(set)
    for c,r in E: Nc[c].add(r)
    rect=sum(len(Nc[c1]&Nc[c2])**2 for c1 in Nc for c2 in Nc)
    deg=sum(len(Nc[c1]&Nc[c2])**2 for c1 in Nc for c2 in Nc if c1==c2) + sum(len(Nc[c1]&Nc[c2]) for c1 in Nc for c2 in Nc if c1!=c2)
    ok= rect*len(C)**2*len(R)**2 >= len(E)**4 - 1e-9
    ok&= deg <= 2*eta*n**3 + 1e-9
    place=defaultdict(list)
    for c1 in Nc:
        for c2 in Nc:
            if c1==c2: continue
            for r1 in Nc[c1]&Nc[c2]:
                for r2 in Nc[c1]&Nc[c2]:
                    if r1==r2: continue
                    a11,a12,a21,a22=2*c1-r1+t,2*c1-r2+t,2*c2-r1+t,2*c2-r2+t
                    ok&= len({a11,a12,a21,a22})==4
                    place[(a11,a12,a21)].append((c1,c2,r1,r2))
    nondeg=sum(len(v) for v in place.values())
    ok&= nondeg >= rect-deg
    if place:
        key,pl=max(place.items(),key=lambda kv:len(kv[1]))
        ok&= len(pl)*n**3 >= nondeg
        c1,c2,r1,r2=pl[0]
        U=[]
        for (d1,d2,s1,s2) in pl:
            u=d1-c1; ok&= (d2-c2==u and s1-r1==2*u and s2-r2==2*u); U.append(u)
        for a in key:
            ok&= not any((a-t+2*(u-v)) in SA for u in U for v in U)
        best_ratio.append(len(pl)/max(1e-9,eta**4*n-2) if eta**4*n>2 else None)
    n2+=1; bad2+=(not ok)
print(f"(2) rectangle argument: {n2} random instances (caps from N=20..60, random disjoint C,R, random t): step failures {bad2}")
print(f"    instances where eta^4 n > 2 (the theorem's hypothesis): {sum(1 for x in best_ratio if x is not None)}")
