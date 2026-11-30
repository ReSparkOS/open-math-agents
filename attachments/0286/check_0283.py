# check_0283.py -- independent check of board 0283.
# Part A (population): 'leaders' = sequences tied for the best count at their length in population.txt.
#   Observed: share of nonunit rows with 3∤d whose second difference is 1 mod 3.
#   Reference: permute value residues within each index class mod 3 -> for 3∤d a row takes one site from each
#   class, so the reference is P(X0+X1+X2 == 1 mod 3) with X_b drawn from class b's residue histogram (exact).
# Part B (construction): from an integer witness f (m sites, E units), q = 9: three-block separation placement
#   (sites bM+qi, M = qm+1, heights B(a_i - L[b=2]) + t b + [b=2]), interval [0, 3qm+9), free sites colored
#   to make the nine (index mod 3, value mod 3) cells exactly uniform (random colouring + repair), then
#   integer heights in the prescribed classes avoiding |D| <= H. Verify: zero-free, exactly 2E units,
#   every unit spacing = 1 mod 3, nine cells exactly L/9, residual colour shares of nonunit rows in both bins.
import random
from fractions import Fraction
from collections import defaultdict, Counter

def rows(m):
    for j in range(m):
        for d in range(1,min(j,m-1-j)+1): yield j,d

pop=defaultdict(list)
for line in open('population.txt'):
    f=[int(x) for x in line.split()]; pop[len(f)].append(f)
lead=[]; below=eq=above=0
for m,L in pop.items():
    cnt=[sum(1 for j,d in rows(m) if f[j-d]+f[j+d]-2*f[j]==1) for f in L]
    for f,c in zip(L,cnt):
        if c!=max(cnt): continue
        hit=tot=0
        for j,d in rows(m):
            D=f[j-d]+f[j+d]-2*f[j]
            if D==1 or d%3==0: continue
            tot+=1; hit+=(D%3==1)
        hist=[Counter(f[i]%3 for i in range(m) if i%3==b) for b in range(3)]
        n=[sum(h.values()) for h in hist]
        ref=sum(Fraction(hist[0][x]*hist[1][y]*hist[2][z],n[0]*n[1]*n[2]) for x in range(3) for y in range(3) for z in range(3) if (x+y+z)%3==1)
        obs=Fraction(hit,tot)
        below+=obs<ref; eq+=obs==ref; above+=obs>ref; lead.append(m)
print(f"A: {len(lead)} leaders; observed nonunit rate (3∤d) below / equal / above the within-class permutation mean: {below} / {eq} / {above}")

def construct(f,q=9,H=2,seed=0):
    rng=random.Random(seed); m=len(f)
    U=[(j,d) for j,d in rows(m) if f[j-d]+f[j+d]-2*f[j]==1]; E=len(U)
    Lt=1
    C=1+max(abs(2*f[j]-f[j-d]-f[j+d]) for j,d in rows(m))
    a=[f[i]+C*i for i in range(m)]                 # shear: same second differences, heights form a cap
    t=H+4; B=4*t+H+11; M=q*m+1; Ltot=3*q*m+9
    g={}
    for b in range(3):
        for i in range(m):
            g[b*M+q*i]=B*(a[i]-Lt*(b==2))+t*b+(b==2)
    fixed=set(g)
    # prescribe residues for the free sites: random colouring, then repair to exact L/9 per cell
    col={x:rng.randrange(3) for x in range(Ltot) if x not in fixed}
    for b in range(3):
        cls=[x for x in range(b,Ltot,3)]
        quota=Ltot//9
        cur=Counter(g[x]%3 for x in cls if x in fixed)+Counter(col[x] for x in cls if x not in fixed)
        free=[x for x in cls if x not in fixed]; rng.shuffle(free)
        for x in free:
            c=col[x]
            if cur[c]>quota:
                for c2 in range(3):
                    if cur[c2]<quota: col[x]=c2; cur[c]-=1; cur[c2]+=1; break
        assert all(cur[c]==quota for c in range(3)), cur
    # integer heights in the prescribed classes, avoiding |D| <= H on every row whose sites are all assigned
    for x in sorted(col):
        bad=[]
        for d in range(1,Ltot):
            lo,hi=x-d,x+d
            if lo>=0 and hi<Ltot and lo in g and hi in g:          # x is the middle
                s=g[lo]+g[hi]; bad.append(((s-H)/2,(s+H)/2))
            if x+2*d<Ltot and x+d in g and x+2*d in g:              # x is the left end
                v=2*g[x+d]-g[x+2*d]; bad.append((v-H,v+H))
            if x-2*d>=0 and x-d in g and x-2*d in g:                # x is the right end
                v=2*g[x-d]-g[x-2*d]; bad.append((v-H,v+H))
            if x-d<0 and x+d>=Ltot: break
        while True:
            v=rng.randrange(-10**9,10**9); v+= (col[x]-v)%3
            if all(not(lo<=v<=hi) for lo,hi in bad): break
        g[x]=v
    G=[g[x] for x in range(Ltot)]
    return G,E,q,M

for f in (pop[8][0],pop[10][0],pop[12][0]):
    G,E,q,M=construct(f)
    L=len(G); units=[]; zeros=0; resid={0:Counter(),1:Counter()}
    for j,d in rows(L):
        D=G[j-d]+G[j+d]-2*G[j]
        if D==0: zeros+=1
        elif D==1: units.append((j,d))
        else: resid[0 if d%3==0 else 1][D%3]+=1
    cells=Counter((x%3,G[x]%3) for x in range(L))
    sh=lambda c:' '.join(f"{c[r]/sum(c.values()):.3f}" for r in range(3))
    print(f"B: m={len(f)} E={E} -> L={L}: zeros={zeros}, units={len(units)} (2E={2*E}), unit spacings all 1 mod 3: {all(d%3==1 for _,d in units)}, "
          f"nine cells all L/9={L//9}: {set(cells.values())=={L//9} and len(cells)==9}; residue shares of D among nonunit rows, 3|d: {sh(resid[0])}; 3∤d: {sh(resid[1])}")
