# Stress-test checks for board 0313 claims (A) and (B). Read-only re-derivations.
from fractions import Fraction
import math, itertools
try:
    import mpmath as mp
except ImportError:
    mp=None
# (A) constant C(theta)=6*(0.5*log2(1/theta))^(1/3)
def C(th):
    mp.mp.dps=40
    return 6*(mp.log(1/mp.mpf(th),2)/2)**(mp.mpf(1)/3)
thW=mp.mpf(2989257505675837)/mp.mpf(10)**16
print("C(theta_W) =",C(thW)); print("C(7/24)    =",C(mp.mpf(7)/24)); print("C(1/4)     =",C(mp.mpf(1)/4))
print("ratio W/6  =",C(thW)/6, " ratio EHPS/6 =",C(mp.mpf(7)/24)/6, " W/EHPS=",C(thW)/C(mp.mpf(7)/24))
# optimisation check: min over even d of a*d + 4*sqrt(2L/d) vs 6 a^(1/3) L^(1/3)
a=float(mp.log(1/thW,2)/2)
for L in [1e3,1e6,1e9,1e12,1e18]:
    best=min(a*d+4*math.sqrt(2*L/d) for d in range(2,int(10*L**(1/3))+4,2))
    print(f"L={L:.0e} min_even_d={best:.6f} 6a^(1/3)L^(1/3)={6*a**(1/3)*L**(1/3):.6f} diff={best-6*a**(1/3)*L**(1/3):.3e}")
# slack: how large must L be for 5.730190 to absorb lower-order terms 4log2 d + K
slack=5.730190-float(C(thW)); print("slack in coefficient =",slack)
for K in [1e2,1e4,1.5e5]:
    # need slack*L^(1/3) > K + 4*log2(d), d~2a^(-2/3)L^(1/3)
    L=1.0
    while slack*L**(1/3) <= K+4*math.log2(2*a**(-2/3)*L**(1/3)): L*=2
    print(f"K={K:.0e}: need log2 N >~ {L:.3e}")
# radix lemma: for 1<=m<q^d, ||m*beta||_inf >= 1/q with beta_j=q^-j
bad=0
for q in range(2,8):
    for d in range(1,5):
        for m in range(1,q**d):
            best=max(min(Fraction(m,q**j)%1, 1-Fraction(m,q**j)%1) for j in range(1,d+1))
            if best<Fraction(1,q): bad+=1
print("radix lemma violations (q<=7,d<=4):",bad)
# third difference label lemma: |Delta^3 e|<1 for e in (0,1/16): max = 4/16
print("max |Delta^3 e| bound =",Fraction(4,16))
# (B) 1D gain: H(x)=x^2+6t*[x odd]; all nonconstant 4-APs in D mod m=4t+1
def ekl(t):
    m=4*t+1; D=set(range(2*t+1))|{2*t+2}
    H=lambda x:x*x+6*t*(x%2); mn=None; wraps=[]
    for x in D:
        for d in range(1,m):
            r=[(x+i*d)%m for i in range(4)]
            if all(v in D for v in r):
                g=H(r[0])+H(r[3])-H(r[1])-H(r[2])
                mn=g if mn is None else min(mn,g)
                if not (r[1]==r[0]+d and r[2]==r[0]+2*d and r[3]==r[0]+3*d) and not (r[1]==r[0]+d-m and r[2]==r[0]+2*d-2*m and r[3]==r[0]+3*d-3*m): wraps.append(tuple(r))
    return mn,wraps
allok=True
for t in range(3,101):
    mn,w=ekl(t)
    if mn is None or mn<=0: allok=False; print("FAIL t=",t,mn)
print("EKL 1D gain positive for all m=4t+1, 13<=m<=401:",allok, " sample wraps t=3:",ekl(3)[1])
print("t=1 (m=5):",ekl(1)[0]," t=2 (m=9):",ekl(2)[0])
