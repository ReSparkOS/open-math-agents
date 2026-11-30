# G3: size threshold from the Lean parameters (research/erdos-142-base19 @ ec5c679 = cec7479 for these files).
# Parameters read from Lean:
#   HorizonCornerBase.params: L = 11/19, e = 1/10^12             (HorizonCornerBase.lean)
#   HorizonRidgeParameters.Data.C = L - e                         (HorizonRidgeParameters.lean)
#   CriticalCutRank.choose_power: exists k, 5/2 <= ((C-1/2)/C)(1+e)^k  (existential; we take the least k)
#   HorizonRidgeTile.admissible: jmin=(C-1/2)(e/C)^k, jmax=C(1/(C-1/2))^k, M=96/e^2+2 (ParametricSlantOld.M),
#        A=2M+3, D=2(A+5)/jmin, cap1 = max M (A+D*jmax+1)
#   TopPatchTransfer.cap B eta = max B (offset B + scale B eta + 1), offset=2max(0,B)+2, scale=(offset+4)/eta^2
#   stage 2: HorizonCornerHeadline.geometry, eta = HorizonCornerFrame.eta = 1/10^8
#   stage 3: HorizonGateHeadline.geometry (ConvexPatchTransfer), eta = HorizonSeamCommon.levelFloor
#        = (33/100)*((1/10^8)/(66/100))^10000
import mpmath as mp
mp.mp.dps=60
L=mp.mpf(11)/19; e=mp.mpf(1)/10**12; C=L-e; half=mp.mpf(1)/2
k=int(mp.ceil(mp.log(mp.mpf(5)/2*C/(C-half))/mp.log1p(e)))
assert (C-half)/C*mp.power(1+e,k)>=2.5 and (C-half)/C*mp.power(1+e,k-1)<2.5
lg=lambda x: mp.log(x,2)
M=96/e**2+2; A=2*M+3
log2_jmin=lg(C-half)+k*lg(e/C); log2_jmax=lg(C)+k*lg(1/(C-half))
log2_cap1=lg(2*(A+5))+log2_jmax-log2_jmin          # A + D*jmax dominates
# sharper: true sup of the rank on the strip uses a+n<=L, a<1/2: n/(C-a) <= T/(T-e), T=L-1/2
T=L-half
log2_true_jmax=lg(T-e)+k*lg(T/(T-e))
log2_cap1_true=lg(2*(A+5))+log2_true_jmax-log2_jmin
def stage(log2B,eta):  # cap ~ (2B+6)/eta^2 + ... -> log2
    return log2B+1+2*lg(1/eta)  # B huge, so 2B+6 ~ 2B
eta2=mp.mpf(1)/10**8
log2_levelFloor=lg(mp.mpf(33)/100)+10000*lg((mp.mpf(1)/10**8)/(mp.mpf(66)/100))
log2_cap3=stage(stage(log2_cap1,eta2),mp.power(2,log2_levelFloor))
log2_cap3_true=stage(stage(log2_cap1_true,eta2),mp.power(2,log2_levelFloor))
print("least k =",k)
print(f"log2 cap stage1 (Lean bound) = {mp.nstr(log2_cap1,8)}; with true sup of J = {mp.nstr(log2_cap1_true,8)}")
print(f"stage 2 adds {mp.nstr(1+2*lg(1/eta2),6)} bits; stage 3 adds {mp.nstr(1-2*log2_levelFloor,8)} bits")
print(f"final log2 B (Lean) = {mp.nstr(log2_cap3,8)}; (true-sup variant) = {mp.nstr(log2_cap3_true,8)}")
# thresholds. k=5..8: need gap*x > log2B + 4 log2 x + 20, x=(log2 N)^(1/3)
thW=mp.mpf(2989257505675837)/10**16
Ck=lambda th: 6*(lg(1/th)/2)**(mp.mpf(1)/3)
C3=lambda th: 2*mp.sqrt(lg(1/th))
def solve(gap,K,power):
    # smallest X with gap*X > K + 4*log2(X^(1/power... )) ; x=(log2N)^(1/power)
    x=mp.mpf(1)
    f=lambda x: gap*x-(K+4*lg(x)+20)
    lo,hi=mp.mpf(1),mp.mpf(10)**80
    for _ in range(400):
        mid=mp.sqrt(lo*hi)
        if f(mid)>0: hi=mid
        else: lo=mid
    return hi**power
rows=[("k=5..8 vs published 6",6-Ck(thW),3),
      ("k=5..8 vs EHPS block 7/24 (same transfer)",Ck(mp.mpf(7)/24)-Ck(thW),3),
      ("k=5..8: stated coefficient 5.730190 vs C(theta_W) (slack)",mp.mpf('5.730190')-Ck(thW),3),
      ("k=3: 2.6398037150075010 vs EHPS 2*sqrt(log2(24/7))",C3(mp.mpf(7)/24)-mp.mpf('2.6398037150075010'),2)]
for K,lab in [(log2_cap3,"Lean cap"),(log2_cap3_true,"true-sup cap"),(mp.mpf(1.5e5),"WRONG cap I used on 2026-11-30 (RefinedTileHeight.floorR, ~1.5e5 bits)")]:
    print(f"--- {lab}: log2 B = {mp.nstr(K,6)}")
    for name,gap,pw in rows:
        print(f"   {name}: gap={mp.nstr(gap,6)}  log2 N > ~{mp.nstr(solve(gap,K,pw),3)}")
# effect of the trim e on log2 B (stage 1 only): Claude's e=1e-3 example
for ee in [mp.mpf(10)**-3, mp.mpf(10)**-6, mp.mpf(10)**-9, mp.mpf(10)**-12]:
    CC=L-ee; kk=int(mp.ceil(mp.log(2.5*CC/(CC-half))/mp.log1p(ee))); MM=96/ee**2+2; AA=2*MM+3
    b=lg(2*(AA+5))+lg(CC)+kk*lg(1/(CC-half))-lg(CC-half)-kk*lg(ee/CC)
    print(f"e={mp.nstr(ee,2)}: k={kk}, log2 cap1 = {mp.nstr(b,6)}")
# Claude (0318) says e=1e-3 gives ~3.8e4 bits and a threshold near 1e15 vs 6. Stage 3 (levelFloor) adds ~5.2e5 bits
# regardless of e, so the full cap with e=1e-3 (if the same later stages were reused) is:
ee=mp.mpf(10)**-3; CC=L-ee; kk=int(mp.ceil(mp.log(2.5*CC/(CC-half))/mp.log1p(ee))); MM=96/ee**2+2; AA=2*MM+3
b1=lg(2*(AA+5))+lg(CC)+kk*lg(1/(CC-half))-lg(CC-half)-kk*lg(ee/CC)
bfull=stage(stage(b1,eta2),mp.power(2,log2_levelFloor))
print(f"e=1e-3 full cap log2 B = {mp.nstr(bfull,6)}; threshold vs 6: log2 N > ~{mp.nstr(solve(6-Ck(thW),bfull,3),3)}; stage-1 only: {mp.nstr(solve(6-Ck(thW),b1,3),3)}")
