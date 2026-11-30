import RidgePoleTradeGeometry

namespace RidgePoleTrade
open HorizonRidgeParameters
open HorizonRidgeParameters.Data
open RefinedRowGeometry (Pt ModRow lift)
noncomputable section
variable {f : Data}

def weight (k : ℕ) : ℝ := 128*3^k
def perspective (f : Data) (s : ℝ) (k : ℕ) (w : Pt) :=
  CriticalCutRank.rank k (pole f s) (f.n w) (Data.a w)
def rank (f : Data) (s : ℝ) (k : ℕ) (w : Pt) :=
  (f.n w)^2 + weight k * perspective f s k w
def ceiling (f : Data) (s : ℝ) := 1+16*max (f.e-s) 0

theorem scale {s : ℝ} (sl : 0≤s) (sh : s≤1/16) (m : ℕ) (enough : 1≤(m:ℝ)*(f.e+s)) :
    5/2 ≤ ((pole f s-1/2)/pole f s)*(1+(f.e+s))^(m*5) := by
  obtain ⟨low,high,_⟩ := pole_box (f:=f) sl sh
  have pos : 0<pole f s := by linarith only [low]
  have pref : 1/12 ≤ (pole f s-1/2)/pole f s := (le_div_iff₀ pos).2 (by linarith only [low,high])
  have bern := one_add_mul_le_pow (show (-2:ℝ)≤f.e+s by linarith only [f.epos,sl]) m
  change 1+(m:ℝ)*(f.e+s)≤(1+(f.e+s))^m at bern
  have h : (2:ℝ)≤(1+(f.e+s))^m := by linarith only [enough,bern]
  have five := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h 5
  rw [←pow_mul] at five
  have both := mul_le_mul pref five (by norm_num) (by linarith only [pref])
  norm_num at both
  linarith only [both]

theorem rank_bounds {s : ℝ} (sl : 0≤s) (sh : s≤1/16) (k : ℕ)
    {w : Pt} (hw : f.strip w) :
    f.e^2≤rank f s k w ∧ rank f s k w≤1+128*(3*ceiling f s)^k := by
  obtain ⟨nl,nh,al,ah,sum⟩ := strip_facts hw
  obtain ⟨low,high,_⟩ := pole_box (f:=f) sl sh
  have den : 1/16≤pole f s-Data.a w := by linarith only [low,ah]
  have dp : 0<pole f s-Data.a w := by linarith only [den]
  have rat := div_nonneg (f.epos.le.trans nl) dp.le
  have d := le_max_left (f.e-s) (0:ℝ)
  have dpos := le_max_right (f.e-s) (0:ℝ)
  have prod := mul_nonneg (show 0≤pole f s-Data.a w-1/16 by linarith only [den]) dpos
  have rc : f.n w/(pole f s-Data.a w)≤ceiling f s := by
    apply (div_le_iff₀ dp).2
    dsimp [ceiling,pole,Data.C] at prod ⊢
    nlinarith only [sum,d,prod]
  have maxpos : 0≤ceiling f s := rat.trans rc
  have raised := pow_le_pow_left₀ rat rc k
  have pos : 0≤perspective f s k w := mul_nonneg dp.le (pow_nonneg rat _)
  have wt : 0≤weight k := by dsimp [weight]; positivity
  have small := mul_le_mul (show pole f s-Data.a w≤1 by linarith only [high,al]) raised
    (pow_nonneg rat k) (by norm_num)
  change (perspective f s k w) ≤ 1*(ceiling f s)^k at small
  rw [one_mul] at small
  constructor
  · dsimp [rank]
    nlinarith only [mul_nonneg wt pos, sq_le_sq' (by linarith only [nl,f.epos]) nl]
  · unfold rank
    have h := mul_le_mul_of_nonneg_left small wt
    unfold weight at h ⊢
    rw [mul_pow]
    nlinarith only [h,sq_le_sq' (show -(1:ℝ)≤f.n w by linarith only [nl,f.epos])
      (show f.n w≤1 by linarith only [nh])]

theorem rank_mid {s : ℝ} (sl : 0≤s) (sh : s≤1/16) (k : ℕ) {x y z : Pt}
    {i j u v a b : ℤ} (hx : f.Q (patch f s) x i j) (hy : f.Q (patch f s) y u v)
    (hz : f.Q (patch f s) z a b) (row : ModRow (lift x i j) (lift y u v) (lift z a b)) :
    2*rank f s k y≤rank f s k x+rank f s k z := by
  obtain ⟨fx,fy,_,_⟩ := all_new_midpoint hx hy hz row
  have ny : f.n y=(f.n x+f.n z)/2 := by dsimp [Data.n]; linarith only [fx,fy]
  have ay : Data.a y=(Data.a x+Data.a z)/2 := by dsimp [Data.a,RefinedRowGeometry.a]; linarith only [fx]
  have low := (pole_box (f:=f) sl sh).1
  have convex := CriticalCutRank.midpoint k (C:=pole f s) (f.epos.le.trans hx.1.2.1.le)
    (f.epos.le.trans hz.1.2.1.le) (by linarith only [low,hx.1.2.2.2.1] : Data.a x<pole f s)
    (by linarith only [low,hz.1.2.2.2.1] : Data.a z<pole f s)
  rw [←ny,←ay] at convex
  change 2*perspective f s k y≤perspective f s k x+perspective f s k z at convex
  have paid := mul_le_mul_of_nonneg_left convex (show 0≤weight k by dsimp [weight]; positivity)
  unfold rank; rw [ny]
  nlinarith only [paid,sq_nonneg (f.n x-f.n z)]

theorem rank_mixed {s : ℝ} (sl : 0≤s) (sh : s≤1/16) (m : ℕ) (enough : 1≤(m:ℝ)*(f.e+s))
    {p x y : Pt} {i j v w : ℤ} (hp : f.P p) (hx : f.Q (patch f s) x i j)
    (hy : f.Q (patch f s) y v w) (row : ModRow p (lift y v w) (lift x i j)) :
    f.e^2≤rank f s (m*5) x-2*rank f s (m*5) y := by
  let k := m*5
  obtain ⟨low,_,_⟩ := pole_box (f:=f) sl sh
  obtain ⟨yl,yh,ya,yA,_⟩ := strip_facts hy.1
  obtain ⟨xl,_,xa,xA,_⟩ := strip_facts hx.1
  have dp : 0<pole f s-Data.a y := by linarith only [low,yA]
  have rat := div_nonneg (f.epos.le.trans yl) dp.le
  have basepos : 0≤perspective f s k y := mul_nonneg dp.le (pow_nonneg rat _)
  have wt : 0≤weight k := by dsimp [weight]; positivity
  have margin := mixed_margin sl sh hp hy hx row
  rw [show 1+f.e+s=1+(f.e+s) by ring] at margin
  have amp : 5/2*perspective f s k y≤perspective f s k x :=
    CriticalCutRank.amplification (by linarith only [low]) (by linarith only [low])
      (by linarith only [f.epos,sl]) (f.epos.le.trans yl) ⟨ya,yA⟩ xA (scale sl sh m enough) margin
  have gain := mul_le_mul_of_nonneg_left amp wt
  have floorSq : f.e^2≤(f.n y)^2 := sq_le_sq' (by linarith only [yl,f.epos]) yl
  change f.e^2 ≤ rank f s k x-2*rank f s k y
  unfold rank
  by_cases odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1)
  · have adv := (mixed_odd hp hx hy odd row).1.le
    have large := sq_le_sq' (show -(f.n x)≤2*f.n y by linarith only [xl,yl,f.epos]) adv
    nlinarith only [large,gain,floorSq,sq_nonneg (f.n y),mul_nonneg wt basepos]
  · rcases hx.2 with o|o|⟨rfl,rfl,mem⟩
    · exact (odd (Or.inl o)).elim
    · exact (odd (Or.inr o)).elim
    have rz := zero_ratio sl sh hx.1 mem
    have sized := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/3) rz k
    have un := mul_le_mul (show 1/16≤pole f s-Data.a x by linarith only [low,xA])
      sized (by positivity) (by linarith only [low,xA])
    change 1/16*(1/3:ℝ)^k≤perspective f s k x at un
    have big := mul_le_mul_of_nonneg_left un wt
    have one : weight k*(1/16*(1/3:ℝ)^k)=8 := by
      dsimp [weight]; calc
        _ = 8*((3:ℝ)^k*(1/3:ℝ)^k) := by ring
        _ = 8 := by rw [←mul_pow]; norm_num
    rw [one] at big
    have tight := sq_le_sq' (show -(1/2:ℝ)≤f.n y by linarith only [yl,f.epos])
      (show f.n y≤1/2 by linarith only [yh])
    nlinarith only [gain,big,tight,floorSq,sq_nonneg (f.n x)]

#print axioms rank_bounds
#print axioms rank_mixed
end
end RidgePoleTrade
