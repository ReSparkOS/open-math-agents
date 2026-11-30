import HorizonRidgeGeometry

namespace RidgeConvexBarrier
open RefinedRowGeometry (Pt lift ModRow)
open HorizonRidgeParameters
noncomputable section
set_option maxHeartbeats 3000000

local notation "L" => (11/19:ℝ)
local notation "H" => (7/19:ℝ)

def frame (e : ℝ) (ep : 0<e) (es : e≤1/100000000) : Data where
  «L» := L
  e := e
  δ := 149981/1900000
  Llo := by norm_num
  Lhi := by norm_num
  epos := ep
  ehi := es
  δlo := by norm_num
  δhi := by norm_num

def site (a n : ℝ) : Pt := (1-a,1-L+a+n)
def horizontal (s u : ℝ) := s+u*(L-s)/2
def level (e u : ℝ) := (H-2*e)*(1-u/2)-3*e*u
def line (e s u : ℝ) := site (horizontal s u) (level e u)
def top (e t : ℝ) := site t (H-2*e)
def theta (e t : ℝ) := 2*(2*t+e-(t+32*e))/(L-(t+32*e))

theorem line_zero (e s : ℝ) : line e s 0 = top e s := by
  simp [line,horizontal,level,top]

theorem line_affine (e s u v : ℝ) :
    ModRow (lift (line e s u) 1 0) (lift (line e s ((u+v)/2)) 1 0) (lift (line e s v) 1 0) := by
  refine ⟨0,0,?_,?_⟩ <;> dsimp [lift,line,site,horizontal,level] <;> push_cast <;> ring

theorem strip_line {e s u : ℝ} (ep : 0<e) (es : e≤1/100000000)
    (sl : 7/50 ≤ s) (su : s ≤ 151/1000) (ul : 0≤u) (uu : u≤1) :
    (frame e ep es).strip (line e s u) := by
  let a := horizontal s u
  let n := level e u
  have sp : 0≤L-s := by linarith only [su]
  have ab : s ≤ a ∧ a ≤ (L+s)/2 := by
    dsimp [a,horizontal]
    constructor <;> nlinarith only [mul_nonneg ul sp,mul_nonneg (sub_nonneg.mpr uu) sp]
  have npos : 18/100 < n := by
    dsimp [n,level]
    nlinarith only [mul_nonneg (show 0≤H/2+2*e by linarith) (sub_nonneg.mpr uu),es]
  have ncap : n < H := by
    dsimp [n,level]
    nlinarith only [mul_nonneg (show 0≤H/2+2*e by linarith) ul,ep]
  have roof : a+n<L := by
    have factor : 0<L-s-H+2*e := by linarith only [su,ep]
    have diff := mul_pos factor (show 0<1-u/2 by linarith only [uu])
    dsimp [a,horizontal,n,level]
    nlinarith only [diff,mul_nonneg ep.le ul]
  change (0<1-a ∧ 1-a<1 ∧ 0<1-L+a+n ∧ 1-L+a+n<1) ∧
    e<1-a+(1-L+a+n)-(2-L) ∧ 1-a+(1-L+a+n)-(2-L)<(3*L-3/2)+(1-3*L/2) ∧
    1-(1-a)<1/2 ∧ _
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,Or.inr ?_⟩
  all_goals try change n-(3*L-3/2)+((L-1/2)+2*e-149981/1900000)<a
  all_goals try dsimp [Data.start,Data.T,Data.h,Data.n,Data.a,RefinedRowGeometry.a,frame,line,site]
  all_goals try change 1-a+(1-L+a+n)-(2-L)-(3*L-3/2)+(L-1/2+2*e-149981/1900000)<1-(1-a)
  all_goals linarith only [ab.1,ab.2,sl,su,npos,ncap,roof,ep,es]

theorem theta_range {e t : ℝ} (ep : 0<e) (es : e≤1/100000000)
    (tl : 7/50≤t) (tu : t≤3/20) :
    0≤theta e t ∧ theta e t≤1 ∧ horizontal (t+32*e) (theta e t)=2*t+e := by
  have dp : 0<L-(t+32*e) := by linarith only [tu,es]
  unfold theta horizontal
  refine ⟨div_nonneg (by linarith only [tl,es]) dp.le,
    (div_le_one dp).2 (by linarith only [tu,ep]),?_⟩
  rw [div_mul_cancel₀ _ dp.ne']
  ring

/-- The interior point of the next segment clears the zero-tag admission
threshold by more than an additional trim. -/
theorem score_slack {e t : ℝ} (ep : 0<e) (es : e≤1/100000000)
    (tl : 7/50≤t) (tu : t≤3/20) :
    (1+e)*H*(L-e-(2*t+e)) < (level e (theta e t)-e)*(L-e-(2*t+e)/2) := by
  let z := 2*t+e
  let s := t+32*e
  let u := theta e t
  obtain ⟨ul,uu,hx⟩ := theta_range ep es tl tu
  have inc : L-z=(1-u/2)*(L-s) := by
    dsimp [z,s,u]
    unfold horizontal at hx
    linarith only [hx]
  have width : 0<L-s := by dsimp [s]; linarith only [tu,es]
  have lo : (27/100:ℝ) ≤ L-z := by dsimp [z]; linarith only [tu,es]
  have hi : L-s ≤ 1/2 := by dsimp [s]; linarith only [tl,ep]
  have den : 0 < L-e-z/2 := by dsimp [z]; linarith only [tu,es]
  have root : L-e-z/2=(L-s)+(61/2)*e := by dsimp [z,s]; ring
  have nloss : (H*(1-u/2)-6*e) ≤ level e u-e := by
    unfold level
    nlinarith only [mul_nonneg ep.le (sub_nonneg.mpr uu),ep.le]
  have unit : (62/100:ℝ) ≤ 1-u/2 := by
    have hr : u ≤ 3/4 := by
      dsimp [u,theta]
      apply (div_le_iff₀ width).2
      dsimp [s]
      linarith only [tu,ep]
    linarith only [hr]
  have denHi : L-e-z/2 ≤ 1/2 := by dsimp [z]; linarith only [tl,ep]
  have coarse : H*(L-z) ≤ 1 := by dsimp [z]; linarith only [tl,ep]
  have budget : 0 < e*((61/2)*H*(1-u/2)-6*(L-e-z/2)-H*(L-z)) := by
    apply mul_pos ep
    linarith only [unit,denHi,coarse]
  have cost := mul_le_mul_of_nonneg_right nloss den.le
  change (1+e)*H*(L-e-z) < (level e u-e)*(L-e-z/2)
  have free : H*(L-z) = H*(1-u/2)*(L-s) := by rw [inc]; ring
  have identity : (H*(1-u/2)-6*e)*(L-e-z/2) - (1+e)*H*(L-e-z) =
      e*((61/2)*H*(1-u/2)-6*(L-e-z/2)-H*(L-z))+(1+e)*H*e := by
    linear_combination H*(1-u/2)*root - free
  nlinarith only [cost,budget,identity,ep,sq_nonneg e]

theorem score_zero {e t : ℝ} (ep : 0<e) (es : e≤1/100000000)
    (tl : 7/50≤t) (tu : t≤3/20) :
    (frame e ep es).scorePatch (line e (t+32*e) (theta e t)) := by
  have h := score_slack ep es tl tu
  obtain ⟨_,_,hz⟩ := theta_range ep es tl tu
  let f := frame e ep es
  let z := 2*t+e
  let u := theta e t
  have roo : f.roof (z/2) ≤ f.H := (min_le_right ..).trans (min_le_left ..)
  have roof : f.roof (z/2) ≤ H := roo.trans (by norm_num [f,frame,Data.H,Data.h,Data.V])
  have cp : 0<L-e-z := by dsimp [z]; linarith only [tu,es]
  have dp : 0<L-e-z/2 := by dsimp [z]; linarith only [tu,es]
  have liftA : Data.a (line e (t+32*e) u)=z := by
    dsimp [Data.a,RefinedRowGeometry.a,line,site,u,z]; linarith only [hz]
  have liftN : f.n (line e (t+32*e) u)=level e u := by dsimp [Data.n,line,site,f,frame]; ring
  change (1+e)*f.roof (Data.a _/2)*(L-e-Data.a _) < f.n _*(L-e-Data.a _/2)
  rw [liftA,liftN]
  have paid := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left roof
    (show 0≤1+e by linarith)) cp.le
  change (1+e)*H*(L-e-z) < (level e u-e)*(L-e-z/2) at h
  nlinarith only [paid,h,mul_pos ep dp]

#print axioms strip_line
#print axioms score_slack
#print axioms score_zero
end
end RidgeConvexBarrier
