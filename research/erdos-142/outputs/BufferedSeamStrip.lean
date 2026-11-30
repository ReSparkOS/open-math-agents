import HorizonGateHeadline

namespace BufferedSeam
open RefinedRowGeometry (Pt)
noncomputable section

abbrev Base := HorizonGateFrame.Base
abbrev b := HorizonGateFrame.b
abbrev s := HorizonGateFrame.s
abbrev rho := HorizonGateFrame.rho
def den (w : Pt) : ℝ := w.1-19/100
def wider (w : Pt) : Prop :=
  rho*(2*b-1-w.1)*(den w)<w.2*((1+w.1)/2-19/100)
def Band (w : Pt) : Prop :=
  58/100<w.1 ∧ w.1<59/100 ∧
  51/1000-58/100*(w.1-58/100)<w.2 ∧
  w.2<513/10000-58/100*(w.1-58/100)

theorem band_facts {w : Pt} (h : Band w) :
    Base w ∧ s-w.1<w.2 ∧ ¬ HorizonGateFrame.Gate w ∧ wider w ∧ 11/100*den w<w.2 := by
  rcases h with ⟨xl,xr,lo,hi⟩
  have low := mul_pos (sub_pos.mpr lo) (show 0<(1+w.1)/2-19/100 by linarith only [xl])
  have high := mul_pos (sub_pos.mpr hi) (show 0<(1+w.1)/2-17/100 by linarith only [xl])
  have box := mul_nonneg (sub_nonneg.mpr xl.le) (sub_nonneg.mpr xr.le)
  have left := sq_nonneg (w.1-58/100)
  have right := sq_nonneg (59/100-w.1)
  dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,s,HorizonGateFrame.s,
    HorizonGateFrame.Gate,wider,rho,HorizonGateFrame.rho,b,HorizonGateFrame.b,
    HorizonSeamFrame.b,HorizonSeamFrame.t,HorizonSeamFrame.c,den]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals try linarith only [xl,xr,lo,hi]
  · rintro ⟨_,old⟩
    nlinarith only [old,high,box,xl,xr,left,right]
  · nlinarith only [low,left,right,box,xl,xr]

theorem den_bounds {w : Pt} (h : Base w) : 31/100≤den w ∧ den w≤65/100 := by
  obtain ⟨⟨xl,xr⟩,_⟩ := HorizonGateFrame.base_box h
  dsimp [den,b,HorizonGateFrame.b,HorizonSeamFrame.b] at *
  constructor <;> linarith

theorem from_old_gate {w : Pt} (h : Base w) (g : HorizonGateFrame.Gate w) : wider w := by
  obtain ⟨⟨xl,xr⟩,yl,_⟩ := HorizonGateFrame.base_box h
  obtain ⟨_,guard⟩ := g
  let x := w.1
  have d : 0<(1+w.1)/2-17/100 := by linarith only [xl]
  have e : 0<(1+w.1)/2-19/100 := by linarith only [xl]
  by_cases sign : 0≤2*b-1-w.1
  · have scaled := mul_lt_mul_of_pos_right guard e
    have gap := mul_nonneg sign (show 0≤1-w.1 by dsimp [HorizonGateFrame.b,HorizonSeamFrame.b] at xr; linarith only [xr])
    unfold wider den
    apply (mul_lt_mul_iff_left₀ d).mp
    dsimp [rho,HorizonGateFrame.rho] at *
    nlinarith only [gap,scaled]
  · unfold wider den
    have a := mul_neg_of_neg_of_pos (lt_of_not_ge sign) (show 0<w.1-19/100 by linarith only [xl])
    have c := mul_pos (show 0<w.2 by linarith only [yl]) e
    dsimp [rho,HorizonGateFrame.rho] at *
    nlinarith only [a,c]

theorem vertical_active {m z : Pt} (hm : Base m) (hz : Base z)
    (step : 2*m.2≤z.2) (active : den m/10<m.2) :
    rho*m.2*den z ≤ z.2*den m := by
  have xm := (HorizonGateFrame.base_box hm).1.1
  have ym := (HorizonGateFrame.base_box hm).2.1
  have cap := hz.2.1
  have d : rho*den z≤2*den m := by
    dsimp [rho,HorizonGateFrame.rho,den,HorizonSeamFrame.b] at *
    linarith only [xm,step,cap,active]
  have mp : 0≤m.2 := by linarith only [ym]
  have dp : 0≤den m := by have := (den_bounds hm).1; linarith
  nlinarith only [mul_le_mul_of_nonneg_right d mp,mul_le_mul_of_nonneg_right step dp]

#print axioms band_facts
#print axioms from_old_gate
#print axioms vertical_active
end
end BufferedSeam
