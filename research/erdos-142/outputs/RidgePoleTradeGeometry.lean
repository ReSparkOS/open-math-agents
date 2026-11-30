import HorizonRidgeTile

namespace RidgePoleTrade
open HorizonRidgeParameters
open RefinedRowGeometry (Pt ModRow lift)
open HorizonRidgeParameters.Data
noncomputable section
variable {f : Data}

def pole (f : Data) (s : ℝ) := f.C+s
def patch (f : Data) (s : ℝ) (w : Pt) :=
  (1+f.e+s)*f.roof (Data.a w/2)*(pole f s-Data.a w)<f.n w*(f.C-Data.a w/2)

theorem patch_zero (f : Data) : patch f 0=f.scorePatch := by
  funext w; simp [patch,pole,Data.scorePatch]

theorem measurable_patch (f : Data) (s : ℝ) : MeasurableSet {w | patch f s w} := by
  unfold patch Data.roof Data.shoulder Data.n Data.a RefinedRowGeometry.a
  apply measurableSet_lt <;> fun_prop

theorem strip_facts {w : Pt} (h : f.strip w) :
    f.e≤f.n w ∧ f.n w≤3/8 ∧ 0≤Data.a w ∧ Data.a w≤1/2 ∧ Data.a w+f.n w≤f.L := by
  have cap : f.H≤3/8 := by dsimp [Data.H,Data.h,Data.V]; linarith only [f.Lhi]
  refine ⟨h.2.1.le,h.2.2.1.le.trans cap,?_,h.2.2.2.1.le,?_⟩
  · dsimp [Data.a,RefinedRowGeometry.a]; linarith only [h.1.2.1]
  · dsimp [Data.a,RefinedRowGeometry.a,Data.n]; linarith only [h.1.2.2.2]

theorem pole_box {s : ℝ} (sl : 0≤s) (sh : s≤1/16) :
    1/16≤pole f s-1/2 ∧ pole f s≤2/3 ∧ 0<f.C-1/2 := by
  dsimp [pole,Data.C]; constructor
  · linarith only [sl,f.Llo,f.ehi]
  · constructor <;> linarith only [sh,f.Lhi,f.epos,f.Llo,f.ehi]

theorem roof_box {z : Pt} (hz : f.strip z) :
    9/40≤f.roof (Data.a z/2) ∧ f.roof (Data.a z/2)≤3/8 := by
  obtain ⟨_,_,_,a,_⟩ := strip_facts hz
  have hlow : 9/40≤f.h := by dsimp [Data.h]; linarith only [f.Llo]
  have Hl : 9/40≤f.H := by dsimp [Data.H,Data.h,Data.V]; linarith only [f.Llo]
  have Hu : f.H≤3/8 := by dsimp [Data.H,Data.h,Data.V]; linarith only [f.Lhi]
  constructor
  · exact le_min (by linarith only [a,f.Llo]) (le_min Hl (hlow.trans (le_max_left ..)))
  · exact ((min_le_right ..).trans (min_le_left ..)).trans Hu

theorem middle_roof {w z : Pt} (hw : f.strip w) (hz : f.strip z) (half : 2*Data.a w≤Data.a z) :
    f.n w*(f.C-Data.a z/2) ≤ f.roof (Data.a z/2)*(f.C-Data.a w) := by
  obtain ⟨_,_,_,wa,ws⟩ := strip_facts hw
  obtain ⟨_,_,_,za,_⟩ := strip_facts hz
  have den : 0≤f.C-Data.a z/2 := by dsimp [Data.C]; linarith only [za,f.Llo,f.ehi]
  have hC : f.C≤f.L := by dsimp [Data.C]; linarith only [f.epos]
  have phys : f.n w*(f.C-Data.a z/2)≤(f.L-Data.a z/2)*(f.C-Data.a w) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ws) den,
      mul_nonneg (show 0≤Data.a z/2-Data.a w by linarith only [half]) (sub_nonneg.mpr hC)]
  have shoulder : f.n w ≤ f.shoulder (Data.a z/2) := by
    rcases hw.2.2.2.2 with lo|up
    · exact lo.le.trans (le_max_left ..)
    · apply le_trans _ (le_max_right ..); linarith only [up,half]
  have lower := le_min hw.2.2.1.le shoulder
  have other : f.n w*(f.C-Data.a z/2)≤min f.H (f.shoulder (Data.a z/2))*(f.C-Data.a w) := by
    have npos := f.epos.le.trans hw.2.1.le
    exact (mul_le_mul_of_nonneg_left (by linarith only [half] : f.C-Data.a z/2≤f.C-Data.a w) npos).trans
      (mul_le_mul_of_nonneg_right lower (by linarith only [den,half]))
  unfold Data.roof
  rcases le_total (f.L-Data.a z/2) (min f.H (f.shoulder (Data.a z/2))) with h|h
  · simpa only [min_eq_left h] using phys
  · simpa only [min_eq_right h] using other

theorem mixed_margin {s : ℝ} (sl : 0≤s) (sh : s≤1/16)
    {p m z : Pt} {i j v w : ℤ} (hp : f.P p) (hm : f.Q (patch f s) m v w)
    (hz : f.Q (patch f s) z i j) (row : ModRow p (lift m v w) (lift z i j)) :
    (1+f.e+s)*f.n m*(pole f s-Data.a z)≤f.n z*(pole f s-Data.a m) := by
  obtain ⟨mn,_,_,ma,_⟩ := strip_facts hm.1
  obtain ⟨zn,_,az,za,_⟩ := strip_facts hz.1
  have mp := f.epos.le.trans mn
  have zp := f.epos.le.trans zn
  by_cases odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1)
  · have base := mixed_odd_ratio hp hz hm odd row
    have inc := (mixed_odd hp hz hm odd row).1.le
    have budget : (1+f.e)+(pole f s-Data.a z)≤2 := by
      dsimp [pole,Data.C]; linarith only [f.Lhi,sh,az]
    have gain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget mp) sl
    have adv := mul_le_mul_of_nonneg_right inc sl
    dsimp [pole] at gain ⊢
    nlinarith only [base,gain,adv]
  · rcases hz.2 with o|o|⟨rfl,rfl,mem⟩
    · exact (odd (Or.inl o)).elim
    · exact (odd (Or.inr o)).elim
    have roof := middle_roof hm.1 hz.1 (mixed_zero hp hz hm row).le
    have pos : 0<f.C-Data.a z/2 := by dsimp [Data.C]; linarith only [za,f.Llo,f.ehi]
    have md : 0≤f.C-Data.a m := by dsimp [Data.C]; linarith only [ma,f.Llo,f.ehi]
    have zd : 0≤pole f s-Data.a z := by linarith only [(pole_box (f:=f) sl sh).1,za]
    have pre : 0≤(1+f.e+s)*(pole f s-Data.a z) := mul_nonneg (by linarith only [f.epos,sl]) zd
    have one := mul_le_mul_of_nonneg_left roof pre
    have two := mul_le_mul_of_nonneg_right (le_of_lt mem) md
    change (1+f.e+s)*f.roof (Data.a z/2)*(pole f s-Data.a z)*(f.C-Data.a m) ≤ _ at two
    have rhs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show f.C-Data.a m≤pole f s-Data.a m by dsimp [pole]; linarith only [sl]) zp) pos.le
    apply (mul_le_mul_iff_left₀ pos).mp
    nlinarith only [one,two,rhs]

theorem zero_ratio {s : ℝ} (sl : 0≤s) (sh : s≤1/16) {z : Pt} (hz : f.strip z)
    (mem : patch f s z) : 1/3≤f.n z/(pole f s-Data.a z) := by
  obtain ⟨_,_,az,za,_⟩ := strip_facts hz
  have den : 0<pole f s-Data.a z := by linarith only [(pole_box (f:=f) sl sh).1,za]
  have root := (roof_box hz).1
  have small : f.C-Data.a z/2≤3*(f.roof (Data.a z/2)) := by
    dsimp [Data.C]; linarith only [root,f.Lhi,f.epos,az]
  change (1+f.e+s)*f.roof (Data.a z/2)*(pole f s-Data.a z)<f.n z*(f.C-Data.a z/2) at mem
  have extra := mul_nonneg (show 0≤f.e+s by linarith only [f.epos,sl])
    (mul_nonneg (show 0≤f.roof (Data.a z/2) by linarith only [root]) den.le)
  apply (le_div_iff₀ den).2
  apply (mul_le_mul_iff_left₀ (show 0<f.roof (Data.a z/2) by linarith only [root])).mp
  nlinarith only [extra,mem,mul_le_mul_of_nonneg_left small (f.epos.le.trans hz.2.1.le)]

#print axioms mixed_margin
#print axioms zero_ratio
end
end RidgePoleTrade
