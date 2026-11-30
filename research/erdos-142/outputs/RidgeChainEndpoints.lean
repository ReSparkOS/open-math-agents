import RidgeAlternatingAdvance

namespace HorizonRidgeParameters.Data
open RefinedRowGeometry (Pt ModRow lift)
noncomputable section
variable {f : HorizonRidgeParameters.Data}

theorem score_horizontal_floor {w : Pt} (hw : f.strip w) (hs : f.scorePatch w) :
    f.e/40 < a w := by
  have A := hw.2.2.2.1
  have az : 0≤a w := by unfold a RefinedRowGeometry.a; linarith only [hw.1.2.1]
  have nphys : f.n w≤f.L-a w := by unfold n a RefinedRowGeometry.a; linarith only [hw.1.2.2.2]
  have sh : f.n w≤f.shoulder (a w) := by
    rcases hw.2.2.2.2 with l|h
    · exact l.le.trans (le_max_left ..)
    · exact (by linarith only [h] : f.n w ≤ f.h+a w-f.start).trans (le_max_right ..)
  have sh' : f.shoulder (a w) ≤ f.shoulder (a w/2)+a w/2 := by
    apply max_le
    · have u : f.h ≤ f.shoulder (a w/2) := le_max_left ..
      linarith only [u,az]
    · have u : f.h+a w/2-f.start ≤ f.shoulder (a w/2) := le_max_right ..
      linarith only [u]
  have lip : f.n w-a w/2 ≤ f.roof (a w/2) := by
    exact le_min (by linarith only [nphys,az]) (le_min (by linarith only [hw.2.2.1,az])
      (by linarith only [sh,sh']))
  have fh : 23/100 ≤ f.h := by dsimp [h]; linarith only [f.Llo]
  have floor : 23/100 ≤ f.roof (a w/2) := by
    apply le_min
    · linarith only [f.Llo,A]
    · exact le_min (by dsimp [H,h,V]; linarith only [f.Llo]) (fh.trans (le_max_left ..))
  have pos : (7/100:ℝ) ≤ f.C-a w := by dsimp [C]; linarith only [f.Llo,A,f.ehi]
  have rp := mul_le_mul floor pos (by norm_num) (by linarith only [floor])
  have rc : f.roof (a w/2) ≤ f.H := (min_le_right ..).trans (min_le_left ..)
  have s1 : f.roof (a w/2)+(f.C-a w/2) ≤ 1 := by
    dsimp [H,h,V] at rc; dsimp [C]; linarith only [rc,f.Lhi,f.epos,az]
  have den : 0≤f.C-a w/2 := by linarith only [pos,az]
  change (1+f.e)*f.roof (a w/2)*(f.C-a w) < f.n w*(f.C-a w/2) at hs
  nlinarith only [hs,f.epos,mul_le_mul_of_nonneg_left rp f.epos.le,
    mul_le_mul_of_nonneg_right lip den,mul_le_mul_of_nonneg_left s1 az]

theorem turn_gap : (1/36:ℝ) ≤ f.upperTurn-f.lowerTurn := by
  dsimp [upperTurn,lowerTurn,C,H,h,V]; linarith only [f.Lhi,f.epos]

/-- After a zero/odd/zero segment the final coordinate has crossed 1/4.
No further zero step can follow because its endpoint must lie below 1/2. -/
theorem turn_cross_quarter {patch : Pt → Prop} {w z v p q : Pt} {i j k l k' l' : ℤ}
    (hs : f.scorePatch w) (hw : f.Q patch w i j)
    (hz : f.Q patch z k l) (hz' : f.Q patch z k' l') (hv : f.Q patch v 0 0)
    (hp : f.P p) (hq : f.P q) (odd : (k=1 ∧ l=0) ∨ (k=0 ∧ l=1))
    (r : ModRow p (lift w i j) (lift z k l)) (s : ModRow q (lift z k' l') (lift v 0 0)) :
    1/4 < a v := by
  obtain ⟨l,u,_,_⟩ := turn_window hs hw hz hp odd r
  have d := turn_advance hs hw hz hz' hv hp hq odd r s
  have pos := mul_pos (sub_pos.mpr l) (sub_pos.mpr u)
  have lo : 1/4 ≤ f.lowerTurn := by dsimp [lowerTurn,C]; linarith only [f.Llo,f.ehi]
  linarith only [d,pos,f.epos,lo,l]

#print axioms score_horizontal_floor
#print axioms turn_gap
#print axioms turn_cross_quarter
end
end HorizonRidgeParameters.Data
