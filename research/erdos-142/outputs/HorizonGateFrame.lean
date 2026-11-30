import HorizonGateCommon
import HorizonSeamOldSum

namespace HorizonGateFrame
open RefinedRowGeometry (Pt unitOpen lift ModRow)
noncomputable section

abbrev Old := HorizonSeamFrame.Old
theorem measurable_old : MeasurableSet {p | Old p} := HorizonSeamFrame.measurable_old
theorem old_unit {p : Pt} (h : Old p) : unitOpen p := HorizonSeamFrame.old_unit h

theorem no_old_sum {p q r : Pt} (hp : Old p) (hq : Patch q) (hr : Old r)
    (row : ModRow p q r) : False := by
  obtain ⟨w,i,j,hw,_,rfl⟩ := hq
  obtain ⟨k,l,_,_,rx,ry⟩ := carries (old_unit hp) (old_unit hr) hw row
  have center : HorizonSeamFrame.Patch (lift w 0 0) :=
    ⟨w,0,0,hw,Or.inl ⟨rfl,rfl⟩,rfl⟩
  apply HorizonSeamOldSum.no_old_sum hp center hr
  exact ⟨k,l,by norm_num [lift]; linarith only [rx],by norm_num [lift]; linarith only [ry]⟩

theorem previous_gate {w : Pt} (hw : Base w)
    (hg : (741/1000)*(2*b-1-w.1)<w.2) : Gate w := by
  have roof := hw.2.2.2
  have x := (base_box hw).1.1
  have y := (base_unit hw).2.2.1
  have dp : 0<(1+w.1)/2-17/100 := by linarith only [x]
  have de : 0<w.1-17/100 := by linarith only [x]
  constructor
  · dsimp [b,s,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t] at hg roof ⊢
    linarith only [hg,roof]
  · rcases le_or_gt 0 (2*b-1-w.1) with h|h
    · have line : rho*(w.1-17/100) ≤ (741/1000)*((1+w.1)/2-17/100) := by
        dsimp [rho,b,HorizonSeamFrame.b] at h ⊢
        linarith only [h]
      nlinarith only [mul_le_mul_of_nonneg_right line h,mul_lt_mul_of_pos_right hg dp]
    · unfold rho
      nlinarith only [mul_neg_of_neg_of_pos h de,mul_pos y dp]

theorem contains_previous {p : Pt} (hp : HorizonSeamFrame.Patch p) : Patch p := by
  obtain ⟨w,i,j,h,t,rfl⟩ := hp
  refine ⟨w,i,j,h,?_,rfl⟩
  rcases t with a|b|⟨i,j,g⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr ⟨i,j,previous_gate h g⟩)

#print axioms no_old_sum
#print axioms contains_previous
end
end HorizonGateFrame
