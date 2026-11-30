import RidgeParameters

/-! Every open trapezoid of the rational window belongs to the same flat-wall tile. -/
namespace RidgeAreaFineModel
open RefinedRowGeometry
open RidgeParameters (improved)
noncomputable section

abbrev ε : ℝ := 1/1000000000
noncomputable abbrev C : ℝ := 18/31-ε
noncomputable abbrev roof := improved.roof
abbrev finiteTile := improved.tile improved.scorePatch

theorem roof0 {x : ℝ} (_hl : 0 ≤ x) (_hr : x ≤ 537000031/7750000000) :
    roof (x/2) ≤ (15/62)+(0)*x := by
  unfold roof RidgeParameters.Data.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [RidgeParameters.Data.shoulder,max_le_iff,RidgeParameters.Data.h,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.improved]; constructor <;> linarith

theorem roof1 {x : ℝ} (_hl : 537000031/7750000000 ≤ x) (_hr : x ≤ 2537000031/7750000000) :
    roof (x/2) ≤ (3212999969/15500000000)+(1/2)*x := by
  unfold roof RidgeParameters.Data.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [RidgeParameters.Data.shoulder,max_le_iff,RidgeParameters.Data.h,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.improved]; constructor <;> linarith

theorem roof2 {x : ℝ} (_hl : 2537000031/7750000000 ≤ x) (_hr : x ≤ 13/31) :
    roof (x/2) ≤ (23/62)+(0)*x := by
  unfold roof RidgeParameters.Data.roof
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by norm_num [RidgeParameters.Data.H,RidgeParameters.Data.h,RidgeParameters.Data.V,RidgeParameters.Data.T,RidgeParameters.Data.start,RidgeParameters.Data.C,RidgeParameters.improved])


end
end RidgeAreaFineModel
