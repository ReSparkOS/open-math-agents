import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Physical area of the optional zero-tag sheet at the shifted cut 245/192. -/
namespace ShiftedCutSheetArea

open Set MeasureTheory
noncomputable section

/-- Strict inequalities exclude the bounding graphs and the two tips. -/
def sheet : Set (ℝ × ℝ) := {p |
  29/96 < p.1 ∧ p.1 < 1/2 ∧ 197/192-p.1-(43/768)/(p.1-5/96) < p.2 ∧
  p.2 < 1/2 ∧ p.2 < 173/192-p.1}

private def lower (x : ℝ) := 197/192-x-(43/768)/(x-5/96)
private def strip (l r m b : ℝ) :=
  regionBetween lower (fun x => m*x+b) (Ioc l r)

private theorem measurable_strip (l r m b : ℝ) : MeasurableSet (strip l r m b) := by
  unfold strip lower
  exact measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioc

private def first := strip (29/96) (77/192) 0 (1/2)
private def second := strip (77/192) (1/2) (-1) (173/192)

private theorem sheet_split : sheet = first ∪ second := by
  ext ⟨x,y⟩
  change (29/96 < x ∧ x < 1/2 ∧ lower x < y ∧ y < 1/2 ∧ y < 173/192-x) ↔
    (((29/96 < x ∧ x ≤ 77/192) ∧ lower x < y ∧ y < 0*x+1/2) ∨
     ((77/192 < x ∧ x ≤ 1/2) ∧ lower x < y ∧ y < -1*x+173/192))
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    by_cases h : x ≤ 77/192
    · exact Or.inl ⟨⟨h₁,h⟩,h₃,by linarith⟩
    · exact Or.inr ⟨⟨lt_of_not_ge h,h₂.le⟩,h₃,by linarith⟩
  · rintro (⟨⟨h₁,h₂⟩,h₃,h₄⟩ | ⟨⟨h₁,h₂⟩,h₃,h₄⟩)
    · exact ⟨h₁,by linarith,h₃,by linarith,by linarith⟩
    · have h : x ≠ 1/2 := by
        rintro rfl
        norm_num [lower] at h₃ h₄
        linarith
      exact ⟨by linarith,lt_of_le_of_ne h₂ h,h₃,by linarith,by linarith⟩

theorem measurableSet_sheet : MeasurableSet sheet := by
  rw [sheet_split]
  exact (measurable_strip ..).union (measurable_strip ..)

private theorem disjoint_strips : Disjoint first second := by
  rw [Set.disjoint_left]
  intro p hp hq
  exact (not_lt_of_ge hp.1.2) hq.1.1

private def primitive (m b x : ℝ) :=
  (m+1)/2*x^2+(b-197/192)*x+(43/768)*Real.log (x-5/96)

private theorem primitive_deriv (m b x : ℝ) (hx : 5/96 < x) :
    HasDerivAt (primitive m b) (m*x+b-lower x) x := by
  have hp := (((hasDerivAt_id x).pow 2).const_mul ((m+1)/2)).add
    ((hasDerivAt_id x).const_mul (b-197/192))
  have hg := (((hasDerivAt_id x).sub_const (5/96)).log (sub_ne_zero.mpr hx.ne')).const_mul (43/768)
  have hd := hp.add hg
  change HasDerivAt (primitive m b) _ x at hd
  convert hd using 1
  simp [lower]
  ring

private theorem strip_area (l r m b : ℝ) (hl : 5/96 < l) (hlr : l ≤ r)
    (h : ∀ x ∈ Ioc l r, lower x ≤ m*x+b) :
    volume (strip l r m b) = ENNReal.ofReal (primitive m b r-primitive m b l) ∧
    0 ≤ primitive m b r-primitive m b l := by
  have cf : ContinuousOn lower (Icc l r) := by
    unfold lower
    fun_prop (disch := first | assumption | intro x hx; exact (sub_pos.mpr (hl.trans_le hx.1)).ne')
  have cg : Continuous (fun x : ℝ => m*x+b) := by fun_prop
  have cd := cg.continuousOn.sub cf
  have integral : (∫ x in Ioc l r, ((fun t => m*t+b)-lower) x) =
      primitive m b r-primitive m b l := by
    rw [← intervalIntegral.integral_of_le hlr]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le hlr]
      exact fun x hx => primitive_deriv m b x (hl.trans_le hx.1)
    · exact cd.intervalIntegrable_of_Icc hlr
  constructor
  · change (volume.prod volume) (regionBetween _ _ _) = _
    rw [volume_regionBetween_eq_integral
      (cf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (cg.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc h,integral]
  · rw [← integral]
    exact setIntegral_nonneg measurableSet_Ioc (fun x hx => sub_nonneg.mpr (h x hx))

/-- The logarithm comes from the reciprocal of the affine score denominator. -/
theorem volume_sheet :
    volume.real sheet = (43/768)*Real.log (43/24) - 2185/73728 := by
  have h₁ := strip_area (29/96) (77/192) 0 (1/2) (by norm_num) (by norm_num) (by
    intro x hx
    have hxa := hx.1
    have hd : 0 < x-5/96 := by linarith
    unfold lower
    have hw : 197/192-x-(0*x+1/2) ≤ (43/768)/(x-5/96) := (le_div_iff₀ hd).mpr (by
      nlinarith [mul_nonneg (show 0 ≤ x-29/96 by linarith) (show 0 ≤ x-53/192 by linarith)])
    linarith)
  have h₂ := strip_area (77/192) (1/2) (-1) (173/192) (by norm_num) (by norm_num) (by
    intro x hx
    have hxa := hx.1
    have hxb := hx.2
    have hd : 0 < x-5/96 := by linarith
    unfold lower
    have hw : 197/192-x-((-1)*x+173/192) ≤ (43/768)/(x-5/96) :=
      (le_div_iff₀ hd).mpr (by nlinarith)
    linarith)
  rw [sheet_split,Measure.real,measure_union disjoint_strips (measurable_strip ..),first,second,h₁.1,h₂.1,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h₁.2,ENNReal.toReal_ofReal h₂.2]
  have logRatio := Real.log_div (show (43:ℝ)/96 ≠ 0 by norm_num) (show (1:ℝ)/4 ≠ 0 by norm_num)
  norm_num at logRatio
  norm_num [primitive]
  linarith

#print axioms volume_sheet
end
end ShiftedCutSheetArea
