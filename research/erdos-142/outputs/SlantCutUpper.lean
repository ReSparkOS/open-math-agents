import SlantCutOld

/-! Upper-old mixed returns at the displaced pole L-1/256. -/
namespace SlantCutUpper

/-- The strip identities, upper-wall clearance and sum advance give the root
inequality before introducing the positive trim u. -/
theorem root {s ne nm ae am be bm : ℝ}
    (middle : am+bm+nm=49/80) (endpoint : ae+be+ne=49/80)
    (mcap : am≤1/2) (mpos : 0≤nm) (bpos : 0≤be) (advance : 2*nm≤ne)
    (level : ne-2*nm=2*(191/160-s))
    (slant : 2*SlantCutOld.tau s≤2*bm-be) :
    nm*(49/80-1/256-ae) ≤ ne*(49/80-1/256-am) := by
  let r := ne-2*nm
  have rp : 0≤r := by dsimp [r]; linarith only [advance]
  have clearance : 2*(1/256)*(11/20+(9/8)*r) ≤ 2*bm-be := by
    unfold SlantCutOld.tau at slant
    dsimp [r]
    linarith only [slant,level]
  have form : ne*(49/80-1/256-am) - nm*(49/80-1/256-ae) =
      r*(bm-1/256) + nm*(2*bm-be-1/256) := by
    rw [show am=49/80-bm-nm by linarith only [middle],
        show ae=49/80-be-ne by linarith only [endpoint]]
    dsimp [r]
    ring
  apply sub_nonneg.mp
  rw [form]
  by_cases big : 1/256≤bm
  · exact add_nonneg (mul_nonneg rp (sub_nonneg.mpr big))
      (mul_nonneg mpos (by linarith only [clearance,rp]))
  · have mlow : 17/160≤nm := by linarith only [mcap,middle,not_le.mp big]
    have bmlo : (1/256)*(11/20+(9/8)*r)≤bm := by linarith only [clearance,bpos]
    have quad : 0≤(9/8)*r^2-(27/128)*r+17/1600 := by nlinarith only [sq_nonneg (r-3/32)]
    nlinarith only [mul_nonneg rp (sub_nonneg.mpr bmlo),
      mul_nonneg mpos (sub_nonneg.mpr clearance),quad,
      mul_nonneg (sub_nonneg.mpr mlow) (show 0≤1/10+(9/4)*r by linarith only [rp])]

#print axioms root
end SlantCutUpper
