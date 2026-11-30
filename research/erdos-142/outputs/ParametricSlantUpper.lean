import RefinedRowGeometry

/-! A rational check for the entire family of displaced upper-return poles. -/
namespace ParametricSlantUpper

/-- The tangent line to (M+r)/(2M+r) is a global upper bound on r≥0.
The hypotheses permit independent upward rounding of slope and intercept. -/
theorem tangent_majorizes {M t lam mu : ℝ} (Mp : 0<M) (tn : 0≤t)
    (slope : M≤mu*(2*M+t)^2)
    (intercept : (M+t)*(2*M+t)-t*M≤lam*(2*M+t)^2)
    {r : ℝ} (rn : 0≤r) : M+r≤(2*M+r)*(lam+mu*r) := by
  have den : 0<(2*M+t)^2 := pow_pos (by linarith only [Mp,tn]) _
  have h₁ := mul_le_mul_of_nonneg_right slope rn
  have h₂ := add_le_add intercept h₁
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0≤2*M+r by linarith)
  apply (mul_le_mul_iff_left₀ den).mp
  nlinarith only [h₃,mul_nonneg Mp.le (sq_nonneg (r-t))]

/-- An odd mixed row pays the untrimmed displaced-pole root on the whole
family. This takes only linear geometric row information and the tangent test. -/
theorem upper_root_at {L xi M U ne nm ae am be bm : ℝ}
    (xp : 0≤xi) (mdef : M=L-1/2-xi)
    (middle : am+bm+nm=L) (endpoint : ae+be+ne=L) (mcap : am≤1/2)
    (mpos : 0≤nm) (bpos : 0≤be) (advance : 2*nm≤ne)
    (half : 1/2≤U)
    (major : M+(ne-2*nm)≤(2*M+(ne-2*nm))*U)
    (wall : 2*xi*U≤2*bm-be) :
    nm*(L-xi-ae)≤ne*(L-xi-am) := by
  let r := ne-2*nm
  have rp : 0≤r := by dsimp [r]; linarith only [advance]
  have clear : 2*xi*U≤2*bm-be := wall
  have form : ne*(L-xi-am)-nm*(L-xi-ae) = r*(bm-xi)+nm*(2*bm-be-xi) := by
    rw [show am=L-bm-nm by linarith only [middle],show ae=L-be-ne by linarith only [endpoint]]
    dsimp [r]; ring
  apply sub_nonneg.mp
  rw [form]
  by_cases big : xi≤bm
  · have paid : 0≤2*bm-be-xi := by
        nlinarith only [clear,mul_nonneg xp (sub_nonneg.mpr half)]
    exact add_nonneg (mul_nonneg rp (sub_nonneg.mpr big)) (mul_nonneg mpos paid)
  · have above : M≤nm := by linarith only [mcap,middle,mdef,not_le.mp big]
    have one : xi*U ≤ bm := by linarith only [clear,bpos]
    have maj : M+r≤(2*M+r)*U := major
    have w : 0≤2*U-1 := by linarith only [half]
    have base : 0≤r*(U-1)+nm*(2*U-1) := by
      nlinarith only [maj,mul_nonneg (sub_nonneg.mpr above) w]
    nlinarith only [mul_nonneg rp (sub_nonneg.mpr one),
      mul_nonneg mpos (sub_nonneg.mpr clear),mul_nonneg xp base]

theorem upper_root {L xi M lam mu ne nm ae am be bm : ℝ}
    (xp : 0≤xi) (mdef : M=L-1/2-xi)
    (middle : am+bm+nm=L) (endpoint : ae+be+ne=L) (mcap : am≤1/2)
    (mpos : 0≤nm) (bpos : 0≤be) (advance : 2*nm≤ne)
    (lamlo : 1/2≤lam) (mulo : 0≤mu)
    (major : ∀ r : ℝ, 0≤r → M+r≤(2*M+r)*(lam+mu*r))
    (wall : 2*xi*(lam+mu*(ne-2*nm))≤2*bm-be) :
    nm*(L-xi-ae)≤ne*(L-xi-am) := by
  have hr : 0≤ne-2*nm := by linarith only [advance]
  apply upper_root_at xp mdef middle endpoint mcap mpos bpos advance _ (major _ hr) wall
  linarith only [lamlo,mul_nonneg mulo hr]

/-- The 13/42, 8/13 point passes the upper-return condition at xi=1/98
with the modest integer denominators 42 and 29 for its slant parameters. -/
theorem sample_majorant (r : ℝ) (hr : 0≤r) :
    (8/13-1/2-1/98)+r ≤ (2*(8/13-1/2-1/98)+r)*(23/42+(33/29)*r) := by
  apply tangent_majorizes (t:=(3/32:ℝ)) <;> first | exact hr | norm_num

#print axioms tangent_majorizes
#print axioms upper_root
#print axioms sample_majorant
end ParametricSlantUpper
