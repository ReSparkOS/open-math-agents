import Mathlib.Tactic

namespace RidgeCornerGain
noncomputable section

/-- The area-efficient old-corner cut supplies uniform gain in the transformed
ratio, even when both ratios approach one. -/
theorem upper_gain {r z d D G t : ℝ} (rl : 1/16≤r) (rh : r<1) (zh : z≤1)
    (dp : 0<d) (dh : d≤1) (dD : 0≤D) (gG : 0≤G) (tp : 0<t)
    (cut : t^2≤D*G) (row : d*(z-r)=(1-r)*D+r*G) :
    t/4 ≤ Real.sqrt (1-r)-Real.sqrt (1-z) := by
  let a := Real.sqrt (1-r)
  let b := Real.sqrt (1-z)
  have aa : a^2=1-r := Real.sq_sqrt (by linarith only [rh])
  have bb : b^2=1-z := Real.sq_sqrt (by linarith only [zh])
  have ap : 0<a := Real.sqrt_pos.2 (by linarith only [rh])
  have bl : 0≤b := Real.sqrt_nonneg _
  have Dp : 0<D := by
    by_contra! neg
    have eq := le_antisymm neg dD
    nlinarith only [cut,eq ▸ cut,sq_pos_of_pos tp]
  have rz : r≤z := by
    by_contra! bad
    nlinarith only [row,mul_neg_of_pos_of_neg dp (sub_neg.mpr bad),
      mul_nonneg (sub_nonneg.mpr rh.le) dD,mul_nonneg (show 0≤r by linarith only [rl]) gG]
  have ba : b≤a := Real.sqrt_le_sqrt (by linarith only [rz])
  have ag := mul_nonneg (sub_nonneg.mpr rl) gG
  have low : a*t/2≤a^2*D+r*G := by
    apply (mul_le_mul_iff_left₀ Dp).mp
    nlinarith only [sq_nonneg (a*D-t/4),cut,mul_nonneg ag dD]
  have ident : d*((a-b)*(a+b))=a^2*D+r*G := by
    linear_combination row-D*aa+d*(aa-bb)
  have hi : d*(a+b)≤2*a := by
    have h := mul_le_mul_of_nonneg_right dh (by linarith only [ap,bl] : 0≤a+b)
    linarith only [h,ba]
  have up := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr ba)
  change t/4≤a-b
  apply (mul_le_mul_iff_left₀ ap).mp
  nlinarith only [low,ident,up]

theorem lower_gain {n u ae am : ℝ} (np : 0≤n) (amhi : am≤1/2)
    (lower : 5/19+2*n≤u) (apos : 11/19-1/2-149981/1900000+5/19+2*n-9/38 ≤ ae) :
    1/1000 ≤ u*(11/19-am)-n*(11/19-ae) := by
  have dp : 0≤11/19-am := by linarith only [amhi]
  have h1 := mul_le_mul_of_nonneg_right lower dp
  have h2 := mul_nonneg (sub_nonneg.mpr amhi) (show 0≤5/19+2*n by linarith only [np])
  have h3 := mul_le_mul_of_nonneg_left apos np
  nlinarith only [h1,h2,h3,sq_nonneg (n-749981/7600000)]

#print axioms upper_gain
#print axioms lower_gain
end
end RidgeCornerGain
