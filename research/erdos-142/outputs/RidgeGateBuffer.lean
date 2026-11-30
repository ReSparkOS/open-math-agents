import Mathlib.Tactic

namespace RidgeGateBuffer

/-- A retained wall row gains at least T/48 in the cube-root angle.
The deleted corner is G<T and D^2 G<T^3. -/
theorem wall {x y D G d r T : ℝ} (x0 : 0<x) (x1 : x≤1)
    (y0 : 0≤y) (yx : y≤x) (d0 : 0≤d) (d1 : d≤1)
    (D0 : 0≤D) (G0 : 0≤G) (r0 : 1/16≤r) (T0 : 0<T)
    (row : d*(x^3-y^3)=x^3*D+r*G)
    (keep : T≤G ∨ T^3≤D^2*G) : T/48≤x-y := by
  by_contra! bad
  have xs : 0<x^2 := sq_pos_of_pos x0
  have y2 : y^2≤x^2 := pow_le_pow_left₀ y0 yx 2
  have xy := mul_le_mul_of_nonneg_left yx x0.le
  have fac : x^2+x*y+y^2≤3*x^2 := by linarith only [xy,y2]
  have diff := mul_le_mul_of_nonneg_left fac (sub_nonneg.mpr yx)
  have cube0 : 0≤x^3-y^3 := sub_nonneg.mpr (pow_le_pow_left₀ y0 yx 3)
  have c := mul_le_mul_of_nonneg_right d1 cube0
  have gain := mul_lt_mul_of_pos_right bad (show 0<3*x^2 by positivity)
  have g := mul_le_mul_of_nonneg_right r0 G0
  have big : x^3*D+G/16 < T*x^2/16 := by nlinarith only [row,diff,c,gain,g]
  have gb : G<T*x^2 := by nlinarith only [big,mul_nonneg (pow_nonneg x0.le 3) D0]
  have db : x*D<T := by
    apply (mul_lt_mul_iff_left₀ xs).mp
    nlinarith only [big,G0,mul_pos T0 xs]
  rcases keep with h|h
  · have xx : x^2≤1 := by simpa using pow_le_pow_left₀ x0.le x1 2
    nlinarith only [gb,h,mul_le_mul_of_nonneg_left xx T0.le]
  · have a := mul_le_mul_of_nonneg_left gb.le (sq_nonneg D)
    have b := mul_lt_mul_of_pos_right (show (x*D)^2<T^2 by
      nlinarith only [mul_pos (sub_pos.mpr db) (show 0<T+x*D by positivity)]) T0
    nlinarith only [a,b,h]

/-- The shoulder amplification is uniform once the endpoint survives the
small triangular deletion. The left side is the relative base increase. -/
theorem relative_gain {w v gap distance : ℝ} (wp : 0<w) (wl : w≤distance)
    (vl : 0≤v) (vh : v≤32*distance) (gl : w*distance/3≤gap) :
    w/99 ≤ gap/(w+v) := by
  apply (le_div_iff₀ (by linarith only [wp,vl])).mpr
  have h := mul_le_mul_of_nonneg_left (show w+v≤33*distance by linarith only [wl,vh]) wp.le
  nlinarith only [h,gl]

#print axioms wall
#print axioms relative_gain
end RidgeGateBuffer
