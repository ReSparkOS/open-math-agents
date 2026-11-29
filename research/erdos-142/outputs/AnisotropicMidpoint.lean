import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! An anisotropic gain for the planar height in EHPS, arXiv:2406.12290,
Proposition 2.2 and Section 4. The geometric inputs of Lemma 4.4 and
Corollaries 4.5 and 4.7 are hypotheses. This file checks the scalar
strengthening and determinant of a single block. -/
namespace AnisotropicMidpoint

/-- The ordinary level of the modular middle is at most the mean level. -/
theorem primary_gain (sx sy sz : ℝ) (nonneg : 0 ≤ sy)
    (carry : sy ≤ (sx + sz) / 2) :
    (sx - sz)^2 / 2 ≤ sx^2 + sz^2 - 2*sy^2 := by
  have p : 0 ≤ (sx + sz)/2 + sy := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr carry) p]

noncomputable def height (ε s g : ℝ) : ℝ := 24 / ε^2 * s^2 + 6*g

/-- Here da, db are ordinary endpoint-coordinate differences, s is the
ordinary level, and gx, gy, gz are the folded squares of the first coordinates.
The two alternatives are the primary margin and the folded-coordinate gain
on the complementary branch. -/
theorem ehps_row (ε sx sy sz da db gx gy gz : ℝ)
    (he : 0 < ε) (he1 : ε < 1)
    (level : sx - sz = da + db)
    (nonneg : 0 ≤ sy) (carry : sy ≤ (sx+sz)/2)
    (diam : da^2 + db^2 ≤ 2)
    (gx0 : 0 ≤ gx) (gz0 : 0 ≤ gz) (gy1 : gy ≤ 1/4)
    (casesEHPS : ε^2 / 2 ≤ sx^2+sz^2-2*sy^2 ∨
      da^2 / 2 ≤ gx+gz-2*gy) :
    da^2 + db^2 + (6 / ε^2) * (da+db)^2 ≤
      height ε sx gx + height ε sz gz - 2 * height ε sy gy := by
  have he2 : 0 < ε^2 := by positivity
  have e2le : ε^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he1.le) (show 0 ≤ 1+ε by linarith)]
  have coef : 0 ≤ (12 : ℝ) / ε^2 := by positivity
  have four : 4 ≤ (12 : ℝ) / ε^2 := by
    apply (le_div_iff₀ he2).2
    linarith
  have ds := primary_gain sx sy sz nonneg carry
  rw [level] at ds
  have reserved := mul_le_mul_of_nonneg_left ds coef
  have reduced : da^2+db^2 ≤
      (12/ε^2) * (sx^2+sz^2-2*sy^2) + 6 * (gx+gz-2*gy) := by
    rcases casesEHPS with big | small
    · have pay := mul_le_mul_of_nonneg_left big coef
      have unit : (12/ε^2) * (ε^2/2) = 6 := by
        field_simp
        norm_num
      rw [unit] at pay
      linarith
    · have pad := mul_le_mul_of_nonneg_right four (sq_nonneg (da+db))
      nlinarith [sq_nonneg (2*da+db)]
  calc
    _ = (da^2 + db^2) + (12/ε^2) * ((da+db)^2/2) := by ring
    _ ≤ ((12/ε^2) * (sx^2+sz^2-2*sy^2) + 6 * (gx+gz-2*gy)) +
        (12/ε^2) * (sx^2+sz^2-2*sy^2) := add_le_add reduced reserved
    _ = _ := by unfold height; ring

/-- The two eigenvalues of this block have product 1 + 12/ε². -/
theorem block_det (ε : ℝ) :
    Matrix.det !![1+6/ε^2, 6/ε^2; 6/ε^2, 1+6/ε^2] = 1+12/ε^2 := by
  rw [Matrix.det_fin_two_of]
  ring

#print axioms primary_gain
#print axioms ehps_row
#print axioms block_det
end AnisotropicMidpoint
