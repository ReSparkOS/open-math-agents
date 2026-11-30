import CriticalCutConstant
import ShiftedCutConstant

/-! Strict comparisons of the exact leading base-two coefficients. -/
namespace ShiftedCutComparison
open SevenCoefficient

theorem improves_critical_cut :
    coefficient ShiftedCutConstant.theta < coefficient CriticalCutConstant.theta := by
  apply coefficient_lt_of_area_gt CriticalCutConstant.theta_pos _ ShiftedCutConstant.theta_lt_one
  linarith only [CriticalCutConstant.theta_bounds.2, ShiftedCutConstant.theta_bounds.1]

theorem improves_EHPS :
    coefficient ShiftedCutConstant.theta < coefficient (7/24) := by
  apply coefficient_lt_of_area_gt (by norm_num) _ ShiftedCutConstant.theta_lt_one
  linarith only [ShiftedCutConstant.theta_bounds.1]

#print axioms improves_critical_cut
#print axioms improves_EHPS
end ShiftedCutComparison
