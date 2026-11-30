import ShiftedCutConstant

/-! Exact rational enclosure for the coefficient of the certified perspective seam area. -/
namespace HorizonGateCoefficient

open Real
noncomputable section

def areaFloor : ℝ := 2989257505675837/10000000000000000
def bound : ℝ := 2.6398037150075010

theorem area_pos : 0 < areaFloor := by norm_num [areaFloor]
theorem area_lt_one : areaFloor < 1 := by norm_num [areaFloor]

theorem coefficient_bounds :
    (2.6398037150075009 : ℝ) < SevenCoefficient.coefficient areaFloor ∧
    SevenCoefficient.coefficient areaFloor < bound := by
  let x : ℝ := 489257505675837/5489257505675837
  have lo₄ := sum_range_le_log_div (x:=x) (by norm_num [x]) (by norm_num [x]) 10
  have hi₄ := log_div_le_sum_range_add (x:=x) (by norm_num [x]) (by norm_num [x]) 10
  have lo₂ := sum_range_le_log_div (x:=(1/3:ℝ)) (by norm_num) (by norm_num) 21
  have hi₂ := log_div_le_sum_range_add (x:=(1/3:ℝ)) (by norm_num) (by norm_num) 21
  have arg : (1+x)/(1-x) = 4 * areaFloor := by norm_num [x,areaFloor]
  rw [arg] at lo₄ hi₄
  norm_num [x,Finset.sum_range_succ] at lo₄ hi₄ lo₂ hi₂
  have ident : log (1/areaFloor) = 2 * log 2 - log (4*areaFloor) := by
    rw [one_div,log_inv,log_mul (by norm_num) area_pos.ne',show (4:ℝ)=2*2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    ring
  have lp : 0 < log 2 := log_pos (by norm_num)
  have lo : (2.6398037150075009/2:ℝ)^2 < logb 2 (1/areaFloor) := by
    rw [logb,lt_div_iff₀ lp,ident]
    linarith only [lo₂,hi₄]
  have hi : logb 2 (1/areaFloor) < (bound/2)^2 := by
    rw [logb,div_lt_iff₀ lp,ident]
    dsimp [bound]
    linarith only [hi₂,lo₄]
  have root := sq_sqrt (show 0 ≤ logb 2 (1/areaFloor) by linarith only [lo])
  have pos := sqrt_nonneg (logb 2 (1/areaFloor))
  unfold SevenCoefficient.coefficient
  dsimp [bound] at hi ⊢
  exact ⟨by nlinarith only [lo,root,pos],by nlinarith only [hi,root,pos]⟩

theorem coefficient_lt : SevenCoefficient.coefficient areaFloor < bound :=
  coefficient_bounds.2

#print axioms coefficient_bounds
#print axioms coefficient_lt
end
end HorizonGateCoefficient
