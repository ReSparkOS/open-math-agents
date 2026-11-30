import ShiftedCutConstant

/-! Conversion of a certified lower area to an explicit integer coefficient. -/
namespace RetunedRidgeCoefficient
open Real
open private log_two_bounds from ShiftedCutConstant
noncomputable section

def areaFloor : ℝ := 5803416121/19531250000
def bound : ℝ := 2.646363543977

theorem coefficient_lt : SevenCoefficient.coefficient areaFloor < bound := by
  let x : ℝ := 8614859869186023/100000000000000000
  have tail := sum_range_le_log_div (x:=x) (by norm_num [x]) (by norm_num [x]) 7
  have monotone : log ((1+x)/(1-x)) < log (4*areaFloor) :=
    log_lt_log (by norm_num [x]) (by norm_num [x,areaFloor])
  norm_num [x,Finset.sum_range_succ] at tail monotone
  have lp : 0 < log 2 := log_pos (by norm_num)
  have iden : log (1/areaFloor) = 2*log 2-log (4*areaFloor) := by
    have ap : 0 < areaFloor := by norm_num [areaFloor]
    rw [one_div,log_inv,log_mul (by norm_num) ap.ne',show (4:ℝ)=2*2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    ring
  have hi : logb 2 (1/areaFloor) < (bound/2)^2 := by
    rw [logb,div_lt_iff₀ lp,iden]
    dsimp [bound]
    linarith only [log_two_bounds.2,tail,monotone]
  have nonneg : 0 ≤ logb 2 (1/areaFloor) :=
    (logb_pos (by norm_num) (by norm_num [areaFloor])).le
  have sq := sq_sqrt nonneg
  have pos := sqrt_nonneg (logb 2 (1/areaFloor))
  unfold SevenCoefficient.coefficient
  dsimp [bound] at hi ⊢
  nlinarith only [hi,sq,pos]

#print axioms coefficient_lt
end
end RetunedRidgeCoefficient
