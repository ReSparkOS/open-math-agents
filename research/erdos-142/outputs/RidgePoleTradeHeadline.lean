import RidgePoleTradeInteger

namespace RidgePoleTrade
open Real
noncomputable section

/-- A uniform finite threshold for ordinary subsets of {1,...,N}. -/
theorem effective_roth (N : ℕ) (positive : 0<N) (large : 32400000000≤Real.logb 2 (N:ℝ)) :
    (N:ℝ)*(2:ℝ)^(-(1333/500:ℝ)*Real.sqrt (Real.logb 2 (N:ℝ)))≤(rothNumberNat N:ℝ) := by
  let x := Real.sqrt (Real.logb 2 (N:ℝ))
  let d := ⌊x⌋₊
  have log0 : 0≤Real.logb 2 (N:ℝ) := by linarith only [large]
  have xp : 0≤x := Real.sqrt_nonneg _
  have xsq : x^2=Real.logb 2 (N:ℝ) := Real.sq_sqrt log0
  have hxl : 180000≤x := by nlinarith only [xsq,large,xp]
  have lower : 180000≤d := Nat.le_floor (by exact_mod_cast hxl)
  have dl : (d:ℝ)≤x := Nat.floor_le xp
  have dh : x<(d:ℝ)+1 := Nat.lt_floor_add_one x
  have top : Real.logb 2 (N:ℝ)≤(((d+1)^2:ℕ):ℝ) := by
    push_cast; nlinarith only [xsq,mul_nonneg (sub_nonneg.mpr dh.le)
      (show 0≤(d:ℝ)+1+x by positivity)]
  have room : N≤2^((d+1)^2) := by
    have power := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) top
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast positive),
      Real.rpow_natCast] at power
    exact_mod_cast power
  have integer := effective_integer N d lower room
  have quotient : ((1333*d/500:ℕ):ℝ)≤(1333/500:ℝ)*x := by
    have h : (1333*d/500)*500≤1333*d := Nat.div_mul_le_self _ _
    have hr : ((1333*d/500:ℕ):ℝ)*500≤1333*(d:ℝ) := by exact_mod_cast h
    linarith only [hr,dl]
  have mon := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) quotient
  rw [Real.rpow_natCast] at mon
  have total := integer.trans (mul_le_mul_of_nonneg_right mon (Nat.cast_nonneg _))
  have pos : 0<(2:ℝ)^((1333/500:ℝ)*x) := Real.rpow_pos_of_pos (by norm_num) _
  change (N:ℝ)*(2:ℝ)^(-(1333/500:ℝ)*x)≤_
  rw [neg_mul,Real.rpow_neg (by norm_num : (0:ℝ)≤2),←div_eq_mul_inv]
  exact (div_le_iff₀ pos).mpr (by simpa only [mul_comm] using total)

#print axioms effective_roth

theorem benchmark_comparison :
    (1333/500:ℝ)<2*Real.sqrt (Real.logb 2 (24/7)) := by
  have integer : (2:ℝ)^231<(24/7:ℝ)^130 := by norm_num
  have logs := Real.log_lt_log (show 0<(2:ℝ)^231 by positivity) integer
  rw [Real.log_pow,Real.log_pow] at logs
  have low : 231/130<Real.logb 2 (24/7) := by
    apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
    norm_num at logs
    linarith only [logs]
  have root := Real.sq_sqrt (show 0≤Real.logb 2 (24/7) by linarith only [low])
  nlinarith only [root,low,Real.sqrt_nonneg (Real.logb 2 (24/7))]

#print axioms benchmark_comparison
end
end RidgePoleTrade
