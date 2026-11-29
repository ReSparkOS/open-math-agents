import SevenScoreReturns

/-! A rational triangle enlarging the zero-tag sheet with the existing height. -/
namespace EightScoreReturns
noncomputable section
open RefinedPerspectiveRank (rank)

private theorem pay {x y d e : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (he : 0 < e)
    (size : d/2 ≤ e) (grow : (22511/22500)*(x/d) ≤ y/e) :
    (5/2)*rank x d ≤ rank y e := by
  have bern := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 11/22500) 10000
  change 1+(10000:ℝ)*(11/22500) ≤ (1+11/22500)^10000 at bern
  rw [show (1:ℝ)+11/22500=22511/22500 by norm_num] at bern
  have bound : (5/2 : ℝ) ≤ (1/2)*(22511/22500)^10000 := by
    calc
      _ ≤ (1/2)*(1+(10000:ℝ)*(11/22500)) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left bern (by norm_num)
  have pos := div_nonneg hx hd.le
  have hp := pow_le_pow_left₀ (show 0 ≤ (22511/22500)*(x/d) by positivity) grow 10000
  rw [mul_pow] at hp
  unfold rank
  calc
    _ ≤ ((1/2)*(22511/22500)^10000)*(d*(x/d)^10000) :=
      mul_le_mul_of_nonneg_right bound (mul_nonneg hd.le (pow_nonneg pos _))
    _ = ((1/2)*d)*((22511/22500)^10000*(x/d)^10000) := mul_mul_mul_comm _ _ _ _
    _ ≤ _ := mul_le_mul (by linarith) hp
      (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg pos _)) he.le

/-- This single affine cut beats both middle scores when a zero-tag endpoint
has doubled its middle's first coordinate parameter. -/
theorem mixed_zero {ne ae nm am : ℝ}
    (he : 0 ≤ ne ∧ 0 ≤ ae ∧ ae ≤ 1/4)
    (hm : 0 ≤ nm ∧ nm ≤ 1/3 ∧ 0 ≤ am ∧ am+nm ≤ 1/2)
    (half : 2*am ≤ ae) (line : 509/1500-(19/50)*ae ≤ ne) :
    (5/2)*SevenScoreReturns.score nm am ≤ SevenScoreReturns.score ne ae := by
  obtain ⟨en,al,au⟩ := he
  obtain ⟨mn,mu,bl,bu⟩ := hm
  let dm : ℝ := 9/16-am
  let de : ℝ := 9/16-ae
  let em : ℝ := 1/50+(1/2-am-nm)
  have dp : 0 < dm := by dsimp [dm]; linarith
  have ep : 0 < em := by dsimp [em]; linarith
  have dq : 0 < de := by dsimp [de]; linarith
  have gap : (22511/22500)*(1/3:ℝ)*(9/16-ae) ≤
      (509/1500-(19/50)*ae)*(9/16-ae/2) := by
    nlinarith only [sq_nonneg (ae-26957/205200)]
  have first : (22511/22500)*(nm/dm) ≤ ne/de := by
    rw [← mul_div_assoc,div_le_div_iff₀ dp dq]
    dsimp [dm,de]
    calc
      _ ≤ (22511/22500)*(1/3:ℝ)*(9/16-ae) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := gap
      _ ≤ ne*(9/16-am) := mul_le_mul line (by linarith) (by linarith) en
  have compare : ((7/50)*nm)/em ≤ nm/dm := by
    rw [div_le_div_iff₀ ep dp]
    have fac : (7/50)*dm ≤ em := by dsimp [dm,em]; linarith
    nlinarith only [mul_le_mul_of_nonneg_right fac mn]
  apply le_trans _ (le_max_left _ _)
  unfold SevenScoreReturns.score
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 5/2)]
  apply max_le
  · exact pay mn dp dq (by change dm/2 ≤ de; dsimp [dm,de]; linarith) first
  · apply pay (show 0 ≤ (7/50)*nm by positivity) ep dq
        (by dsimp [em,de]; linarith)
    exact le_trans (mul_le_mul_of_nonneg_left compare (by norm_num)) first

/-- The smaller trapezoid was the first proposed cut. -/
theorem initial_region_le {a n : ℝ} (lo : 1/10 ≤ a)
    (line : 1/3-(8/25)*a ≤ n) : 509/1500-(19/50)*a ≤ n := by linarith

#print axioms mixed_zero
#print axioms initial_region_le
end
end EightScoreReturns
