import Mathlib.Tactic

/-! The mixed-return rank for the capped planar construction with C=9/16,
slope 7/25 and exponent 10000. The three alternatives in the main theorem
are geometric hypotheses on a single row. -/
namespace RefinedPerspectiveRank

noncomputable def rank (n d : ℝ) : ℝ := d*(n/d)^10000

/-- For an upper old point, the two coordinate constraints cover the possible
loss from the larger endpoint x-coordinate. -/
theorem odd_upper_gap (m e am ae : ℝ) (hm : 0 ≤ m)
    (simplex : am + m ≤ 1/2) (advance : 2*m ≤ e)
    (cover : 2*am-ae ≤ 1/2+(e-2*m)) :
    m*(9/16 - 1/2) ≤ e*(9/16-am)-m*(9/16-ae) := by
  nlinarith [mul_nonneg hm (sub_nonneg.mpr cover),
    mul_nonneg (sub_nonneg.mpr advance) (show 0 ≤ 9/16-am-m by linarith)]

/-- For a low old point the advance 1/6 leaves an absolute lower bound,
even at the vertex of the resulting quadratic in the middle level. -/
theorem odd_lower_gap (m e am ae : ℝ) (hm : 0 ≤ m) (hae : 0 ≤ ae)
    (simplex : am + m ≤ 1/2) (advance : 2*m + 1/6 ≤ e) :
    23/18432 ≤ e*(9/16-am)-m*(9/16-ae) := by
  have q : 2*m^2-(13/48)*m+1/96 ≤ e*(9/16-am)-m*(9/16-ae) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr advance) (show 0 ≤ 9/16-am by linarith),
      mul_nonneg (show 0 ≤ 2*m+1/6 by linarith) (show 0 ≤ 1/2-m-am by linarith),
      mul_nonneg hm hae]
  nlinarith [sq_nonneg (m-13/192)]

private theorem scale_bound : (3:ℝ) ≤ (1/9)*(22511/22500)^10000 := by
  have hb := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 11/22500) 1000
  change 1+(1000:ℝ)*(11/22500) ≤ (1+11/22500)^1000 at hb
  rw [show 1+(1000:ℝ)*(11/22500)=67/45 by norm_num,
      show (1:ℝ)+11/22500=22511/22500 by norm_num] at hb
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤67/45) hb 10
  rw [← pow_mul] at hp
  calc
    3 ≤ (1/9)*(67/45:ℝ)^10 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)

/-- Both odd tags and the sloped 00 patch force the endpoint rank to be
at least three times the middle rank. -/
theorem mixed_rank (e m ae am : ℝ)
    (hm : 0 ≤ m ∧ m ≤ 1/3) (ham : 0 ≤ am ∧ am+m ≤ 1/2)
    (hae : 0 ≤ ae ∧ ae ≤ 1/2)
    (branch : (2*m ≤ e ∧ 2*am-ae ≤ 1/2+(e-2*m)) ∨
      2*m+1/6 ≤ e ∨
      (1/3-(7/25)*ae ≤ e ∧ 1/100 ≤ ae ∧ 2*am ≤ ae)) :
    3*rank m (9/16-am) ≤ rank e (9/16-ae) := by
  let de : ℝ := 9/16-ae
  let dm : ℝ := 9/16-am
  have de0 : 0<de := by dsimp [de]; linarith [hae.2]
  have dm0 : 0<dm := by dsimp [dm]; linarith [ham.2,hm.1]
  have small : (1/9)*dm ≤ de := by dsimp [dm,de]; linarith [ham.1,hae.2]
  have prod : (22511/22500)*m*de ≤ e*dm := by
    rcases branch with ⟨advance,cover⟩ | lower | ⟨early,amin,half⟩
    · have h := odd_upper_gap m e am ae hm.1 ham.2 advance cover
      dsimp [dm,de]
      nlinarith [mul_nonneg hm.1 hae.1]
    · have h := odd_lower_gap m e am ae hm.1 hae.1 ham.2 lower
      dsimp [dm,de]
      nlinarith [mul_nonneg hm.1 hae.1,hm.2]
    · have base : 0 ≤ 1/3-(7/25)*ae := by linarith [hae.2]
      have step : (22511/22500)*(1/3)*de ≤ (1/3-(7/25)*ae)*(9/16-ae/2) := by
        dsimp [de]
        nlinarith [sq_nonneg ae]
      calc
        (22511/22500)*m*de ≤ (22511/22500)*(1/3)*de := by gcongr; exact hm.2
        _ ≤ _ := step
        _ ≤ e*dm := by
          apply mul_le_mul early _ (by linarith [hae.2]) (by linarith)
          dsimp [dm]; linarith
  have ratios : (22511/22500)*(m/dm) ≤ e/de := by
    rw [← mul_div_assoc, div_le_div_iff₀ dm0 de0]
    linarith
  have hm0 := hm.1
  have pb := pow_le_pow_left₀ (show 0 ≤ (22511/22500)*(m/dm) by positivity) ratios 10000
  rw [mul_pow] at pb
  change 3*(dm*(m/dm)^10000) ≤ de*(e/de)^10000
  calc
    _ ≤ ((1/9)*(22511/22500)^10000)*(dm*(m/dm)^10000) :=
      mul_le_mul_of_nonneg_right scale_bound (mul_nonneg dm0.le (pow_nonneg (div_nonneg hm.1 dm0.le) _))
    _ = ((1/9)*dm)*((22511/22500)^10000*(m/dm)^10000) := mul_mul_mul_comm _ _ _ _
    _ ≤ de*(e/de)^10000 := mul_le_mul small pb (mul_nonneg (pow_nonneg (by norm_num) _)
      (pow_nonneg (div_nonneg hm.1 dm0.le) _)) de0.le

theorem rank_floor (m am : ℝ) (hm : 1/60000 ≤ m) (ha : 0 ≤ am ∧ am ≤ 1/2) :
    (1/16)*(1/33750 : ℝ)^10000 ≤ rank m (9/16-am) := by
  have hd : 0 < 9/16-am := by linarith [ha.2]
  have h : 1/33750 ≤ m/(9/16-am) := by
    apply (le_div_iff₀ hd).2
    linarith [ha.1]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/33750) h 10000
  exact mul_le_mul (by linarith [ha.2]) hp (pow_nonneg (by norm_num) _) hd.le

#print axioms odd_upper_gap
#print axioms odd_lower_gap
#print axioms mixed_rank
#print axioms rank_floor

end RefinedPerspectiveRank
