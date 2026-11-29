import Mathlib.Tactic

/-! The quantitative rank and midpoint convexity used in the capped EHPS
planar extension. All coordinates, heights, and modular carries are real or
integer as specified; the geometric region and transfer theorem are separate. -/

namespace WidePerspectiveRank

noncomputable def rank (n d : ℝ) : ℝ := d * (n/d)^10000

/-- An odd endpoint contributes one half to its ordinary level. The old
point necessarily has integer carry one, and its cap forces n_e > 2 n_m. -/
theorem odd_return (e m p : ℝ) (t : ℤ)
    (he : 0 ≤ e ∧ e ≤ 1/3) (hm : 0 ≤ m ∧ m ≤ 1/3)
    (hp : 2/3 < p ∧ p < 5/4)
    (carry : p = 5/4 - 1 + m - e/2 + t) :
    t = 1 ∧ 2*m < e := by
  have lo : (0 : ℝ) < t := by linarith [hp.1,hm.2,he.1]
  have hi : (t : ℝ) < 2 := by linarith [hp.2,hm.1,he.2]
  have lo' : (0 : ℤ) < t := by exact_mod_cast lo
  have hi' : t < (2 : ℤ) := by exact_mod_cast hi
  have ht : t=1 := by omega
  rw [ht] at carry
  norm_num at carry
  exact ⟨ht, by linarith [hp.2]⟩

/-- In the 00 branch neither the level nor x-coordinate wraps. Since a
point of the old low polygon has x>1/2, its reflected endpoint forces a_m<a_e/2. -/
theorem zero_return (e m ae am p x : ℝ) (s t : ℤ)
    (he : 0 ≤ e ∧ e ≤ 1/3) (hm : 0 ≤ m ∧ m ≤ 1/3)
    (hae : 1/100 ≤ ae ∧ ae ≤ 1/2) (ham : 0 ≤ am ∧ am ≤ 1/2)
    (hp : 2/3 < p ∧ p < 5/4) (hx : 0 ≤ x ∧ x ≤ 1)
    (low : p < 7/6 → 1/2 < x)
    (level : p = 5/4 - 1/2 + m - e/2 + s)
    (coord : x = (1-am) - (1-ae)/2 + t) :
    s=0 ∧ t=0 ∧ 2*am < ae := by
  have sl : (-1 : ℝ)<s := by linarith [hp.1,hm.2,he.1]
  have sh : (s : ℝ)<1 := by linarith [hp.2,hm.1,he.2]
  have tl : (-1 : ℝ)<t := by linarith [hx.1,ham.1,hae.2]
  have th : (t : ℝ)<1 := by linarith [hx.2,ham.2,hae.1]
  have sl' : (-1 : ℤ)<s := by exact_mod_cast sl
  have sh' : s<(1 : ℤ) := by exact_mod_cast sh
  have tl' : (-1 : ℤ)<t := by exact_mod_cast tl
  have th' : t<(1 : ℤ) := by exact_mod_cast th
  have hs : s=0 := by omega
  have ht : t=0 := by omega
  rw [hs] at level
  rw [ht] at coord
  norm_num at level coord
  exact ⟨hs,ht,by linarith [low (by linarith [hm.2,he.1])]⟩

/-- The binomial lower bound is established with Bernoulli's inequality
at exponent 2000. This avoids expanding a ten-thousandth power. -/
private theorem scale_bound : (3:ℝ) ≤ (11/21)*(4001/4000)^10000 := by
  have hb := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/4000) 2000
  have h : (3/2:ℝ) ≤ (4001/4000)^2000 := by
    change 1+(2000:ℝ)*(1/4000) ≤ (1+1/4000)^2000 at hb
    rw [show 1+(2000:ℝ)*(1/4000)=3/2 by norm_num,
        show (1:ℝ)+1/4000=4001/4000 by norm_num] at hb
    exact hb
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/2) h 5
  rw [← pow_mul] at hp
  calc
    3 ≤ (11/21)*(3/2:ℝ)^5 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)

/-- The odd return and the triangular 00 patch each force a factor of
at least three in the perspective rank of the endpoint. -/
theorem return_rank (e m ae am : ℝ)
    (hm : 0 ≤ m ∧ m ≤ 1/3)
    (hae : 0 ≤ ae ∧ ae ≤ 1/2) (ham : 0 ≤ am ∧ am ≤ 1/2)
    (branch : 2*m ≤ e ∨
        (1/3 - (3/20)*ae ≤ e ∧ 1/100 ≤ ae ∧ 2*am ≤ ae)) :
    3*rank m (21/20-am) ≤ rank e (21/20-ae) := by
  let de : ℝ := 21/20-ae
  let dm : ℝ := 21/20-am
  have de0 : 0<de := by dsimp [de]; linarith [hae.2]
  have dm0 : 0<dm := by dsimp [dm]; linarith [ham.2]
  have small : (11/21)*dm ≤ de := by dsimp [dm,de]; linarith [ham.1,hae.2]
  have prod : (4001/4000)*m*de ≤ e*dm := by
    rcases branch with odd | ⟨early,amin,half⟩
    · have h : (4001/4000)*de ≤ 2*dm := by dsimp [dm,de]; linarith [hae.1,ham.2]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hm.1,
                 mul_nonneg (sub_nonneg.mpr odd) dm0.le]
    · have base : 0 ≤ 1/3-(3/20)*ae := by linarith [hae.2]
      have step : (4001/4000)*(1/3)*de ≤ (1/3-(3/20)*ae)*(21/20-ae/2) := by
        dsimp [de]
        nlinarith [sq_nonneg ae]
      calc
        (4001/4000)*m*de ≤ (4001/4000)*(1/3)*de := by gcongr; exact hm.2
        _ ≤ _ := step
        _ ≤ e*dm := by
          apply mul_le_mul early _ (by linarith [hae.2]) (by linarith)
          dsimp [dm]; linarith
  have ratios : (4001/4000)*(m/dm) ≤ e/de := by
    rw [← mul_div_assoc, div_le_div_iff₀ dm0 de0]
    linarith
  have hm0 := hm.1
  have powbound := pow_le_pow_left₀ (show 0 ≤ (4001/4000)*(m/dm) by positivity) ratios 10000
  rw [mul_pow] at powbound
  change 3*(dm*(m/dm)^10000) ≤ de*(e/de)^10000
  calc
    _ ≤ ((11/21)*(4001/4000)^10000)*(dm*(m/dm)^10000) :=
          mul_le_mul_of_nonneg_right scale_bound (mul_nonneg dm0.le (pow_nonneg (div_nonneg hm.1 dm0.le) _))
    _ = ((11/21)*dm)*((4001/4000)^10000*(m/dm)^10000) := mul_mul_mul_comm _ _ _ _
    _ ≤ de*(e/de)^10000 := mul_le_mul small powbound (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (div_nonneg hm.1 dm0.le) _)) de0.le

theorem rank_floor (m am : ℝ) (hm : 1/60000 ≤ m)
    (ha : 0 ≤ am ∧ am ≤ 1/2) :
    (11/20)*(1/63000 : ℝ)^10000 ≤ rank m (21/20-am) := by
  have hd : 0 < 21/20-am := by linarith [ha.2]
  have h : 1/63000 ≤ m/(21/20-am) := by
    apply (le_div_iff₀ hd).2
    linarith [ha.1]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/63000) h 10000
  exact mul_le_mul (by linarith [ha.2]) hp (pow_nonneg (by norm_num) _) hd.le

#print axioms odd_return
#print axioms zero_return
#print axioms return_rank
#print axioms rank_floor

end WidePerspectiveRank
