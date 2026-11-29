import Mathlib.Tactic

/-! The quantitative rank and midpoint convexity used in the capped EHPS
planar extension. All coordinates, heights, and modular carries are real or
integer as specified; the geometric region and transfer theorem are separate. -/

namespace PerspectiveRank

noncomputable def rank (n d : ℝ) : ℝ := d * (n/d)^48

/-- An odd endpoint contributes one half to its ordinary level. The old
point necessarily has integer carry one, and its cap forces n_e > 2 n_m. -/
theorem odd_return (e m p : ℝ) (t : ℤ)
    (he : 0 ≤ e ∧ e ≤ 1/60) (hm : 0 ≤ m ∧ m ≤ 1/60)
    (hp : 2/3 < p ∧ p < 169/120)
    (carry : p = 169/120 - 1 + m - e/2 + t) :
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
    (he : 0 ≤ e ∧ e ≤ 1/60) (hm : 0 ≤ m ∧ m ≤ 1/60)
    (hae : 0 ≤ ae ∧ ae ≤ 11/60) (ham : 0 ≤ am ∧ am ≤ 11/60)
    (hp : 2/3 < p ∧ p < 169/120) (hx : 0 ≤ x ∧ x ≤ 1)
    (low : p < 7/6 → 1/2 < x)
    (level : p = 169/120 - 1/2 + m - e/2 + s)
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

/-- The rank has a 5/2 multiplicative margin on all the mixed return rows.
The first disjunct is the odd branch. The second is the 00 patch. -/
theorem return_rank (e m ae am : ℝ)
    (hm : 0 ≤ m ∧ m ≤ 1/60)
    (hae : 0 ≤ ae ∧ ae ≤ 11/60) (ham : 0 ≤ am ∧ am ≤ 11/60)
    (branch : 2*m ≤ e ∨ (1/64 ≤ e ∧ 1/12 ≤ ae ∧ 2*am ≤ ae)) :
    (5/2)*rank m (1/2-am) ≤ rank e (1/2-ae) := by
  let de : ℝ := 1/2-ae
  let dm : ℝ := 1/2-am
  have de0 : 0<de := by dsimp [de]; linarith [hae.2]
  have dm0 : 0<dm := by dsimp [dm]; linarith [ham.2]
  have small : (19/30)*dm ≤ de := by dsimp [dm,de]; linarith [ham.1,hae.2]
  have prod : (33/32)*m*de ≤ e*dm := by
    rcases branch with odd | ⟨early,amin,half⟩
    · have h : (33/32)*de ≤ 2*dm := by dsimp [dm,de]; linarith [hae.1,ham.2]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hm.1,
                 mul_nonneg (sub_nonneg.mpr odd) dm0.le]
    · have r : (15/16)*m ≤ e := by linarith [hm.2]
      have h : (33/32)*de ≤ (15/16)*dm := by dsimp [dm,de]; linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hm.1,
                 mul_nonneg (sub_nonneg.mpr r) dm0.le]
  have ratios : (33/32)*(m/dm) ≤ e/de := by
    rw [← mul_div_assoc, div_le_div_iff₀ dm0 de0]
    linarith
  have hm0 := hm.1
  have powbound := pow_le_pow_left₀ (show 0 ≤ (33/32)*(m/dm) by positivity) ratios 48
  rw [mul_pow] at powbound
  have scalar : (5/2 : ℝ) ≤ (19/30)*(33/32)^48 := by norm_num
  change (5/2)*(dm*(m/dm)^48) ≤ de*(e/de)^48
  calc
    _ ≤ ((19/30)*(33/32)^48)*(dm*(m/dm)^48) :=
          mul_le_mul_of_nonneg_right scalar (by positivity)
    _ = ((19/30)*dm)*((33/32)^48*(m/dm)^48) := by ring
    _ ≤ de*(e/de)^48 := mul_le_mul small powbound (by positivity) de0.le

/-- Uniform positivity after trimming the base. This permits one fixed finite
rescaling of the rank on all mixed inequalities. -/
theorem rank_floor (m am : ℝ) (hm : 1/60000 ≤ m)
    (ha : 0 ≤ am ∧ am ≤ 11/60) :
    (19/60)*(1/30000 : ℝ)^48 ≤ rank m (1/2-am) := by
  have hd : 0 < 1/2-am := by linarith [ha.2]
  have h : 1/30000 ≤ m/(1/2-am) := by
    apply (le_div_iff₀ hd).2
    linarith [ha.1]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/30000) h 48
  exact mul_le_mul (by linarith [ha.2]) hp (by norm_num) hd.le

#print axioms odd_return
#print axioms zero_return
#print axioms return_rank
#print axioms rank_floor

end PerspectiveRank
