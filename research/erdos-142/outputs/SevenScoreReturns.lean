import RefinedPerspectiveRank

/-! Comparison of the two convex perspective scores on the four possible
types of mixed return row. The base domain is n,a ≥ 0, a+n ≤ 1/2. -/
namespace SevenScoreReturns
noncomputable section
open RefinedPerspectiveRank (rank)
set_option maxHeartbeats 950000

def score (n a : ℝ) :=
  max (rank n (9/16-a)) (rank ((7/50)*n) (1/50+(1/2-a-n)))

private theorem scale_bound : (5/2:ℝ) ≤ (8/225)*(22511/22500)^10000 := by
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 11/22500) 100
  change 1+(100:ℝ)*(11/22500) ≤ (1+11/22500)^100 at h
  rw [show 1+(100:ℝ)*(11/22500)=236/225 by norm_num,
      show (1:ℝ)+11/22500=22511/22500 by norm_num] at h
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 236/225) h 100
  rw [← pow_mul] at hp
  calc
    (5/2:ℝ) ≤ (8/225)*(236/225:ℝ)^100 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)

private theorem pay {x y d e : ℝ} (hx : 0 ≤ x)
    (hd : 0 < d) (he : 0 < e) (size : (8/225)*d ≤ e)
    (growth : (22511/22500)*(x/d) ≤ y/e) :
    (5/2)*rank x d ≤ rank y e := by
  have x0 := div_nonneg hx hd.le
  have h := pow_le_pow_left₀ (show 0 ≤ (22511/22500)*(x/d) by positivity) growth 10000
  rw [mul_pow] at h
  dsimp [rank]
  calc
    _ ≤ ((8/225)*(22511/22500)^10000)*(d*(x/d)^10000) :=
      mul_le_mul_of_nonneg_right scale_bound (mul_nonneg hd.le (pow_nonneg x0 _))
    _ = ((8/225)*d)*((22511/22500)^10000*(x/d)^10000) := mul_mul_mul_comm _ _ _ _
    _ ≤ _ := mul_le_mul size h (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg x0 _)) he.le

private theorem ratio {x y d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (h : (22511/22500)*x*e ≤ y*d) : (22511/22500)*(x/d) ≤ y/e := by
  rw [← mul_div_assoc,div_le_div_iff₀ hd he]
  exact h

private theorem first {e m ae am : ℝ} (hm : 0 ≤ m ∧ m ≤ 1/3)
    (ha : 0 ≤ am ∧ am+m ≤ 1/2) (hb : 0 ≤ ae ∧ ae ≤ 1/2)
    (br : (2*m ≤ e ∧ 2*am-ae ≤ 1/2+(e-2*m)) ∨ 2*m+1/6 ≤ e ∨
          (1/3-(7/25)*ae ≤ e ∧ 1/100 ≤ ae ∧ 2*am ≤ ae)) :
    (22511/22500)*(m/(9/16-am)) ≤ e/(9/16-ae) := by
  apply ratio (by linarith [ha.2,hm.1]) (by linarith [hb.2])
  rcases br with ⟨ad,co⟩ | lo | ⟨early,amin,half⟩
  · have h := RefinedPerspectiveRank.odd_upper_gap m e am ae hm.1 ha.2 ad co
    nlinarith [mul_nonneg hm.1 hb.1]
  · have h := RefinedPerspectiveRank.odd_lower_gap m e am ae hm.1 hb.1 ha.2 lo
    nlinarith [mul_nonneg hm.1 hb.1,hm.2]
  · calc
      _ ≤ (22511/22500)*(1/3)*(9/16-ae) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.2 (by norm_num)) (by linarith [hb.2])
      _ ≤ (1/3-(7/25)*ae)*(9/16-ae/2) := by nlinarith [sq_nonneg ae]
      _ ≤ _ := mul_le_mul early (by linarith) (by linarith [hb.2]) (by linarith [hb.2])

theorem mixed (ne ae nm am : ℝ)
    (he : 1/60000 ≤ ne ∧ ne ≤ 1/3 ∧ 0 ≤ ae ∧ ae+ne ≤ 1/2)
    (hm : 1/60000 ≤ nm ∧ nm ≤ 1/3 ∧ 0 ≤ am ∧ am+nm ≤ 1/2)
    (cases : (2*nm≤ne ∧ 2*am-ae≤1/2+(ne-2*nm)) ∨ 2*nm+1/6≤ne ∨
      (1/3-(7/25)*ae≤ne ∧ 1/100≤ae ∧ 2*am≤ae) ∨
      (1/2-ae-ne≤143/2000-ae/5 ∧ 1/2-ae-ne≤121/1000-2*ae/5 ∧
       2*am≤ae ∧ ae≤121/400)) :
    (5/2)*score nm am ≤ score ne ae := by
  rcases he with ⟨en,et,al,ec⟩
  rcases hm with ⟨mn,mt,bl,mc⟩
  let bm := 1/2-am-nm
  let be := 1/2-ae-ne
  have bm0 : 0 ≤ bm := by dsimp [bm]; linarith
  have be0 : 0 ≤ be := by dsimp [be]; linarith
  have m0 : 0 ≤ nm := by linarith
  have e0 : 0 ≤ ne := by linarith
  have dm : 0 < 9/16-am := by linarith
  have de : 0 < 9/16-ae := by linarith
  have em : 0 < 1/50+bm := by linarith
  have ee : 0 < 1/50+be := by linarith
  have sizes : (1/50+bm ≤ 9/16) ∧ (1/50+be ≤ 9/16) := by dsimp [bm,be]; constructor <;> linarith
  let R : ℝ := 22511/22500
  let oneM := nm/(9/16-am)
  let oneE := ne/(9/16-ae)
  let twoM := ((7/50)*nm)/(1/50+bm)
  let twoE := ((7/50)*ne)/(1/50+be)
  have firstBound (br) := @first ne nm ae am ⟨m0,mt⟩ ⟨bl,mc⟩ ⟨al,by linarith⟩ br
  have options : (R*oneM ≤ oneE ∨ R*oneM ≤ twoE) ∧ (R*twoM ≤ oneE ∨ R*twoM ≤ twoE) := by
    rcases cases with ⟨ad,co⟩ | lo | ⟨early,amin,half⟩ | ⟨edge1,edge2,half,limit⟩
    · refine ⟨Or.inl (firstBound (Or.inl ⟨ad,co⟩)),Or.inr ?_⟩
      apply ratio em ee
      have cover : be ≤ 2*bm := by dsimp [be,bm]; linarith
      have scale : (22511/22500)*(1/50+be) ≤ 2*(1/50+bm) := by
        have bound : bm ≤ 1/2 := by dsimp [bm]; linarith
        linarith
      nlinarith [mul_nonneg m0 (sub_nonneg.mpr scale),
                 mul_nonneg (sub_nonneg.mpr ad) em.le]
    · refine ⟨Or.inl (firstBound (Or.inr (Or.inl lo))),Or.inl ?_⟩
      apply ratio em de
      have four : 4*nm ≤ ne := by linarith
      nlinarith [mul_nonneg m0 al,mul_nonneg e0 bm0]
    · have f := firstBound (Or.inr (Or.inr ⟨early,amin,half⟩))
      refine ⟨Or.inl f,Or.inl (le_trans ?_ f)⟩
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      change ((7/50)*nm)/(1/50+bm) ≤ nm/(9/16-am)
      rw [div_le_div_iff₀ em dm]
      have small : am ≤ 25/216 := by linarith
      have cross : (7/50)*(9/16-am) ≤ 1/50+bm := by dsimp [bm]; linarith
      nlinarith [mul_nonneg m0 (sub_nonneg.mpr cross)]
    · have n1 : 1/2-ae-(143/2000-ae/5) ≤ ne := by linarith
      have n2 : 1/2-ae-(121/1000-2*ae/5) ≤ ne := by linarith
      have g1 : (22511/22500)*(1/3)*(1/50+(143/2000-ae/5)) ≤
          (7/50)*(1/2-ae-(143/2000-ae/5))*(9/16-ae/2) := by
        nlinarith [sq_nonneg (ae-141997/604800)]
      have g2 : (22511/22500)*(1/3)*(1/50+(121/1000-2*ae/5)) ≤
          (1/2-ae-(121/1000-2*ae/5))*(1/50+1/6-ae/2) := by
        nlinarith [sq_nonneg (ae-226937/810000)]
      have fac1 : 0 ≤ 9/16-ae/2 := by linarith
      have fac2 : 0 ≤ 1/50+1/6-ae/2 := by linarith
      have close : 1/50+1/6-ae/2 ≤ 1/50+bm := by dsimp [bm]; linarith
      have p1 := mul_le_mul n1 (show 9/16-ae/2 ≤ 9/16-am by linarith) fac1 e0
      have p2 := mul_le_mul n2 close fac2 e0
      have left1 := mul_nonneg (sub_nonneg.mpr mt) ee.le
      have be1 : be ≤ 143/2000-ae/5 := edge1
      have be2 : be ≤ 121/1000-2*ae/5 := edge2
      constructor <;> apply Or.inr
      · apply ratio dm ee
        nlinarith only [left1,g1,p1,be1]
      · apply ratio em ee
        nlinarith only [left1,g2,p2,be2]
  change (5/2)*max (rank nm (9/16-am)) (rank ((7/50)*nm) (1/50+bm)) ≤
    max (rank ne (9/16-ae)) (rank ((7/50)*ne) (1/50+be))
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤5/2)]
  apply max_le
  · rcases options.1 with h|h
    · exact le_max_of_le_left (pay m0 dm de (by linarith only [bl,ec,en]) h)
    · exact le_max_of_le_right (pay m0 dm ee (by linarith only [bl,be0]) h)
  · have hn : 0 ≤ (7/50)*nm := by positivity
    rcases options.2 with h|h
    · exact le_max_of_le_left (pay hn em de (by linarith only [sizes.1,ec,en]) h)
    · exact le_max_of_le_right (pay hn em ee (by linarith only [sizes.1,be0]) h)

#print axioms mixed
end
end SevenScoreReturns
