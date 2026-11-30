import BufferedSeamGeometry

namespace BufferedSeam
open RefinedRowGeometry (Pt ModRow lift)
open RefinedTileHeight (basePoint chord)
noncomputable section

def num (w : Pt) : ℝ := max 0 (w.2-den w/10)
def bump (w : Pt) : ℝ := SeamPerspectiveRank.rank 10000 (num w) (den w)
def scale : ℝ := (1/10)*(1/100:ℝ)^10000
def level (w : Pt) : ℝ := max (scale*HorizonGateFrame.level w) (bump w)

theorem scale_pos : 0<scale := by unfold scale; positivity
theorem scale_le : scale≤1 := by
  have h := pow_le_one₀ (by norm_num : 0≤(1/100:ℝ)) (by norm_num : (1/100:ℝ)≤1) (n:=10000)
  unfold scale
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤1/10)).trans (by norm_num)

theorem measurable_level : Measurable level := by
  unfold level
  apply Measurable.max
  · exact measurable_const.mul HorizonGateFrame.measurable_level
  · unfold bump num den SeamPerspectiveRank.rank
    fun_prop

theorem old_bounds {w : Pt} (h : Base w) :
    HorizonGateFrame.levelFloor≤HorizonGateFrame.level w ∧ HorizonGateFrame.level w≤1 := by
  have t : HorizonGateFrame.Tag w 0 0 := Or.inl ⟨rfl,rfl⟩
  have z := HorizonGateFrame.level_bounds (show HorizonGateFrame.Patch (lift w 0 0) from
    ⟨w,0,0,h,t,rfl⟩)
  rwa [HorizonGateFrame.base_lift h t] at z

theorem level_bounds {w : Pt} (h : Base w) :
    scale*HorizonGateFrame.levelFloor≤level w ∧ level w≤1 := by
  obtain ⟨a,b'⟩ := old_bounds h
  obtain ⟨dl,dh⟩ := den_bounds h
  obtain ⟨_,_,uy⟩ := HorizonGateFrame.base_box h
  have lo := le_max_left (0:ℝ) (w.2-den w/10)
  have small : num w≤den w := max_le (by linarith) (by linarith)
  have z := (SeamPerspectiveRank.bounds 10000 (by norm_num : (0:ℝ)≤0) lo
    (by norm_num : (0:ℝ)<31/100) dl dh small (by norm_num)).2
  exact ⟨(mul_le_mul_of_nonneg_left a scale_pos.le).trans (le_max_left _ _),
    max_le ((mul_le_mul_of_nonneg_left b' scale_pos.le).trans (by simpa using scale_le)) z⟩

private theorem power : 2*(65/100:ℝ) ≤ (31/100)*rho^10000 := by
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ)≤9/10000) 10000
  change 1+(10000:ℝ)*(9/10000)≤(1+9/10000)^10000 at h
  rw [show (1:ℝ)+9/10000=rho by norm_num [rho,HorizonGateFrame.rho]] at h
  linarith only [h]

private theorem bump_mixed {m z : Pt} (hm : Base m) (hz : Base z)
    (alt : 2*m.2≤z.2 ∨ ((1+z.1)/2≤m.1 ∧ m.2≤2*b-1-z.1 ∧ Gate z)) :
    2*bump m≤bump z := by
  obtain ⟨ml,mh⟩ := den_bounds hm
  obtain ⟨el,_⟩ := den_bounds hz
  apply SeamPerspectiveRank.amplify 10000 (r:=rho) (by norm_num [rho,HorizonGateFrame.rho])
    (le_max_left _ _) (by norm_num : (0:ℝ)<31/100) ml el mh _ power
  by_cases a : den m/10<m.2
  · have ratio : rho*m.2*den z ≤ z.2*den m := by
      rcases alt with v|⟨far,upper,gate⟩
      · exact vertical_active hm hz v a
      · exact SeamPerspectiveRank.gated_margin (by norm_num [rho,HorizonGateFrame.rho])
          (HorizonGateFrame.base_unit hz).2.2.1.le (by linarith only [el]) upper
          (show (1+z.1)/2-19/100 ≤ den m by unfold den; linarith only [far])
          (gate_wide hz gate).le
    have extra := mul_nonneg (show 0≤den m by linarith) (show 0≤den z by linarith)
    have mx := mul_le_mul_of_nonneg_right (le_max_right 0 (z.2-den z/10))
      (show 0≤den m by linarith)
    unfold num
    rw [max_eq_right (sub_nonneg.mpr a.le)]
    dsimp [rho,HorizonGateFrame.rho] at *
    nlinarith only [ratio,extra,mx]
  · unfold num
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt a)),mul_zero,zero_mul]
    exact mul_nonneg (le_max_left _ _) (by linarith)

theorem band_pays {w : Pt} (h : Band w) : 2*scale≤bump w := by
  obtain ⟨base,_,_,_,gain⟩ := band_facts h
  have dl := (den_bounds base).1
  have dp : 0<den w := by linarith
  have low : 1/100 ≤ num w / den w := by
    apply (le_div_iff₀ dp).mpr
    have mx := le_max_right 0 (w.2-den w/10)
    change _≤max 0 _
    linarith only [gain,mx]
  have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/100) low 10000
  have a := mul_le_mul_of_nonneg_left pow dp.le
  have b' := mul_le_mul_of_nonneg_right dl (pow_nonneg (by norm_num : (0:ℝ)≤1/100) 10000)
  unfold scale bump SeamPerspectiveRank.rank
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)*(1/10)≤31/100)
    (pow_nonneg (by norm_num : (0:ℝ)≤1/100) 10000)).trans (b'.trans a)

theorem mixed_gain {p q z : Pt} (hp : Old p) (hq : Patch q) (hz : Patch z)
    (r : ModRow p q z) : 2*level (basePoint q)≤level (basePoint z) := by
  have zu := patch_unit hz
  obtain ⟨m,k,l,hm,tm,rfl⟩ := hq
  obtain ⟨e,i,j,he,te,rfl⟩ := hz
  obtain ⟨h,v,hh,hv,rx,ry⟩ := HorizonGateFrame.carries (HorizonGateFrame.old_unit hp) zu hm r
  rw [base_lift hm tm,base_lift he te]
  have boost := bump_mixed hm he (returns hp hm he te hh hv rx ry)
  have first : 2*(scale*HorizonGateFrame.level m)≤level e := by
    by_cases et : HorizonGateFrame.Tag e i j
    · have zero : HorizonGateFrame.Tag m 0 0 := Or.inl ⟨rfl,rfl⟩
      have g := HorizonGateFrame.mixed_gain hp
        (show HorizonGateFrame.Patch (lift m 0 0) from ⟨m,0,0,hm,zero,rfl⟩)
        (show HorizonGateFrame.Patch (lift e i j) from ⟨e,i,j,he,et,rfl⟩)
        (show ModRow p (lift m 0 0) (lift e i j) from
          ⟨h,v,by norm_num [lift] at rx ⊢; linarith only [rx],
            by norm_num [lift] at ry ⊢; linarith only [ry]⟩)
      rw [HorizonGateFrame.base_lift hm zero,HorizonGateFrame.base_lift he et] at g
      have gg := mul_le_mul_of_nonneg_left g scale_pos.le
      exact (show 2*(scale*HorizonGateFrame.level m)≤scale*HorizonGateFrame.level e by
        linarith only [gg]).trans (le_max_left _ _)
    · have hb : Band e := by
        rcases te with u|u|⟨i,j,g|g⟩
        · exact (et (Or.inl u)).elim
        · exact (et (Or.inr (Or.inl u))).elim
        · exact (et (Or.inr (Or.inr ⟨i,j,g⟩))).elim
        · exact g
      have a := mul_le_mul_of_nonneg_left (old_bounds hm).2 scale_pos.le
      exact (show 2*(scale*HorizonGateFrame.level m)≤2*scale by linarith only [a]).trans
        ((band_pays hb).trans (le_max_right _ _))
  rcases le_total (scale*HorizonGateFrame.level m) (bump m) with t|t
  · simpa only [level,max_eq_right t] using boost.trans (le_max_right (scale*HorizonGateFrame.level e) _)
  · simpa only [level,max_eq_left t] using first

#print axioms band_pays
#print axioms mixed_gain

theorem all_new {x y z : Pt} (hx : Patch x) (hy : Patch y) (hz : Patch z)
    (r : ModRow x y z) :
    (basePoint x).1+(basePoint z).1=2*(basePoint y).1 ∧
    (basePoint x).2+(basePoint z).2=2*(basePoint y).2 ∧
    2*level (basePoint y)≤level (basePoint x)+level (basePoint z) ∧
    chord x z=chord (basePoint x) (basePoint z)/4 := by
  obtain ⟨xx,yy,ch⟩ := all_new_coords hx hy hz r
  refine ⟨xx,yy,?_,ch⟩
  let u := basePoint x
  let v := basePoint y
  let w := basePoint z
  change u.1+w.1=2*v.1 at xx
  change u.2+w.2=2*v.2 at yy
  change 2*level v≤level u+level w
  have hu := patch_base hx
  have hw := patch_base hz
  have du : 0<den u := lt_of_lt_of_le (by norm_num) (den_bounds hu).1
  have dw : 0<den w := lt_of_lt_of_le (by norm_num) (den_bounds hw).1
  have dd : den u+den w=2*den v := by unfold den; linarith only [xx]
  have dv : 0<den v := by linarith
  have old := SeamPerspectiveRank.midpoint 10000
    (HorizonGateFrame.base_unit hu).2.2.1.le (HorizonGateFrame.base_unit hw).2.2.1.le
    (show 0<HorizonGateFrame.den u by have := (HorizonGateFrame.den_bounds hu).1; linarith)
    (show 0<HorizonGateFrame.den w by have := (HorizonGateFrame.den_bounds hw).1; linarith)
    yy (show HorizonGateFrame.den u+HorizonGateFrame.den w=2*HorizonGateFrame.den v by
      dsimp [HorizonGateFrame.den,HorizonSeamFrame.den]; linarith only [xx])
  change 2*HorizonGateFrame.level v≤HorizonGateFrame.level u+HorizonGateFrame.level w at old
  have nrow : 2*num v≤num u+num w := by
    unfold num
    rcases le_total 0 (v.2-den v/10) with h|h
    · rw [max_eq_right h]
      linarith only [le_max_right 0 (u.2-den u/10),le_max_right 0 (w.2-den w/10),yy,dd]
    · rw [max_eq_left h]
      linarith only [le_max_left 0 (u.2-den u/10),le_max_left 0 (w.2-den w/10)]
  have hi := SeamPerspectiveRank.midpoint 10000 (le_max_left 0 (u.2-den u/10))
    (le_max_left 0 (w.2-den w/10)) du dw
    (show num u+num w=2*((num u+num w)/2) by ring) dd
  have ratio := div_le_div_of_nonneg_right (show num v≤(num u+num w)/2 by linarith only [nrow]) dv.le
  have mono := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (le_max_left 0 (v.2-den v/10)) dv.le) ratio 10000) dv.le
  change bump v ≤ SeamPerspectiveRank.rank 10000 ((num u+num w)/2) (den v) at mono
  change 2*_≤bump u+bump w at hi
  rcases le_total (scale*HorizonGateFrame.level v) (bump v) with h|h
  · change 2*max _ _≤_
    rw [max_eq_right h]
    exact ((mul_le_mul_of_nonneg_left mono (by norm_num : (0:ℝ)≤2)).trans hi).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  · change 2*max _ _≤_
    rw [max_eq_left h]
    have bound := mul_le_mul_of_nonneg_left old scale_pos.le
    rw [mul_add,mul_left_comm] at bound
    exact bound.trans (add_le_add (le_max_left _ _) (le_max_left _ _))

#print axioms all_new
end
end BufferedSeam
