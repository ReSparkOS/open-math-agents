import BufferedPoleUnion
import HorizonGateReturn

namespace SeamPoleFamily
open RefinedRowGeometry (Pt)
noncomputable section

abbrev Base := HorizonGateFrame.Base
abbrev b := HorizonGateFrame.b
def rho : ℝ := 100001/100000
def K : ℕ := 1000000
def eps : ℝ := 1/1000000000
abbrev Pole := ℚ × ℚ
def Valid (t : Pole) : Prop :=
  (17/100:ℚ)≤t.1 ∧ t.1≤1/4 ∧ 0≤t.2 ∧
  (100001/100000:ℚ)*(62995820000019/76000000000000-t.1-t.2*(1/2-t.1))≤2*(1/2-t.1)
instance (t : Pole) : Decidable (Valid t) := by unfold Valid; infer_instance
def den (t : Pole) (w : Pt) : ℝ := w.1-t.1
def num (t : Pole) (w : Pt) : ℝ := max 0 (w.2-t.2*den t w)
def bump (t : Pole) (w : Pt) := SeamPerspectiveRank.rank K (num t w) (den t w)
def curved (t : Pole) (w : Pt) : Prop :=
  rho*(2*b-1-w.1)*den t w ≤ w.2*((1+w.1)/2-t.1)
def admits (t : Pole) (w : Pt) : Prop := curved t w ∧ (t.2:ℝ)*den t w+eps≤w.2
def gate (ts : List Pole) (w : Pt) : Prop := 2*b-1≤w.1 ∨ ∃ t∈ts, admits t w
def Step (G : Pt → Prop) (m z : Pt) : Prop :=
  2*m.2≤z.2 ∨ ((1+z.1)/2≤m.1 ∧ m.2≤2*b-1-z.1 ∧ G z)

theorem real_valid {t : Pole} (h : Valid t) :
    (17/100:ℝ)≤t.1 ∧ (t.1:ℝ)≤1/4 ∧ (0:ℝ)≤t.2 ∧
    rho*(b-t.1-t.2*(1/2-t.1))≤2*(1/2-(t.1:ℝ)) := by
  obtain ⟨a,b',c,d⟩ := h
  have castLe {x y : ℚ} (h : x≤y) : (x:ℝ)≤(y:ℝ) := by exact_mod_cast h
  refine ⟨by simpa using castLe a,by simpa using castLe b',by simpa using castLe c,?_⟩
  dsimp [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]
  simpa using castLe d

theorem den_bounds {t : Pole} {w : Pt} (ht : Valid t) (hw : Base w) :
    1/4≤den t w ∧ den t w≤1 := by
  obtain ⟨a,c,_⟩ := real_valid ht
  obtain ⟨x,X⟩ := (HorizonGateFrame.base_box hw).1
  have X' := (HorizonGateFrame.base_unit hw).2.1
  unfold den
  constructor <;> linarith only [x,X',a,c]

theorem bump_le {t : Pole} {w : Pt} (ht : Valid t) (hw : Base w) : bump t w≤1 := by
  obtain ⟨dl,dh⟩ := den_bounds ht hw
  have un := (real_valid ht).2.2.1
  have y := (HorizonGateFrame.base_box hw).2.2
  have cut := mul_nonneg un (show 0≤den t w by linarith)
  exact (SeamPerspectiveRank.bounds K (by norm_num : (0:ℝ)≤0) (le_max_left _ _)
    (by norm_num : (0:ℝ)<1/4) dl dh (max_le (by linarith) (by linarith)) (by norm_num)).2

theorem measurable_bump (t : Pole) : Measurable (bump t) := by
  unfold bump num den SeamPerspectiveRank.rank
  fun_prop

theorem bump_mid {t : Pole} {u v w : Pt} (ht : Valid t) (hu : Base u) (hw : Base w)
    (xx : u.1+w.1=2*v.1) (yy : u.2+w.2=2*v.2) :
    2*bump t v≤bump t u+bump t w := by
  have du : 0<den t u := lt_of_lt_of_le (by norm_num) (den_bounds ht hu).1
  have dw : 0<den t w := lt_of_lt_of_le (by norm_num) (den_bounds ht hw).1
  have dd : den t u+den t w=2*den t v := by unfold den; linarith only [xx]
  have dv : 0<den t v := by linarith
  have nrow : 2*num t v≤num t u+num t w := by
    unfold num
    rcases le_total 0 (v.2-t.2*den t v) with h|h
    · rw [max_eq_right h]
      nlinarith only [le_max_right 0 (u.2-t.2*den t u),le_max_right 0 (w.2-t.2*den t w),
        yy,congrArg (fun d : ℝ => (t.2:ℝ)*d) dd]
    · rw [max_eq_left h]
      linarith only [le_max_left 0 (u.2-t.2*den t u),le_max_left 0 (w.2-t.2*den t w)]
  have hi := SeamPerspectiveRank.midpoint K (le_max_left 0 (u.2-t.2*den t u))
    (le_max_left 0 (w.2-t.2*den t w)) du dw
    (show num t u+num t w=2*((num t u+num t w)/2) by ring) dd
  have ratio := div_le_div_of_nonneg_right (show num t v≤(num t u+num t w)/2 by linarith only [nrow]) dv.le
  have mono := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (le_max_left 0 (v.2-t.2*den t v)) dv.le) ratio K) dv.le
  exact (mul_le_mul_of_nonneg_left mono (by norm_num : (0:ℝ)≤2)).trans hi

private theorem power : 2*(1:ℝ)≤(1/4)*rho^K := by
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ)≤1/100000) K
  change 1+(K:ℝ)*(1/100000)≤(1+1/100000)^K at h
  rw [show (1:ℝ)+1/100000=rho by norm_num [rho]] at h
  have k : (K:ℝ)=1000000 := by norm_num [K]
  rw [k] at h
  linarith only [h]

theorem bump_step {t : Pole} (ht : Valid t) {m z : Pt} (hm : Base m) (hz : Base z)
    (step : Step (curved t) m z) : 2*bump t m≤bump t z := by
  obtain ⟨ml,mh⟩ := den_bounds ht hm
  obtain ⟨el,_⟩ := den_bounds ht hz
  obtain ⟨_,pole,un,budget⟩ := real_valid ht
  apply SeamPerspectiveRank.amplify K (r:=rho) (by norm_num [rho]) (le_max_left _ _)
    (by norm_num : (0:ℝ)<1/4) ml el mh _ power
  by_cases a : t.2*den t m<m.2
  · have ratio : rho*m.2*den t z≤z.2*den t m := by
      rcases step with v|⟨far,upper,g⟩
      · apply BufferedPoleUnion.active_vertical (by norm_num [rho]) (by linarith only [pole])
          (HorizonGateFrame.base_box hm).1.1.le (HorizonGateFrame.base_unit hm).2.2.1.le
          un (by linarith only [hz.2.1]) v a.le budget
      · exact SeamPerspectiveRank.gated_margin (by norm_num [rho])
          (HorizonGateFrame.base_unit hz).2.2.1.le (by linarith only [el]) upper
          (show (1+z.1)/2-t.1≤den t m by unfold den; linarith only [far]) g
    have extra := mul_nonneg un (mul_nonneg (show 0≤den t m by linarith) (show 0≤den t z by linarith))
    have mx := mul_le_mul_of_nonneg_right (le_max_right 0 (z.2-t.2*den t z))
      (show 0≤den t m by linarith)
    unfold num
    rw [max_eq_right (sub_nonneg.mpr a.le)]
    dsimp [rho] at *
    nlinarith only [ratio,extra,mx]
  · unfold num
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt a)),mul_zero,zero_mul]
    exact mul_nonneg (le_max_left _ _) (by linarith)

def scale : ℝ := (1/8)*eps^K
theorem scale_pos : 0<scale := by unfold scale eps; positivity
theorem scale_le : scale≤1 := by
  have h := pow_le_one₀ (by norm_num [eps] : 0≤eps) (by norm_num [eps] : eps≤1) (n:=K)
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤1/8)).trans (by norm_num)
theorem pays {t : Pole} {w : Pt} (ht : Valid t) (hw : Base w) (g : admits t w) :
    2*scale≤bump t w := by
  obtain ⟨dl,dh⟩ := den_bounds ht hw
  have dp : 0<den t w := by linarith
  have ep : 0≤eps := by norm_num [eps]
  have low : eps≤num t w/den t w := by
    apply (le_div_iff₀ dp).mpr
    have h := mul_le_mul_of_nonneg_left dh ep
    exact (show eps*den t w≤w.2-t.2*den t w by linarith only [h,g.2]).trans (le_max_right _ _)
  have pow := pow_le_pow_left₀ ep low K
  unfold scale bump SeamPerspectiveRank.rank
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)*(1/8)≤1/4) (pow_nonneg ep K)).trans
    ((mul_le_mul_of_nonneg_right dl (pow_nonneg ep K)).trans (mul_le_mul_of_nonneg_left pow dp.le))

#print axioms bump_mid
#print axioms bump_step
#print axioms pays
end
end SeamPoleFamily
