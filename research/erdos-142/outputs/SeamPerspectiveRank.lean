import CriticalCutRank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! A measurable powered perspective for planar patches. The denominator has
positive bounds on the patch. The two margin lemmas use only affine bounds,
so they also allow a nonlinear choice of the occupied endpoint region. -/
namespace SeamPerspectiveRank
noncomputable section

def rank (k : ℕ) (y den : ℝ) : ℝ := den*(y/den)^k

theorem measurable_rank {α : Type*} [MeasurableSpace α] (k : ℕ) {y d : α → ℝ}
    (hy : Measurable y) (hd : Measurable d) : Measurable (fun p => rank k (y p) (d p)) := by
  unfold rank
  fun_prop

theorem midpoint (k : ℕ) {u v w a b c : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (ha : 0<a) (hc : 0<c) (rowY : u+w=2*v) (rowD : a+c=2*b) :
    2*rank k v b ≤ rank k u a+rank k w c := by
  have h := PerspectiveMidpoint.convex_perspective (fun t : ℝ => t^k) (convexOn_pow k)
    u w a c hu hw ha hc
  change (a+c)*((u+w)/(a+c))^k ≤ a*(u/a)^k+c*(w/c)^k at h
  rw [rowY,rowD,show (2*v)/(2*b)=v/b by rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]] at h
  simpa only [rank,mul_assoc] using h

theorem denominator_antitone (k : ℕ) {u a b : ℝ} (hu : 0 ≤ u) (ha : 0<a) (ab : a ≤ b) :
    rank (k+1) u b ≤ rank (k+1) u a := by
  have rep (d : ℝ) (hd : 0<d) : rank (k+1) u d = u*(u/d)^k := by
    unfold rank
    rw [pow_succ]
    field_simp [ne_of_gt hd]
  rw [rep _ (ha.trans_le ab),rep _ ha]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hu (ha.trans_le ab).le)
    (div_le_div_of_nonneg_left hu ha ab) k) hu

theorem concave_midpoint (k : ℕ) {u v w a b c : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (ha : 0<a) (hc : 0<c) (rowY : u+w=2*v) (rowD : a+c ≤ 2*b) :
    2*rank (k+1) v b ≤ rank (k+1) u a+rank (k+1) w c := by
  have below : (a+c)/2 ≤ b := by linarith
  have r := denominator_antitone k (show 0 ≤ v by linarith) (show 0<(a+c)/2 by linarith) below
  have h := midpoint (k+1) hu hw ha hc rowY (show a+c=2*((a+c)/2) by ring)
  linarith only [r,h]

theorem clipped_denominator {a b c H : ℝ} (row : a+c=2*b) :
    min H a + min H c ≤ 2*min H b := by
  rcases le_total H b with h|h
  · rw [min_eq_left h]
    linarith only [min_le_left H a,min_le_left H c]
  · rw [min_eq_right h]
    linarith only [row,min_le_right H a,min_le_right H c]

theorem bounds (k : ℕ) {η y lo hi d : ℝ} (hη : 0 ≤ η) (hy : η ≤ y)
    (pos : 0<lo) (low : lo ≤ d) (high : d ≤ hi) (smallY : y ≤ d) (smallD : hi ≤ 1) :
    lo*(η/hi)^k ≤ rank k y d ∧ rank k y d ≤ 1 := by
  have dp := pos.trans_le low
  have hp := dp.trans_le high
  have ratio := div_le_div₀ (hη.trans hy) hy dp high
  have powSmall := pow_le_one₀ (div_nonneg (hη.trans hy) dp.le) ((div_le_one dp).2 smallY) (n:=k)
  exact ⟨mul_le_mul low (pow_le_pow_left₀ (div_nonneg hη hp.le) ratio k)
        (pow_nonneg (div_nonneg hη hp.le) k) dp.le,
    (mul_le_mul_of_nonneg_left powSmall dp.le).trans (by simpa using high.trans smallD)⟩

theorem amplify (k : ℕ) {r m e dm de lo hi : ℝ}
    (hr : 0 ≤ r) (hm : 0 ≤ m) (loPos : 0<lo) (d₁ : lo ≤ dm) (d₂ : lo ≤ de)
    (d₃ : dm ≤ hi) (margin : r*m*de ≤ e*dm) (power : 2*hi ≤ lo*r^k) :
    2*rank k m dm ≤ rank k e de := by
  have mp := loPos.trans_le d₁
  have ep := loPos.trans_le d₂
  have ratio : r*(m/dm) ≤ e/de := by
    rw [← mul_div_assoc, div_le_div_iff₀ mp ep]
    exact margin
  have raised := pow_le_pow_left₀ (mul_nonneg hr (div_nonneg hm mp.le)) ratio k
  rw [mul_pow] at raised
  have d := mul_le_mul_of_nonneg_right d₂ (pow_nonneg hr k)
  have coef : 2*dm ≤ de*r^k := by linarith only [d,power,d₃]
  unfold rank
  calc
    2 * (dm*(m/dm)^k) = (2*dm)*(m/dm)^k := by ring
    _ ≤ (de*r^k)*(m/dm)^k := mul_le_mul_of_nonneg_right coef (pow_nonneg (div_nonneg hm mp.le) _)
    _ = de*(r^k*(m/dm)^k) := by ring
    _ ≤ de*(e/de)^k := mul_le_mul_of_nonneg_left raised ep.le

theorem choose_power {r lo hi : ℝ} (hr : 1<r) (hlo : 0<lo) :
    ∃ k : ℕ, 2*hi ≤ lo*r^k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*hi/lo) hr
  have h := (div_lt_iff₀ hlo).mp hk
  exact ⟨k,by linarith only [h,mul_comm lo (r^k)]⟩

theorem vertical_margin {r m e dm de : ℝ} (hm : 0 ≤ m)
    (ed : 0 ≤ dm) (step : 2*m ≤ e) (spread : r*de ≤ 2*dm) :
    r*m*de ≤ e*dm := by
  nlinarith only [mul_le_mul_of_nonneg_left spread hm,mul_le_mul_of_nonneg_right step ed]

theorem gated_margin {r m e dm de bound near : ℝ} (hr : 0 ≤ r)
    (he : 0 ≤ e) (hd : 0 ≤ de) (upper : m ≤ bound) (den : near ≤ dm)
    (gate : r*bound*de ≤ e*near) : r*m*de ≤ e*dm := by
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper hr) hd).trans
    (gate.trans (mul_le_mul_of_nonneg_left den he))

theorem affine_gate {m e xe xm b : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e)
    (xlo : 1/2 ≤ xe) (xhi : xe ≤ 3/5) (far : (1+xe)/2 ≤ xm)
    (upper : m ≤ 2*b-1-xe) (gate : (67/100)*(2*b-1-xe) ≤ e) :
    (201/200)*m*(xe-1/5) ≤ e*(xm-1/5) := by
  have line : (201/200)*(xe-1/5) ≤ (67/100)*((1+xe)/2-1/5) := by linarith
  have low : 0 ≤ (1+xe)/2-1/5 := by linarith
  have high : (67/100)*m ≤ e := by linarith only [gate,upper]
  nlinarith only [mul_le_mul_of_nonneg_right line hm,mul_le_mul_of_nonneg_right high low,
    mul_le_mul_of_nonneg_left far he]

theorem explicit_power : 2*(149/250:ℝ) ≤ (3/10)*(201/200)^300 := by
  have block : (21/20:ℝ) ≤ (201/200)^10 := by norm_num
  have lifted := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 21/20) block 30
  calc
    _ ≤ (3/10:ℝ)*(21/20)^30 := by norm_num
    _ ≤ (3/10:ℝ)*((201/200)^10)^30 := mul_le_mul_of_nonneg_left lifted (by norm_num)
    _ = _ := by rw [←pow_mul]

#print axioms midpoint
#print axioms concave_midpoint
#print axioms clipped_denominator
#print axioms bounds
#print axioms amplify
#print axioms gated_margin
#print axioms affine_gate
#print axioms explicit_power
end
end SeamPerspectiveRank
