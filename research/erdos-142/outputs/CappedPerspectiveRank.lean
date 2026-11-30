import CriticalCutRank

/-! Upper-return preservation and convexity for a perspective with a capped pole. -/
namespace CappedPerspectiveRank
noncomputable section

def denominator (C cap a : ℝ) : ℝ := C-max a cap

def rank (k : ℕ) (C cap n a : ℝ) : ℝ :=
  max (CriticalCutRank.rank k C n a) (CriticalCutRank.rank k C n cap)

theorem root {C cap ne nm ae am : ℝ}
    (mpos : 0 ≤ nm) (capok : cap ≤ C) (advance : nm ≤ ne)
    (old : nm*(C-ae) ≤ ne*(C-am)) :
    nm*denominator C cap ae ≤ ne*denominator C cap am := by
  unfold denominator
  rcases le_total am cap with below | above
  · rw [max_eq_right below]
    exact (mul_le_mul_of_nonneg_left (by linarith [le_max_right ae cap] :
      C-max ae cap ≤ C-cap) mpos).trans (mul_le_mul_of_nonneg_right advance (sub_nonneg.mpr capok))
  · rw [max_eq_left above]
    exact (mul_le_mul_of_nonneg_left (by linarith [le_max_left ae cap] :
      C-max ae cap ≤ C-ae) mpos).trans old

theorem midpoint (k : ℕ) {C cap x z a b : ℝ} (hx : 0≤x) (hz : 0≤z)
    (ha : a<C) (hb : b<C) (hc : cap<C) :
    2*rank k C cap ((x+z)/2) ((a+b)/2) ≤ rank k C cap x a + rank k C cap z b := by
  have h₁ := CriticalCutRank.midpoint k hx hz ha hb
  have h₂ := CriticalCutRank.midpoint k hx hz hc hc
  rw [show (cap+cap)/2=cap by ring] at h₂
  unfold rank
  rcases le_total (CriticalCutRank.rank k C ((x+z)/2) ((a+b)/2))
    (CriticalCutRank.rank k C ((x+z)/2) cap) with left | right
  · rw [max_eq_right left]
    exact h₂.trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  · rw [max_eq_left right]
    exact h₁.trans (add_le_add (le_max_left _ _) (le_max_left _ _))

/-- For positive exponent the perspective decreases with its denominator. -/
theorem denominator_formula (j : ℕ) {C cap n a : ℝ}
    (hn : 0≤n) (ha : a<C) (hc : cap<C) :
    rank (j+1) C cap n a =
    denominator C cap a * (n/denominator C cap a)^(j+1) := by
  have perspective (b : ℝ) (hb : b<C) :
      CriticalCutRank.rank (j+1) C n b = n*(n/(C-b))^j := by
    unfold CriticalCutRank.rank
    rw [pow_succ]
    field_simp [ne_of_gt (sub_pos.mpr hb)]
  have mono {p q : ℝ} (pq : p≤q) (hq : q<C) :
      CriticalCutRank.rank (j+1) C n p ≤ CriticalCutRank.rank (j+1) C n q := by
    rw [perspective p (pq.trans_lt hq),perspective q hq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg hn (sub_nonneg.mpr (pq.trans hq.le)))
      (div_le_div_of_nonneg_left hn (sub_pos.mpr hq) (by linarith)) j) hn
  unfold rank denominator
  rcases le_total a cap with below | above
  · rw [max_eq_right below,max_eq_right (mono below hc)]; rfl
  · rw [max_eq_left above,max_eq_left (mono above ha)]; rfl

end
#print axioms root
#print axioms midpoint
#print axioms denominator_formula
end CappedPerspectiveRank
