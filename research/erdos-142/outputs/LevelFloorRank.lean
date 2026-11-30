import CappedPerspectiveRank

/-! An additional convex perspective with affine denominator b+γ*n. -/
namespace LevelFloorRank
noncomputable section

def floorRank (k : ℕ) (b γ n : ℝ) : ℝ :=
  CriticalCutRank.rank k b n (-γ*n)

def rank (k : ℕ) (C cap b γ n a : ℝ) : ℝ :=
  max (CappedPerspectiveRank.rank k C cap n a) (floorRank k b γ n)

theorem midpoint (k : ℕ) {C cap b γ x z a d : ℝ}
    (hx : 0≤x) (hz : 0≤z) (ha : a<C) (hd : d<C) (hc : cap<C)
    (hb : 0<b) (hγ : 0≤γ) :
    2*rank k C cap b γ ((x+z)/2) ((a+d)/2) ≤
      rank k C cap b γ x a + rank k C cap b γ z d := by
  have h₁ := CappedPerspectiveRank.midpoint k hx hz ha hd hc
  have h₂ := CriticalCutRank.midpoint k hx hz
    (show -γ*x<b by nlinarith only [mul_nonneg hγ hx,hb])
    (show -γ*z<b by nlinarith only [mul_nonneg hγ hz,hb])
  rw [show (-γ*x+-γ*z)/2 = -γ*((x+z)/2) by ring] at h₂
  change 2*floorRank k b γ ((x+z)/2) ≤ floorRank k b γ x + floorRank k b γ z at h₂
  unfold rank
  rcases le_total (CappedPerspectiveRank.rank k C cap ((x+z)/2) ((a+d)/2))
    (floorRank k b γ ((x+z)/2)) with lo | hi
  · rw [max_eq_right lo]
    exact h₂.trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  · rw [max_eq_left hi]
    exact h₁.trans (add_le_add (le_max_left _ _) (le_max_left _ _))

theorem level_doubling {b γ m e ε : ℝ} (hm : 0≤m) (hb : 0≤b)
    (advance : 2*m≤e) (small : ε*(b+γ*e)≤b) :
    (1+ε)*m*(b+γ*e) ≤ e*(b+γ*m) := by
  nlinarith only [mul_le_mul_of_nonneg_left small hm,
    mul_nonneg hb (sub_nonneg.mpr advance)]

end
#print axioms midpoint
#print axioms level_doubling
end LevelFloorRank
