import CriticalCutRank

/-! A finite perspective height accepts any positive midpoint-concave denominator,
including one which depends on both physical coordinates. -/
namespace ConcavePerspectiveRank
noncomputable section

def value (j : ℕ) (n d : ℝ) : ℝ := d*(n/d)^(j+1)

theorem value_eq (j : ℕ) {n d : ℝ} (hd : 0<d) :
    value j n d = n*(n/d)^j := by
  unfold value
  rw [pow_succ]
  field_simp [hd.ne']

theorem decreases (j : ℕ) {n d e : ℝ} (hn : 0≤n) (hd : 0<d) (de : d≤e) :
    value j n e ≤ value j n d := by
  rw [value_eq j (hd.trans_le de), value_eq j hd]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg hn (hd.le.trans de)) (div_le_div_of_nonneg_left hn hd de) j) hn

theorem midpoint (j : ℕ) {x z p q m : ℝ} (hx : 0≤x) (hz : 0≤z)
    (hp : 0<p) (hq : 0<q) (concave : (p+q)/2≤m) :
    2*value j ((x+z)/2) m ≤ value j x p + value j z q := by
  have base := CriticalCutRank.midpoint (j+1) (C:=0) (a := -p) (b := -q)
    hx hz (by linarith) (by linarith)
  simp only [CriticalCutRank.rank,zero_sub,neg_neg,
    show -((-p + -q)/2)=(p+q)/2 by ring] at base
  have growth := decreases j (n:=(x+z)/2) (by positivity) (by positivity : 0<(p+q)/2) concave
  unfold value at *
  linarith only [base,growth]

/-- Adding a common multiple of level to the denominator keeps every
untrimmed root comparison, for any endpoints and any original denominator. -/
theorem shear_identity (m e p q slope : ℝ) :
    e*(p+slope*m)-m*(q+slope*e)=e*p-m*q := by ring

theorem shear_preserves_order (m e p q slope : ℝ) :
    m*(q+slope*e)≤e*(p+slope*m) ↔ m*q≤e*p := by
  rw [← sub_nonneg, shear_identity, sub_nonneg]

#print axioms midpoint
#print axioms shear_preserves_order
end
end ConcavePerspectiveRank

