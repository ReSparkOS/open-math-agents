import CriticalCutRank

/-! Uniform bounds for a perspective height with its pole between the
horizontal extent of the strip and its maximum coordinate sum. -/
namespace InteriorPoleRank
open CriticalCutRank

theorem box_bounds (k : ℕ) {C q η n a : ℝ} (hq : q<C) (hC : 0<C)
    (hp : 0≤η) (hn : η≤n) (hN : n≤1) (ha : 0≤a) (hA : a≤q) :
    (C-q)*(η/C)^k ≤ rank k C n a ∧ rank k C n a ≤ C*(1/(C-q))^k := by
  have hd : 0<C-a := by linarith
  have den : C-a≤C := by linarith
  have low : η/C≤n/(C-a) := div_le_div₀ (hp.trans hn) hn hd den
  have hi : n/(C-a)≤1/(C-q) := div_le_div₀ (by norm_num) hN (sub_pos.mpr hq) (by linarith)
  constructor
  · exact mul_le_mul (by linarith : C-q≤C-a)
      (pow_le_pow_left₀ (div_nonneg hp hC.le) low k) (by positivity) hd.le
  · exact mul_le_mul den (pow_le_pow_left₀ (div_nonneg (hp.trans hn) hd.le) hi k)
      (pow_nonneg (div_nonneg (hp.trans hn) hd.le) _) hC.le

theorem physical_roof {C L t m e a b : ℝ} (hc : C≤L) (ha : a≤b/2)
    (hm : m+a≤L) (ht : 0≤t) (hb : b<C) (hpp : 0<C-b/2)
    (patch : (1+t)*(L-b/2)*(C-b) ≤ e*(C-b/2)) :
    (1+t)*m*(C-b) ≤ e*(C-a) := by
  have mid : m*(C-b/2) ≤ (L-b/2)*(C-a) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) hpp.le,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)]
  have dm : 0≤C-a := by linarith
  have pos : 0≤(1+t)*(C-b) := mul_nonneg (by linarith) (sub_nonneg.mpr hb.le)
  apply (mul_le_mul_iff_left₀ hpp).mp
  nlinarith only [mul_le_mul_of_nonneg_left mid pos, mul_le_mul_of_nonneg_right patch dm]

#print axioms box_bounds
#print axioms physical_roof
end InteriorPoleRank

