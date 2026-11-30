import PerspectiveMidpoint

/-! The single perspective on the critical strip. The margin, upper and lower
bounds, and exponent choice work for arbitrarily small fixed positive trims. -/
namespace CriticalCutRank
noncomputable section

def rank (k : ℕ) (C n a : ℝ) : ℝ := (C-a) * (n/(C-a))^k

theorem midpoint (k : ℕ) {C x z a b : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (ha : a < C) (hb : b < C) :
    2 * rank k C ((x+z)/2) ((a+b)/2) ≤ rank k C x a + rank k C z b := by
  have hd := add_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hj := PerspectiveMidpoint.convex_perspective (fun s : ℝ => s^k)
    (convexOn_pow k) x z (C-a) (C-b) hx hz (sub_pos.mpr ha) (sub_pos.mpr hb)
  have den : C-(a+b)/2 = ((C-a)+(C-b))/2 := by ring
  unfold rank
  rw [den, show ((x+z)/2)/(((C-a)+(C-b))/2)=(x+z)/((C-a)+(C-b)) by field_simp]
  rwa [← mul_assoc, show 2*(((C-a)+(C-b))/2)=(C-a)+(C-b) by ring]

theorem interval_bounds (k : ℕ) {L C η n a : ℝ} (hL : L<C) (hC : 0<C)
    (heta : 0 ≤ η) (hn : η ≤ n) (ha : 0 ≤ a) (hs : a+n ≤ L) :
    (C-L)*(η/C)^k ≤ rank k C n a ∧ rank k C n a ≤ C := by
  have hd : 0 < C-a := by linarith
  have hden : C-a ≤ C := by linarith
  have ratio : η/C ≤ n/(C-a) := div_le_div₀ (heta.trans hn) hn hd hden
  have ratio1 : n/(C-a) ≤ 1 := (div_le_one hd).2 (by linarith)
  have pos : 0 ≤ n/(C-a) := div_nonneg (heta.trans hn) hd.le
  constructor
  · apply mul_le_mul (by linarith : C-L≤C-a) (pow_le_pow_left₀ (div_nonneg heta hC.le) ratio k)
      (pow_nonneg (div_nonneg heta hC.le) _) hd.le
  · exact (mul_le_mul_of_nonneg_left (pow_le_one₀ pos ratio1) hd.le).trans (by simpa using hden)

theorem odd_margin {L C t m e am ae : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hL : L ≤ C) (hs : am+m ≤ L) (ha : 0 ≤ ae)
    (small : t*C ≤ C-L) (advance : 2*m ≤ e)
    (cover : 2*am-ae ≤ L+(e-2*m)) :
    (1+t)*m*(C-ae) ≤ e*(C-am) := by
  have gap : m*(C-L) ≤ e*(C-am)-m*(C-ae) := by
    nlinarith [mul_nonneg hm (sub_nonneg.mpr cover),
      mul_nonneg (sub_nonneg.mpr advance) (show 0 ≤ C-am-m by linarith)]
  have h : t*(C-ae) ≤ C-L := by nlinarith [mul_nonneg ht ha]
  nlinarith [mul_le_mul_of_nonneg_left h hm]

theorem zero_margin {C t h m e am ae : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e)
    (hden : 0 ≤ C-ae) (hm : m ≤ h) (half : 2*am ≤ ae)
    (patch : (1+t)*h*(C-ae) ≤ e*(C-ae/2)) :
    (1+t)*m*(C-ae) ≤ e*(C-am) := by
  calc
    _ ≤ (1+t)*h*(C-ae) := by gcongr
    _ ≤ e*(C-ae/2) := patch
    _ ≤ e*(C-am) := mul_le_mul_of_nonneg_left (by linarith) he

theorem amplification {k : ℕ} {L C t m e am ae : ℝ}
    (hL : L<C) (hC : 0<C) (ht : 0≤t) (hm : 0≤m)
    (ham : 0≤am ∧ am≤L) (hae : ae≤L)
    (scale : (5/2:ℝ) ≤ ((C-L)/C)*(1+t)^k)
    (margin : (1+t)*m*(C-ae) ≤ e*(C-am)) :
    (5/2)*rank k C m am ≤ rank k C e ae := by
  have d : 0<C-am := by linarith [ham.2]
  have d' : 0<C-ae := by linarith
  have q : (1+t)*(m/(C-am)) ≤ e/(C-ae) := by
    rw [← mul_div_assoc, div_le_div_iff₀ d d']; exact margin
  have qq := pow_le_pow_left₀ (mul_nonneg (by linarith) (div_nonneg hm d.le)) q k
  rw [mul_pow] at qq
  have lower : (C-L)/C*(C-am) ≤ C-ae := by
    have h := mul_le_mul_of_nonneg_left (show C-am ≤ C by linarith [ham.1])
      (div_nonneg (sub_nonneg.mpr hL.le) hC.le)
    rw [div_mul_cancel₀ _ hC.ne'] at h
    linarith
  unfold rank
  calc
    _ ≤ (((C-L)/C)*(1+t)^k)*((C-am)*(m/(C-am))^k) :=
      mul_le_mul_of_nonneg_right scale (mul_nonneg d.le (pow_nonneg (div_nonneg hm d.le) k))
    _ = (((C-L)/C)*(C-am))*((1+t)^k*(m/(C-am))^k) := by ring
    _ ≤ _ := mul_le_mul lower qq (mul_nonneg (pow_nonneg (by linarith) k)
      (pow_nonneg (div_nonneg hm d.le) k)) d'.le

theorem choose_power {L C t : ℝ} (hL : L<C) (hC : 0<C) (ht : 0<t) :
    ∃ k : ℕ, (5/2:ℝ) ≤ ((C-L)/C)*(1+t)^k := by
  have hp := div_pos (sub_pos.mpr hL) hC
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((5/2)/((C-L)/C)) (by linarith : 1<1+t)
  exact ⟨k, by have s := (div_lt_iff₀ hp).mp hk; linarith⟩

end
#print axioms midpoint
#print axioms interval_bounds
#print axioms odd_margin
#print axioms zero_margin
#print axioms amplification
#print axioms choose_power
end CriticalCutRank
