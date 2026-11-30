import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

/-! A bounded convex level for four sheets with different mixed-row inequalities. -/
namespace FourthHingeScore
noncomputable section

def multiplier (δ : ℝ) (k : ℕ) : ℝ := 6/δ^k
def score (δ : ℝ) (k : ℕ) (v b : ℝ) : ℝ :=
  (v+multiplier δ k*b^k)/(1+multiplier δ k)

theorem exponent_exists {δ : ℝ} (hd : 0<δ) : ∃ k : ℕ, 3≤(1+δ)^k := by
  obtain ⟨k,h⟩:=pow_unbounded_of_one_lt (3:ℝ) (by linarith : 1<1+δ)
  exact ⟨k,h.le⟩

theorem bounds {δ η v b : ℝ} (k : ℕ) (hd : 0<δ) (low : η≤v) (high : v≤1)
    (b0 : 0≤b) (b1 : b≤1) : η/(1+multiplier δ k)≤score δ k v b ∧ score δ k v b≤1 := by
  have mp : 0<multiplier δ k := by unfold multiplier; positivity
  have den : 0<1+multiplier δ k := by linarith
  unfold score
  constructor
  · apply (div_le_div_iff_of_pos_right den).2
    linarith only [low,mul_nonneg mp.le (pow_nonneg b0 k)]
  · apply (div_le_one den).2
    linarith only [high,mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=k) b0 b1) mp.le]

theorem mixed {δ v z b c : ℝ} {k : ℕ} (hd : 0<δ) (amp : 3≤(1+δ)^k)
    (vz : 0≤z) (v1 : v≤1) (bn : 0≤b) (b1 : b≤1) (cn : 0≤c)
    (step : (2*v≤z ∧ b=0) ∨ b+δ≤c) :
    2*score δ k v b ≤ score δ k z c := by
  have mp : 0<multiplier δ k := by unfold multiplier; positivity
  have den : 0<1+multiplier δ k := by linarith
  have k0 : k≠0 := by rintro rfl; norm_num at amp
  unfold score
  rw [←mul_div_assoc]
  apply (div_le_div_iff_of_pos_right den).2
  rcases step with ⟨vs,rfl⟩ | gain
  · simp only [zero_pow k0,mul_zero,add_zero]
    linarith only [vs,mul_nonneg mp.le (pow_nonneg cn k)]
  · have grow : (1+δ)*b≤c := by nlinarith only [gain,mul_nonneg hd.le (sub_nonneg.mpr b1)]
    have p := pow_le_pow_left₀ (mul_nonneg (by linarith : 0≤1+δ) bn) grow k
    rw [mul_pow] at p
    have triple : 3*b^k ≤ c^k := (mul_le_mul_of_nonneg_right amp (pow_nonneg bn k)).trans p
    have minpow : δ^k≤c^k := pow_le_pow_left₀ hd.le (by linarith) k
    have paid : multiplier δ k * δ^k = 6 := div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')
    have h1:=mul_le_mul_of_nonneg_left triple mp.le
    have h2:=mul_le_mul_of_nonneg_left minpow mp.le
    nlinarith only [h1,h2,paid,vz,v1]

theorem midpoint {δ x y z a b c : ℝ} (k : ℕ) (hd : 0<δ) (vy : 2*y≤x+z)
    (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c) (byc : 2*b≤a+c) :
    2*score δ k y b ≤ score δ k x a+score δ k z c := by
  have mp : 0<multiplier δ k := by unfold multiplier; positivity
  have den : 0<1+multiplier δ k := by linarith
  have avg:=pow_le_pow_left₀ b0 (show b≤(a+c)/2 by linarith) k
  have j:=(convexOn_pow k (𝕜:=ℝ)).2 a0 c0 (show 0≤(1/2:ℝ) by norm_num)
    (show 0≤(1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at j
  rw [show (1/2:ℝ)*a+1/2*c=(a+c)/2 by ring] at j
  have q : 2*b^k≤a^k+c^k := by linarith only [avg,j]
  unfold score
  rw [←mul_div_assoc,←add_div]
  apply (div_le_div_iff_of_pos_right den).2
  nlinarith only [vy,mul_le_mul_of_nonneg_left q mp.le]

#print axioms exponent_exists
#print axioms bounds
#print axioms mixed
#print axioms midpoint
end
end FourthHingeScore

