import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Finite, conditional audit. The kernel moment inequality is an explicit
hypothesis. No assertion about its tensorization or about constructing the
CRT set is assumed by the scalar optimization theorem. -/

namespace CubicSiftTailAudit
noncomputable section
set_option maxHeartbeats 1000000

abbrev a : ℝ := 1 / 512
abbrev δ : ℝ := a / 2048

private theorem lower_log {x : ℝ} (hx : 0 < x) : 1-x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith

theorem level_margin : a < Real.log ((1-1/2^10)*(1+1/2^7)) := by
  apply lt_of_lt_of_le _ (lower_log (by norm_num))
  norm_num [a]

theorem crt_size {m : ℕ} {Q : ℝ} (hQ : (11:ℝ)^(m^3) ≤ Q) :
    Real.exp ((m:ℝ)^3) ≤ Q := by
  have hbase : Real.exp 1 ≤ 11 := by
    have h := lower_log (by norm_num : (0:ℝ)<2)
    have hh : Real.log ((2:ℝ)^2) = 2*Real.log 2 := by rw [Real.log_pow]; norm_num
    norm_num at h hh
    have h4 : (1:ℝ) ≤ Real.log 4 := by linarith
    calc
      _ ≤ Real.exp (Real.log 4) := Real.exp_le_exp.mpr h4
      _ ≤ 11 := by rw [Real.exp_log (by norm_num : (0:ℝ)<4)]; norm_num
  have heq : ((m:ℝ)^3) = ((m^3:ℕ):ℝ)*1 := by push_cast; ring
  rw [heq, Real.exp_nat_mul]
  exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hbase _) hQ

private theorem ordered_kernel {m k l : ℝ} (hm : 2^30 ≤ m)
    (hk : Real.log 2 ≤ k) (hkl : k ≤ l) (hs : Real.sqrt (k*l) ≤ δ*m^2) :
    ∃ w v : ℝ, 0 < w ∧ w ≤ 1/4 ∧ 0 < v ∧ v ≤ 1/4 ∧
    -(w*v)*a*m^2 + 16*m^3*(w*v)^2 + 8*w^2*k + 8*v^2*l ≤ -32*Real.log 2 := by
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk0 : 0 < k := hlog.trans_le hk
  have hl0 := hk0.trans_le hkl
  let L := Real.sqrt (k*l)
  have hL : 0 < L := Real.sqrt_pos.2 (mul_pos hk0 hl0)
  have hLsq : L^2 = k*l := Real.sq_sqrt (by positivity)
  let z := min (a/(64*m)) (k/(32*L))
  have hz : 0 < z := lt_min (by positivity) (by positivity)
  have hz₁ : z*(64*m) ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hz₂ : z*(32*L) ≤ k := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let x := z*l/L
  let y := z*k/L
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hxy : y ≤ x := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkl hz.le) hL.le
  have hxcap : x ≤ 1/32 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<32)).2
    dsimp [x]
    have hlift := mul_le_mul_of_nonneg_right hz₂ hl0.le
    apply le_of_mul_le_mul_right (a := L^2) ?_ (by positivity)
    field_simp [ne_of_gt hL]
    nlinarith [hLsq, hlift]
  let w := Real.sqrt x
  let v := Real.sqrt y
  have hw : 0 < w := Real.sqrt_pos.2 hx
  have hv : 0 < v := Real.sqrt_pos.2 hy
  have hw2 : w^2 = x := Real.sq_sqrt hx.le
  have hv2 : v^2 = y := Real.sq_sqrt hy.le
  have hp : x*y=z^2 := by
    dsimp [x,y]; field_simp [ne_of_gt hL]; nlinarith [hLsq]
  have hprod : w*v=z := by
    have h : (w*v)^2 = z^2 := by rw [mul_pow,hw2,hv2,hp]
    nlinarith [mul_pos hw hv, sq_nonneg (w*v-z)]
  have h₁ : x*k=z*L := by dsimp [x]; field_simp [ne_of_gt hL]; nlinarith [hLsq]
  have h₂ : y*l=z*L := by dsimp [y]; field_simp [ne_of_gt hL]; nlinarith [hLsq]
  have hvar : 16*m^3*z^2 ≤ (a/4)*z*m^2 := by
    dsimp [a] at hz₁ ⊢
    linarith only [mul_le_mul_of_nonneg_right hz₁ (show 0 ≤ z*m^2 by positivity)]
  have hentr : 16*z*L ≤ a/128*z*m^2 := by
    change L ≤ δ*m^2 at hs
    dsimp [δ,a] at hs ⊢
    linarith only [mul_le_mul_of_nonneg_left hs hz.le]
  have hlog' : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hfloor : Real.log 2/(32*δ) ≤ z*m^2 := by
    rcases le_total (a/(64*m)) (k/(32*L)) with h | h
    · change _ ≤ min _ _ * _
      rw [min_eq_left h]
      have hval : a/(64*m)*m^2 = a*m/64 := by field_simp
      rw [hval]
      norm_num [a,δ] at hm ⊢
      linarith
    · change _ ≤ min _ _ * _
      rw [min_eq_right h]
      have hh := mul_le_mul_of_nonneg_left hs (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      apply le_of_mul_le_mul_right (a := 32*L) ?_ (by positivity)
      field_simp [ne_of_gt hL]
      norm_num [a,δ] at hh ⊢
      linarith only [hh, mul_le_mul_of_nonneg_right hk (sq_nonneg m)]
  refine ⟨w,v,hw,by nlinarith only [hw2,hxcap,sq_nonneg (w-1/4)],
    hv,by nlinarith only [hv2,hxy,hxcap,sq_nonneg (v-1/4)],?_⟩
  rw [hprod,hw2,hv2]
  norm_num [a,δ] at hvar hentr hfloor ⊢
  ring_nf at hfloor
  linarith only [h₁,h₂,hvar,hentr,hfloor,hlog.le]

theorem skew_parameters {m k l : ℝ} (hm : 2^30 ≤ m)
    (hk : Real.log 2 ≤ k) (hl : Real.log 2 ≤ l) (hs : Real.sqrt (k*l) ≤ δ*m^2) :
    ∃ w v : ℝ, 0 < w ∧ w ≤ 1/4 ∧ 0 < v ∧ v ≤ 1/4 ∧
    -(w*v)*a*m^2 + 16*m^3*(w*v)^2 + 8*w^2*k + 8*v^2*l ≤ -32*Real.log 2 := by
  rcases le_total k l with h | h
  · exact ordered_kernel hm hk h hs
  · rw [mul_comm k l] at hs
    obtain ⟨w,v,hw,hW,hv,hV,hb⟩ := ordered_kernel hm hl h hs
    exact ⟨v,w,hv,hV,hw,hW,by rw [mul_comm v w]; linarith⟩

/-- The assumed moment estimate on a finite independent endpoint-pair law.
`off` denotes successful outcomes outside the diagonal. -/
theorem mgf_implies_quartic {ι : Type*} [Fintype ι]
    (mass score : ι → ℝ) (off : ι → Bool) (m k l Q success : ℝ)
    (hm : 2^30 ≤ m) (hk : Real.log 2 ≤ k) (hl : Real.log 2 ≤ l)
    (hQ : Real.exp (m^3) ≤ Q) (hpos : ∀ i, 0 ≤ mass i)
    (hoff : ∀ i, off i = true → a*m^2 ≤ score i)
    (hdiag : success ≤ (∑ i, if off i then mass i else 0) + Real.exp (min k l)/Q)
    (hsucc : 1-1/2^12 ≤ success)
    (mgf : ∀ w v : ℝ, 0 < w → w ≤ 1/4 → 0 < v → v ≤ 1/4 →
      ∑ i, mass i * Real.exp ((w*v)*score i) ≤
        Real.exp (16*m^3*(w*v)^2 + 8*w^2*k + 8*v^2*l)) :
    δ^2*m^4 < k*l := by
  by_contra! hs
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hk0 := hlog.trans_le hk
  have hl0 := hlog.trans_le hl
  have hsmall : Real.sqrt (k*l) ≤ δ*m^2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [hs]⟩
  obtain ⟨w,v,hw,hW,hv,hV,hb⟩ := skew_parameters hm hk hl hsmall
  let z := w*v
  have hz : 0 < z := mul_pos hw hv
  let tail := ∑ i, if off i then mass i else 0
  have hmark : tail * Real.exp (z*(a*m^2)) ≤
      Real.exp (16*m^3*z^2 + 8*w^2*k + 8*v^2*l) := by
    apply le_trans _ (mgf w v hw hW hv hV)
    dsimp [tail]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    cases hi : off i with
    | false =>
      simpa using mul_nonneg (hpos i) (Real.exp_pos (z*score i)).le
    | true =>
      simpa [hi] using mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hoff i hi) hz.le)) (hpos i)
  have htail : tail ≤ Real.exp (-32*Real.log 2) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr at hmark
    rw [← Real.exp_sub] at hmark
    apply hmark.trans (Real.exp_le_exp.mpr ?_)
    dsimp [z]
    linarith
  have hmin : min k l ≤ δ*m^2 := by
    apply le_trans _ hsmall
    rcases le_total k l with h | h
    · rw [min_eq_left h]
      exact (Real.le_sqrt hk0.le (by positivity)).2 (by nlinarith [mul_le_mul_of_nonneg_left h hk0.le])
    · rw [min_eq_right h]
      exact (Real.le_sqrt hl0.le (by positivity)).2 (by nlinarith [mul_le_mul_of_nonneg_left h hl0.le])
  have hlog' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hgap : min k l - m^3 ≤ -Real.log 2 := by
    rw [show δ = (1/1048576:ℝ) by norm_num [δ,a]] at hmin
    nlinarith only [hmin,hlog',hm,mul_le_mul_of_nonneg_right
      (show 2 ≤ m by linarith) (sq_nonneg m), sq_nonneg (m-1)]
  have hd : Real.exp (min k l)/Q ≤ (1/2:ℝ) := by
    calc
      _ ≤ Real.exp (min k l)/Real.exp (m^3) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hQ
      _ = Real.exp (min k l - m^3) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr hgap
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num
  have hpow : Real.exp (-32*Real.log 2) = (1:ℝ)/2^32 := by
    rw [show -32*Real.log 2 = -((32:ℕ)*Real.log 2) by norm_num,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
    ring
  rw [hpow] at htail
  change success ≤ tail + _ at hdiag
  norm_num at hsucc htail
  linarith

end
end CubicSiftTailAudit

#print axioms CubicSiftTailAudit.skew_parameters
#print axioms CubicSiftTailAudit.mgf_implies_quartic
#print axioms CubicSiftTailAudit.level_margin
#print axioms CubicSiftTailAudit.crt_size
