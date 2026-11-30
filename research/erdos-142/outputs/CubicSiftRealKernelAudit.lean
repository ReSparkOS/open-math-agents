import CubicSiftOneSiteAudit
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! The real four-frequency smoothing kernel with normalized counting measure. -/

open scoped BigOperators ComplexConjugate Real
open Real

namespace CubicSiftRealKernelAudit

variable {p : ℕ} [NeZero p]

private def offset : Fin 5 → Fin 5 := ![2, 0, 1, 3, 4]

private def mode (i : Fin 5) : ZMod p := ((offset i).val : ZMod p) - 2

noncomputable def phase (i : Fin 5) : AddChar (ZMod p) ℂ :=
  ZMod.stdAddChar.mulShift (mode i)

omit [NeZero p] in
private lemma mode_eq (i : Fin 5) : mode (p := p) i = ![0,-2,-1,1,2] i := by
  fin_cases i <;> norm_num [mode,offset]

theorem phase_injective (hp : 11 ≤ p) : Function.Injective (phase (p := p)) := by
  intro i j he
  have hm := congrArg (fun g : AddChar (ZMod p) ℂ => g 1) he
  simp only [phase,AddChar.mulShift_apply,mul_one] at hm
  have heq := ZMod.injective_stdAddChar hm
  change ((offset i).val : ZMod p)-2 = ((offset j).val : ZMod p)-2 at heq
  have hv := congrArg ZMod.val (sub_left_inj.mp heq)
  rw [ZMod.val_natCast_of_lt (by have := (offset i).isLt; omega),
    ZMod.val_natCast_of_lt (by have := (offset j).isLt; omega)] at hv
  have hi : Function.Injective offset := by decide
  exact hi (Fin.ext hv)

private lemma phase_zero : phase (p := p) 0 = 0 := by ext z; simp [phase,mode_eq]

/-- The two conjugate pairs, expressed as a real function. -/
noncomputable def phi (z : ZMod p) : ℝ :=
  2*(ZMod.stdAddChar z).re + 2*(ZMod.stdAddChar (2*z)).re

theorem phase_sum (z : ZMod p) : (∑ j : Fin 4, phase j.succ z) = (phi z : ℂ) := by
  have neg (a : ZMod p) : ZMod.stdAddChar (-a) = conj (ZMod.stdAddChar a) := by
    rw [← AddChar.inv_apply_eq_conj,AddChar.map_neg_eq_inv]
  simp only [Fin.sum_univ_succ,phase,AddChar.mulShift_apply,mode_eq]
  norm_num
  unfold phi
  push_cast
  simp only [neg_one_mul,one_mul,neg]
  have h₁ := Complex.add_conj (ZMod.stdAddChar z)
  have h₂ := Complex.add_conj (ZMod.stdAddChar (2*z))
  push_cast at h₁ h₂
  linear_combination h₁+h₂

/-- A literal trigonometric form for every integer representative of the input. -/
theorem phi_int (n : ℤ) : phi (n : ZMod p) =
    2 * cos (2*π*n/p) + 2 * cos (4*π*n/p) := by
  unfold phi
  rw [show (2:ZMod p)*(n:ZMod p) = ((2*n:ℤ):ZMod p) by push_cast; ring]
  simp only [ZMod.stdAddChar_coe]
  have eq1 : 2*(π:ℂ)*Complex.I*(n:ℂ)/p = ((2*π*n/p:ℝ):ℂ)*Complex.I := by push_cast; ring
  have eq2 : 2*(π:ℂ)*Complex.I*((2*n:ℤ):ℂ)/p = ((4*π*n/p:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [eq1,eq2]; simp only [Complex.exp_re,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_im,Complex.ofReal_re,neg_zero,Real.exp_zero,one_mul]

noncomputable def kernel (w : ℝ) (z : ZMod p) : ℝ := 1+w*phi z

theorem kernel_nonnegative {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/4) (z : ZMod p) :
    0 ≤ kernel w z := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  unfold kernel; rw [phi_int]
  have h := neg_one_le_cos (2*π*n/p)
  have h' := neg_one_le_cos (4*π*n/p)
  nlinarith [mul_nonneg hw (show 0 ≤ 2 * cos (2*π*n/p)+2*cos (4*π*n/p)+4 by linarith)]

noncomputable def mean (f : ZMod p → ℝ) : ℝ := ∑ y, (p:ℝ)⁻¹*f y
noncomputable def smooth (w : ℝ) (f : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  mean (fun y => f y*kernel w (x-y))

private lemma mean_scale (r : ℝ) (f : ZMod p → ℝ) :
    mean (fun x => r*f x) = r*mean f := by
  unfold mean; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

private lemma smooth_scale (r w : ℝ) (f : ZMod p → ℝ) (x : ZMod p) :
    smooth w (fun y => r*f y) x = r*smooth w f x := by
  unfold smooth; simp only [mul_assoc, mean_scale]

private theorem mean_one_bound (hp : 11 ≤ p) (f : ZMod p → ℝ) (hf : ∀ y, 0 ≤ f y)
    (one : mean f = 1) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/4) :
    sqrt (mean (fun x => (smooth w f x)^2)) ≤
       (mean (fun y => (f y) ^ (1+8*w^2 : ℝ)))^(1/(1+8*w^2 : ℝ)) := by
  have h := CubicSiftOneSiteAudit.finite_convolution (phase (p := p))
    (phase_injective hp) phase_zero f hf (by simpa [mean] using one) hw hw'
  simp only [ZMod.card,phase_sum] at h
  have sum_eq (x : ZMod p) :
      (∑ y, (((p:ℝ)⁻¹*f y:ℝ):ℂ)*(1+(w:ℂ)*(phi (x-y):ℂ))) = (smooth w f x : ℂ) := by
    unfold smooth mean kernel; push_cast; apply Finset.sum_congr rfl; intros; ring
  simp_rw [sum_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  exact h

/-- One-coordinate smoothing for every nonnegative function, with no mass hypothesis. -/
theorem one_site (hp : 11 ≤ p) (f : ZMod p → ℝ) (hf : ∀ y, 0 ≤ f y)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/4) :
    sqrt (mean (fun x => (smooth w f x)^2)) ≤
       (mean (fun y => (f y) ^ (1+8*w^2 : ℝ)))^(1/(1+8*w^2 : ℝ)) := by
  let M := mean f
  let q := (1+8*w^2 : ℝ)
  have qpos : 0 < q := by dsimp [q]; positivity
  have hM : 0 ≤ M := Finset.sum_nonneg (fun y _ => mul_nonneg (by positivity) (hf y))
  rcases eq_or_lt_of_le hM with hz | hpos
  · have allzero : ∀ y, f y = 0 := by
      intro y
      have sz := Finset.single_le_sum (f := fun y => (p:ℝ)⁻¹*f y)
        (fun y _ => mul_nonneg (by positivity) (hf y)) (Finset.mem_univ y)
      change _ ≤ M at sz
      rw [←hz] at sz
      exact le_antisymm (nonpos_of_mul_nonpos_right sz (by positivity)) (hf y)
    simp [smooth,mean,allzero,Real.zero_rpow qpos.ne',q]; positivity
  · let g (y : ZMod p) := M⁻¹*f y
    have hg (y) : 0 ≤ g y := mul_nonneg (inv_nonneg.mpr hpos.le) (hf y)
    have mone : mean g = 1 := (mean_scale _ _).trans (inv_mul_cancel₀ hpos.ne')
    have H := mean_one_bound hp g hg mone hw hw'
    have fg (y) : f y = M*g y := by dsimp [g]; field_simp
    have HS : sqrt (mean (fun x => (smooth w f x)^2)) =
        M*sqrt (mean (fun x => (smooth w g x)^2)) := by
      rw [show f = (fun y => M*g y) from funext fg]
      simp only [smooth_scale,mul_pow,mean_scale,Real.sqrt_mul (sq_nonneg M),
        Real.sqrt_sq hpos.le]
    have HR : (mean (fun y => (f y)^q))^(1/q) = M*(mean (fun y => (g y)^q))^(1/q) := by
      rw [show f = (fun y => M*g y) from funext fg]
      simp_rw [Real.mul_rpow hpos.le (hg _),mean_scale]
      have nonneg : 0 ≤ mean (fun y => (g y)^q) :=
        Finset.sum_nonneg (fun y _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hg y) q))
      rw [Real.mul_rpow (Real.rpow_nonneg hpos.le _) nonneg, ← Real.rpow_mul hpos.le]
      rw [show q*(1/q)=1 by field_simp,Real.rpow_one]
    rw [HS]; change _ ≤ (mean (fun y => (f y)^q))^(1/q)
    rw [HR]; exact mul_le_mul_of_nonneg_left H hpos.le

/-- Each smoothing kernel has total mass one for normalized counting measure. -/
theorem kernel_mean (hp : 11 ≤ p) (w : ℝ) : mean (kernel (p := p) w) = 1 := by
  have mode_zero (j : Fin 4) : ∑ z : ZMod p, phase j.succ z = 0 :=
    AddChar.sum_eq_zero_iff_ne_zero.mpr (by rw [← phase_zero]; exact (phase_injective hp).ne (Fin.succ_ne_zero _))
  have phi_zero : ∑ z : ZMod p, phi z = 0 := by
    apply Complex.ofReal_injective
    push_cast; simp_rw [← phase_sum]; rw [Finset.sum_comm]; simp [mode_zero]
  have zp : (p:ℝ) ≠ 0 := by positivity
  simp [mean,kernel,mul_add,Finset.sum_add_distrib,← Finset.mul_sum,phi_zero,zp]

/-- A uniform endpoint supported on an arbitrary nonempty subset of relative density
β has smoothed L² norm at most β^(1/(1+8w²)) / β. -/
theorem endpoint_bound (hp : 11 ≤ p) (S : Finset (ZMod p)) (hne : S.Nonempty)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/4) :
    let β := (S.card : ℝ)/p
    let f := fun y => if y ∈ S then β⁻¹ else 0
    sqrt (mean (fun x => (smooth w f x)^2)) ≤ β^(1/(1+8*w^2 : ℝ))/β := by
  classical
  let β := (S.card : ℝ)/p
  let f : ZMod p → ℝ := fun y => if y ∈ S then β⁻¹ else 0
  let q := (1+8*w^2 : ℝ)
  have hp' : 0 < (p:ℝ) := by positivity
  have ha : 0 < β := div_pos (by exact_mod_cast Finset.card_pos.mpr hne) hp'
  have hq : 0 < q := by dsimp [q]; positivity
  have hf (y) : 0 ≤ f y := by dsimp [f]; split_ifs <;> positivity
  have av (t : ℝ) : mean (fun y => if y ∈ S then t else 0) = β*t := by
    simp [mean,β,mul_ite,Finset.sum_ite_mem]; ring
  have one : mean f = 1 := (av _).trans (mul_inv_cancel₀ ha.ne')
  have h := mean_one_bound hp f hf one hw hw'
  have pow_av : mean (fun y => (f y)^q) = β*(β⁻¹)^q := by
    convert av ((β⁻¹)^q) using 1
    congr 1; funext y; dsimp [f]; split_ifs <;> simp [Real.zero_rpow hq.ne']
  change sqrt (mean (fun x => (smooth w f x)^2)) ≤ β^(1/q)/β
  change _ ≤ (mean (fun y => (f y)^q))^(1/q) at h
  rw [pow_av,Real.mul_rpow ha.le (Real.rpow_nonneg (inv_nonneg.mpr ha.le) _),
    ← Real.rpow_mul (inv_nonneg.mpr ha.le),show q*(1/q)=1 by field_simp,Real.rpow_one] at h
  simpa only [div_eq_mul_inv] using h

end CubicSiftRealKernelAudit

#print axioms CubicSiftRealKernelAudit.phase_injective
#print axioms CubicSiftRealKernelAudit.phase_sum
#print axioms CubicSiftRealKernelAudit.phi_int
#print axioms CubicSiftRealKernelAudit.kernel_nonnegative
#print axioms CubicSiftRealKernelAudit.one_site
#print axioms CubicSiftRealKernelAudit.kernel_mean
#print axioms CubicSiftRealKernelAudit.endpoint_bound
