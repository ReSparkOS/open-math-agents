import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Tactic

/-! One-coordinate entropy and four-mode estimates for the cubic-sifting obstruction.
The reference masses may be arbitrary; uniform masses give the one-site finite group. -/

open scoped BigOperators
open Real

namespace CubicSiftOneSiteAudit

variable {X : Type*} [Fintype X]

noncomputable def entropy (μ f : X → ℝ) : ℝ := ∑ x, μ x * f x * log (f x)

private lemma exp_jensen (ν a : X → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (one : ∑ x, ν x = 1) : exp (∑ x, ν x * a x) ≤ ∑ x, ν x * exp (a x) := by
  simpa using convexOn_exp.map_sum_le (t := Finset.univ) (p := a)
    (fun x _ => hν x) one (fun x _ => Set.mem_univ (a x))

/-- Finite entropy-to-Rényi comparison, valid even for densities with zeros. -/
theorem entropy_renyi (μ f : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hf : ∀ x, 0 ≤ f x) (one : ∑ x, μ x * f x = 1) {p : ℝ} (hp : 1 ≤ p) :
    (p-1) * entropy μ f ≤ log (∑ x, μ x * (f x) ^ p) := by
  have point (x : X) : (μ x * f x) * exp ((p-1)*log (f x)) = μ x * (f x)^p := by
    rcases (hf x).eq_or_lt with h | h
    · simp [← h, Real.zero_rpow (show p ≠ 0 by linarith)]
    · calc
        _ = μ x * (exp (log (f x)) * exp ((p - 1) * log (f x))) := by rw [exp_log h]; ring
        _ = _ := by rw [← exp_add, rpow_def_of_pos h]; congr 2; ring
  have J := exp_jensen (fun x => μ x * f x) (fun x => (p-1) * log (f x))
    (fun x => mul_nonneg (hμ x) (hf x)) one
  have eqL : (∑ x, μ x * f x * ((p-1)*log (f x))) = (p-1)*entropy μ f := by
    rw [entropy, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  change
    exp (∑ x, μ x * f x * ((p-1)*log (f x))) ≤
      ∑ x, μ x * f x * exp ((p-1)*log (f x)) at J
  simp_rw [point] at J
  rw [eqL] at J
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le J)).2 J

/-- A normalized mean-zero real test bounded by one has square bias at most twice
the entropy. This gives the required Fourier-coefficient bound without invoking Pinsker. -/
theorem centered_bias (μ f g : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x)
    (oneμ : ∑ x, μ x = 1) (one : ∑ x, μ x * f x = 1)
    (hg : ∀ x, |g x| ≤ 1) (zero : ∑ x, μ x * g x = 0) :
    (∑ x, μ x * f x * g x)^2 ≤ 2 * entropy μ f := by
  let b := ∑ x, μ x * f x * g x
  have J := exp_jensen (fun x => μ x * f x) (fun x => g x*b-log (f x))
    (fun x => mul_nonneg (hμ x) (hf x)) one
  have eqL : (∑ x, μ x * f x * (g x*b-log (f x))) = b^2 - entropy μ f := by
    simp_rw [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change b*b - entropy μ f = b^2 - entropy μ f; ring
  have point (x : X) : μ x*f x*exp (g x*b-log (f x)) ≤ μ x*exp (g x*b) := by
    rcases (hf x).eq_or_lt with h | h
    · simp [← h, mul_nonneg (hμ x) (Real.exp_pos _).le]
    · rw [Real.exp_sub, Real.exp_log h]; exact le_of_eq (by field_simp)
  have mgf : (∑ x, μ x * exp (g x*b)) ≤ Real.exp (b^2/2) := calc
    _ ≤ ∑ x, μ x * (Real.cosh b + g x * Real.sinh b) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (Real.exp_mul_le_cosh_add_mul_sinh (hg x) b) (hμ x))
    _ = Real.cosh b := by
      simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [oneμ,zero]; ring
    _ ≤ _ := Real.cosh_le_exp_half_sq b
  change exp (∑ x, μ x * f x * (g x*b-log (f x))) ≤ _ at J
  rw [eqL] at J
  have est := Real.exp_le_exp.mp (J.trans ((Finset.sum_le_sum fun x _ => point x).trans mgf))
  change b^2 ≤ 2 * entropy μ f
  linarith

open scoped ComplexConjugate

/-- A centered complex mode in the closed unit disk obeys the same sharp bias bound. -/
theorem complex_bias (μ f : X → ℝ) (χ : X → ℂ) (hμ : ∀ x, 0 ≤ μ x)
    (hf : ∀ x, 0 ≤ f x) (oneμ : ∑ x, μ x = 1) (one : ∑ x, μ x*f x = 1)
    (hχ : ∀ x, ‖χ x‖ ≤ 1) (zero : ∑ x, (μ x : ℂ)*χ x = 0) :
    ‖∑ x, ((μ x*f x : ℝ) : ℂ)*χ x‖^2 ≤ 2 * entropy μ f := by
  let z := ∑ x, ((μ x*f x : ℝ) : ℂ)*χ x
  obtain ⟨v,hv,he⟩ := Complex.exists_norm_mul_eq_self z
  have rot : conj v * z = (‖z‖ : ℂ) := by
    calc
      _ = conj v * (v * (‖z‖ : ℂ)) := by rw [he]
      _ = _ := by rw [← mul_assoc, Complex.conj_mul',hv]; norm_num
  have proj (h : X → ℝ) : (∑ x, h x*(conj v*χ x).re) =
      (conj v * ∑ x, (h x : ℂ)*χ x).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl (fun x _ => by rw [mul_left_comm]; simp)
  have b := centered_bias μ f (fun x => (conj v*χ x).re) hμ hf oneμ one
    (fun x => (Complex.abs_re_le_norm _).trans (by simp [hv,hχ x]))
    (by rw [proj,zero]; simp)
  rw [proj (fun x => μ x*f x)] at b
  change (conj v*z).re^2 ≤ _ at b
  simpa only [rot,Complex.ofReal_re] using b

/-- The four-mode smoothing estimate in its spectral form. For distinct nontrivial
characters, the expression under the square root is the squared normalized L² norm
of the smoothed density, by character orthogonality. -/
theorem four_mode_bound (μ f : X → ℝ) (χ : Fin 4 → X → ℂ)
    (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) (oneμ : ∑ x, μ x = 1)
    (one : ∑ x, μ x*f x = 1) (hχ : ∀ j x, ‖χ j x‖ ≤ 1)
    (zero : ∀ j, ∑ x, (μ x : ℂ)*χ j x = 0) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/4) :
    Real.sqrt (1 + w^2 * ∑ j, ‖∑ x, ((μ x*f x : ℝ) : ℂ)*χ j x‖^2) ≤
      (∑ x, μ x*(f x)^(1+8*w^2 : ℝ))^(1/(1+8*w^2 : ℝ)) := by
  let s := ∑ j, ‖∑ x, ((μ x*f x : ℝ) : ℂ)*χ j x‖^2
  let p := 1+8*w^2
  let M := ∑ x, μ x*(f x)^p
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hp : 1 ≤ p := by dsimp [p]; linarith [sq_nonneg w]
  have hp' : 0 < p := by linarith
  have hp2 : p ≤ 2 := by dsimp [p]; nlinarith [mul_nonneg hw (sub_nonneg.mpr hw')]
  have hs' : s ≤ 8 * entropy μ f := by
    calc
      _ ≤ ∑ _j : Fin 4, 2*entropy μ f := Finset.sum_le_sum
        (fun j _ => complex_bias μ f (χ j) hμ hf oneμ one (hχ j) (zero j))
      _ = _ := by simp; ring
  have hEnt : 0 ≤ entropy μ f := by linarith
  have hM : 0 < M := by
    by_contra! h
    obtain ⟨i,hi⟩ : ∃ i, 0 < μ i*f i := by_contra fun hh => by
      push Not at hh
      have zero := Finset.sum_nonpos (s := Finset.univ) (fun x _ => hh x)
      linarith
    have hui : 0 < μ i := lt_of_le_of_ne (hμ i) fun he => by simp [← he] at hi
    have hfi : 0 < f i := lt_of_le_of_ne (hf i) fun he => by simp [← he] at hi
    exact (not_lt.mpr h) ((mul_pos hui (rpow_pos_of_pos hfi _)).trans_le
      (Finset.single_le_sum (f := fun x => μ x*(f x)^p)
        (fun i _ => mul_nonneg (hμ i) (rpow_nonneg (hf i) p)) (Finset.mem_univ i)))
  have hj := entropy_renyi μ f hμ hf one hp
  have hlog : log (1+w^2*s) ≤ w^2*s := by
    have j := log_le_sub_one_of_pos (show 0 < 1+w^2*s by positivity); linarith
  have high : w^2*s ≤ 8*w^2*entropy μ f := by nlinarith [mul_le_mul_of_nonneg_left hs' (sq_nonneg w)]
  have hpos : 0 < 1+w^2*s := by positivity
  change Real.sqrt (1+w^2*s) ≤ M^(1/p)
  apply (Real.log_le_log_iff (Real.sqrt_pos.2 hpos) (rpow_pos_of_pos hM _)).mp
  rw [Real.log_sqrt hpos.le,Real.log_rpow hM]
  have H : p*(log (1+w^2*s)/2) ≤ log M := by
    calc
      _ ≤ p*(4*w^2*entropy μ f) := by apply mul_le_mul_of_nonneg_left _ hp'.le; linarith
      _ ≤ 2*(4*w^2*entropy μ f) := mul_le_mul_of_nonneg_right hp2 (by positivity)
      _ = (p-1)*entropy μ f := by dsimp [p]; ring
      _ ≤ _ := hj
  rw [one_div_mul_eq_div]; exact (le_div_iff₀ hp').2 (by linarith [H])

open scoped InnerProductSpace

private lemma characters_parseval {G I : Type*} [Fintype G] [AddCommGroup G] [Fintype I]
    (ψ : I → AddChar G ℂ) (inj : Function.Injective ψ) (c : I → ℂ) :
    (∑ x : G, (Fintype.card G : ℝ)⁻¹ * ‖∑ i, c i * ψ i x‖^2) = ∑ i, ‖c i‖^2 := by
  classical
  let t (i : I) : G → ℂ := c i • (ψ i : G → ℂ)
  let F : G → ℂ := ∑ i, t i
  have left (s : Finset I) (h : G → ℂ) : ⟪∑ i ∈ s, t i,h⟫ₙ_[ℂ] = ∑ i ∈ s, ⟪t i,h⟫ₙ_[ℂ] := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [hj,RCLike.wInner_add_left,ih]
  have right (s : Finset I) (h : G → ℂ) : ⟪h,∑ i ∈ s, t i⟫ₙ_[ℂ] = ∑ i ∈ s, ⟪h,t i⟫ₙ_[ℂ] := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [hj,RCLike.wInner_add_right,ih]
  have gram (i j : I) : ⟪t i,t j⟫ₙ_[ℂ] = if i=j then ((‖c i‖^2 : ℝ) : ℂ) else 0 := by
    dsimp only [t]
    rw [RCLike.wInner_smul_left,RCLike.wInner_smul_right,AddChar.wInner_cWeight_eq_boole]
    by_cases h : i=j
    · subst j; simp [smul_eq_mul,Complex.conj_mul']
    · simp [h,inj.ne h,smul_eq_mul]
  have hv : ⟪F,F⟫ₙ_[ℂ] = ∑ i, ((‖c i‖^2 : ℝ) : ℂ) := by
    rw [show F = ∑ i, t i by rfl,left]
    simp_rw [right,gram]; simp
  have eval (x : G) : F x = ∑ i, c i * ψ i x := by simp [F,t,Finset.sum_apply,smul_eq_mul]
  apply Complex.ofReal_injective
  simpa [RCLike.wInner,RCLike.cWeight,Function.const_apply,RCLike.inner_apply,
    Complex.real_smul,Complex.mul_conj',Complex.conj_mul',eval] using hv

/-- Physical convolution with the constant mode and four distinct nontrivial modes,
with normalized counting measure on any finite abelian group. The first of five
distinct characters is required to be the constant character. -/
theorem finite_convolution {G : Type*} [Fintype G] [AddCommGroup G]
    (ψ : Fin 5 → AddChar G ℂ) (inj : Function.Injective ψ) (base : ψ 0 = 0)
    (f : G → ℝ) (hf : ∀ y, 0 ≤ f y) (one : ∑ y, (Fintype.card G : ℝ)⁻¹*f y = 1)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/4) :
    Real.sqrt (∑ x : G, (Fintype.card G : ℝ)⁻¹ *
      ‖∑ y, (((Fintype.card G : ℝ)⁻¹*f y : ℝ) : ℂ) *
        (1+(w : ℂ)*(∑ j : Fin 4, ψ j.succ (x-y)))‖^2) ≤
      (∑ y, (Fintype.card G : ℝ)⁻¹*(f y)^(1+8*w^2 : ℝ))^(1/(1+8*w^2 : ℝ)) := by
  classical
  let u : ℝ := (Fintype.card G : ℝ)⁻¹
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  have u1 : ∑ _x : G, u = 1 := by simp [u,Fintype.card_ne_zero]
  let b (j : Fin 4) := ∑ y : G, ((u*f y : ℝ) : ℂ)*ψ j.succ (-y)
  have hzero (j : Fin 4) : ∑ y : G, (u : ℂ)*ψ j.succ (-y) = 0 := by
    have h : ψ j.succ ≠ 0 := by rw [← base]; exact inj.ne (Fin.succ_ne_zero _)
    rw [← Finset.mul_sum]
    have eq0 := AddChar.sum_eq_zero_iff_ne_zero.mpr (neg_ne_zero.mpr h)
    simpa using congrArg (fun z : ℂ => (u:ℂ)*z) eq0
  have spec := four_mode_bound (fun _ : G => u) f (fun j y => ψ j.succ (-y))
    (fun _ => u0) hf u1 one (fun j y => (AddChar.norm_apply _ _).le) hzero hw hw'
  let c : Fin 5 → ℂ := Fin.cons 1 (fun j => (w : ℂ)*b j)
  have sum1 : ∑ y : G, ((u*f y : ℝ) : ℂ) = 1 := by exact_mod_cast one
  have expand (x : G) :
      (∑ y : G, ((u*f y : ℝ) : ℂ)*(1+(w:ℂ)*∑ j : Fin 4, ψ j.succ (x-y))) =
        ∑ i : Fin 5, c i*ψ i x := by
    simp only [Fin.sum_univ_succ (f := fun i : Fin 5 => c i*ψ i x),c,Fin.cons_zero,
      Fin.cons_succ,base,AddChar.zero_apply, mul_add, mul_one,
      Finset.sum_add_distrib,sum1]
    congr 1
    simp_rw [sub_eq_add_neg,AddChar.map_add_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [b,Finset.mul_sum,Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  have normc : (∑ i : Fin 5, ‖c i‖^2) = 1+w^2*∑ j : Fin 4, ‖b j‖^2 := by
    rw [Fin.sum_univ_succ]; simp [c,abs_of_nonneg hw,mul_pow,Finset.mul_sum]
  change Real.sqrt (∑ x : G, u*‖∑ y : G, ((u*f y : ℝ) : ℂ)*_‖^2) ≤ _
  simp_rw [expand]
  change Real.sqrt (∑ x : G, (Fintype.card G : ℝ)⁻¹*‖∑ i, c i*ψ i x‖^2) ≤ _
  rw [characters_parseval ψ inj c,normc]; exact spec

end CubicSiftOneSiteAudit

#print axioms CubicSiftOneSiteAudit.entropy_renyi
#print axioms CubicSiftOneSiteAudit.centered_bias
#print axioms CubicSiftOneSiteAudit.complex_bias
#print axioms CubicSiftOneSiteAudit.four_mode_bound
#print axioms CubicSiftOneSiteAudit.finite_convolution
