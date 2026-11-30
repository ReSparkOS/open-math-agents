import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-! A finite counting audit of the exponential moment for independent endpoints.
The hypotheses left to the product-kernel construction are symmetry, the
convolution semigroup identity, and the two tensorized norm bounds. -/

noncomputable section
namespace CubicSiftMomentAudit

open Finset Real
open scoped BigOperators
variable {G : Type*} [Fintype G] [AddCommGroup G]

def mass (G : Type*) [Fintype G] : ℝ := (Fintype.card G : ℝ)⁻¹
omit [AddCommGroup G] in
private theorem mass_nonneg : 0 ≤ mass G := by unfold mass; positivity

def smooth (K f : G → ℝ) (x : G) := ∑ y, mass G * f y * K (x-y)
def lawPair (f g h : G → ℝ) := ∑ x, ∑ y, (mass G * f x) * (mass G * g y) * h (x-y)
def lp (p : ℝ) (f : G → ℝ) := (∑ x, mass G * (f x)^p) ^ (1/p)
def ltwo (f : G → ℝ) := sqrt (∑ x, mass G * (f x)^2)

theorem independent_pair_identity (f g U V K : G → ℝ)
    (symm : ∀ z, U (-z) = U z)
    (semi : ∀ t, K t = ∑ z, mass G * U (t-z) * V z) :
    lawPair f g K = ∑ z, mass G * (smooth U f z * smooth V g z) := by
  classical
  have kernel (x y : G) : K (x-y) = ∑ z, mass G * U (z-x) * V (z-y) := by
    rw [semi]
    symm
    apply Fintype.sum_equiv (Equiv.subRight y)
    intro z
    simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right]
    rw [show x-z = -(z-x) by abel, symm]
  let term (x y z : G) := (mass G*f x)*(mass G*g y)*(mass G*U (z-x)*V (z-y))
  calc
    lawPair f g K = ∑ x, ∑ y, ∑ z, term x y z := by
      simp only [lawPair, kernel, Finset.mul_sum, term]
    _ = ∑ z, ∑ x, ∑ y, term x y z := by
      simp_rw [show ∀ x, (∑ y, ∑ z, term x y z) = ∑ z, ∑ y, term x y z from
        fun _ => Finset.sum_comm]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro z _
      rw [Finset.sum_comm]
      simp only [smooth, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      dsimp only [term]
      ring

omit [AddCommGroup G] in
private theorem cs (f g : G → ℝ) :
    (∑ x, mass G * (f x*g x)) ≤ ltwo f * ltwo g := by
  have hm : 0 ≤ mass G := mass_nonneg
  let s := sqrt (mass G)
  have hs : s^2 = mass G := Real.sq_sqrt hm
  have prod (a b : ℝ) : (s*a)*(s*b) = mass G * (a*b) := by
    rw [← hs]; ring
  have sqr (a : ℝ) : (s*a)^2 = mass G*a^2 := by rw [mul_pow, hs]
  simpa only [prod, sqr, ltwo] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => s*f x) (fun x => s*g x)

omit [AddCommGroup G] in
theorem density_lp (f : G → ℝ) {s k : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ k)
    (hf : ∀ x, 0 ≤ f x) (one : ∑ x, mass G*f x = 1)
    (cap : ∀ x, f x ≤ exp k) : lp (1+s) f ≤ exp (s*k) := by
  have hp : 0 < 1+s := by linarith
  have hi : 1/(1+s) ≤ 1 := (div_le_one hp).mpr (by linarith)
  have point (x : G) : (f x)^(1+s) ≤ f x * exp (s*k) := by
    rcases (hf x).eq_or_lt with h | h
    · simp [← h, Real.zero_rpow hp.ne']
    · rw [Real.rpow_add h, Real.rpow_one]
      apply mul_le_mul_of_nonneg_left _ h.le
      calc
        _ ≤ (exp k)^s := Real.rpow_le_rpow h.le (cap x) hs
        _ = _ := by rw [← Real.exp_mul, mul_comm]
  have mom : (∑ x, mass G * (f x)^(1+s)) ≤ exp (s*k) := calc
    _ ≤ ∑ x, mass G * (f x * exp (s*k)) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (point x) mass_nonneg
    _ = _ := by simp_rw [← mul_assoc]; rw [← Finset.sum_mul,one,one_mul]
  calc
    lp (1+s) f ≤ (exp (s*k))^(1/(1+s)) := Real.rpow_le_rpow
      (Finset.sum_nonneg fun x _ => mul_nonneg mass_nonneg (Real.rpow_nonneg (hf x) _))
      mom (by positivity)
    _ ≤ (exp (s*k))^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le
      (Real.one_le_exp (mul_nonneg hs hk)) hi
    _ = _ := Real.rpow_one _

private theorem exp_small {z : ℝ} (hz : |z| ≤ 1/4) :
    exp z ≤ exp (z^2) * (1+z) := by
  have hz1 : |-z| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hz1 2
  rw [abs_neg] at h
  have hden : 0 < 1-|z| := by linarith
  have hrem : |z|^3 / (1-|z|) ≤ z^2/2 := by
    apply (div_le_iff₀ hden).mpr
    rw [← sq_abs z]
    nlinarith [mul_nonneg (sq_nonneg |z|) (show 0 ≤ 1/4-|z| by linarith)]
  have hlo := (abs_le.mp (h.trans hrem)).1
  norm_num [Finset.sum_range_succ] at hlo
  have hp : 0 < 1+z := by linarith [(abs_le.mp hz).1]
  rw [← Real.exp_log hp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

omit [Fintype G] [AddCommGroup G] in
theorem score_majorant {d : ℕ} (φ : Fin d → G → ℝ) (bound : ∀ i x, |φ i x| ≤ 4)
    {lam : ℝ} (hl : 0 ≤ lam) (hu : lam ≤ 1/16) (z : G) :
    exp (lam * ∑ i, φ i z) ≤ exp (16*(d:ℝ)*lam^2) * ∏ i, (1+lam*φ i z) := by
  have each (i : Fin d) : exp (lam*φ i z) ≤ exp (16*lam^2) * (1+lam*φ i z) := by
    have habs : |lam*φ i z| ≤ 1/4 := by
      rw [abs_mul, abs_of_nonneg hl]
      exact (mul_le_mul_of_nonneg_left (bound i z) hl).trans (by linarith)
    have hfac : 0 ≤ 1+lam*φ i z := by linarith [(abs_le.mp habs).1]
    have hsq : (φ i z)^2 ≤ 16 := by
      have hb := abs_le.mp (bound i z)
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 4+φ i z by linarith [hb.1])]
    apply (exp_small habs).trans
    apply mul_le_mul_of_nonneg_right _ hfac
    apply Real.exp_le_exp.mpr
    rw [mul_pow, mul_comm (16:ℝ)]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  rw [Finset.mul_sum, Real.exp_sum]
  calc
    _ ≤ ∏ i, (exp (16*lam^2) * (1+lam*φ i z)) :=
      Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun i _ => each i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_nat_mul]
      congr 2; ring

theorem product_moment {d : ℕ} (φ : Fin d → G → ℝ) (f g : G → ℝ)
    {w v k l : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/4)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (onef : ∑ x, mass G*f x = 1) (oneg : ∑ x, mass G*g x = 1)
    (capf : ∀ x, f x ≤ exp k) (capg : ∀ x, g x ≤ exp l)
    (bound : ∀ i x, |φ i x| ≤ 4)
    (U V : G → ℝ) (symm : ∀ z, U (-z) = U z)
    (semi : ∀ t, (∏ i, (1+(w*v)*φ i t)) = ∑ z, mass G*U (t-z)*V z)
    (normw : ltwo (smooth U f) ≤ lp (1+8*w^2) f)
    (normv : ltwo (smooth V g) ≤ lp (1+8*v^2) g) :
    lawPair f g (fun t => exp ((w*v)*∑ i, φ i t)) ≤
      exp (16*(d:ℝ)*(w*v)^2 + 8*w^2*k + 8*v^2*l) := by
  let K (t : G) := ∏ i, (1+(w*v)*φ i t)
  let C := 16*(d:ℝ)*(w*v)^2
  have hlam : w*v ≤ 1/16 := (mul_le_mul hw' hv' hv (by norm_num)).trans (by norm_num)
  have first : lawPair f g (fun t => exp ((w*v)*∑ i, φ i t)) ≤ exp C * lawPair f g K := by
    unfold lawPair
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro y _
    rw [← Finset.mul_sum]
    calc
      _ ≤ (mass G*f x)*(mass G*g y)*(exp C * K (x-y)) :=
        mul_le_mul_of_nonneg_left (score_majorant φ bound (mul_nonneg hw hv) hlam _)
          (mul_nonneg (mul_nonneg mass_nonneg (hf x)) (mul_nonneg mass_nonneg (hg y)))
      _ = _ := by ring
  apply first.trans
  rw [independent_pair_identity f g U V K symm semi, Real.exp_add, Real.exp_add]
  have upf := normw.trans (density_lp f (by positivity) hk hf onef capf)
  have upg := normv.trans (density_lp g (by positivity) hl hg oneg capg)
  have hcs := (cs (smooth U f) (smooth V g)).trans
    (mul_le_mul upf upg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  calc
    _ ≤ exp C * (exp (8*w^2*k) * exp (8*v^2*l)) :=
      mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
    _ = _ := by dsimp only [C]; ring

theorem lawPair_total (f g : G → ℝ) (onef : ∑ x, mass G*f x = 1)
    (oneg : ∑ x, mass G*g x = 1) : lawPair f g (fun _ => 1) = 1 := by
  simp only [lawPair, mul_one, ← Finset.mul_sum, oneg, onef]

/-- The two independent endpoint draws satisfy the printed exponential tail
bound whenever their moment has the indicated exponent. -/
theorem independent_tail (f g score : G → ℝ) {lam h cost : ℝ} (hlam : 0 ≤ lam)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (moment : lawPair f g (fun s => exp (lam*score s)) ≤ exp cost) :
    lawPair f g (fun s => if h ≤ score s then 1 else 0) ≤ exp (-lam*h+cost) := by
  classical
  have point (s : G) : exp (lam*h) * (if h ≤ score s then 1 else 0) ≤ exp (lam*score s) := by
    by_cases hh : h ≤ score s
    · simpa [hh] using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hlam)
    · simp [hh, (Real.exp_pos _).le]
  have bound : exp (lam*h) * lawPair f g (fun s => if h ≤ score s then 1 else 0) ≤ exp cost := by
    apply le_trans _ moment
    simp only [lawPair, Finset.mul_sum]
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro y _
    calc
      _ = (mass G*f x)*(mass G*g y)*(exp (lam*h)*(if h ≤ score (x-y) then 1 else 0)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (point _) (mul_nonneg
        (mul_nonneg mass_nonneg (hf x)) (mul_nonneg mass_nonneg (hg y)))
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (lam*h))).mp
  calc
    _ ≤ exp cost := bound
    _ = exp (lam*h)*exp (-lam*h+cost) := by rw [← Real.exp_add]; congr 1; ring

end CubicSiftMomentAudit

#print axioms CubicSiftMomentAudit.independent_pair_identity
#print axioms CubicSiftMomentAudit.density_lp
#print axioms CubicSiftMomentAudit.score_majorant
#print axioms CubicSiftMomentAudit.product_moment
#print axioms CubicSiftMomentAudit.lawPair_total
#print axioms CubicSiftMomentAudit.independent_tail
