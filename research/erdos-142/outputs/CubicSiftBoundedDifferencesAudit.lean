import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Bounded differences on a product of independent, non-identical Bernoulli
variables. Both constants and product masses are explicit. -/

noncomputable section
namespace CubicSiftBoundedDifferencesAudit
open Finset Real

def bitWeight (t : ℝ) (b : Bool) : ℝ := if b then t else 1-t

def weight {I : Type*} [Fintype I] (θ : I → ℝ) (x : I → Bool) : ℝ :=
  ∏ i, bitWeight (θ i) (x i)

def expect {I : Type*} [Fintype I] [DecidableEq I] (θ : I → ℝ) (F : (I → Bool) → ℝ) : ℝ :=
  ∑ x, weight θ x * F x

def BoundedDifferences {I : Type*} (F : (I → Bool) → ℝ) (c : I → ℝ) : Prop :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → |F x-F y| ≤ c i

private theorem bit_nonneg {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (b : Bool) :
    0 ≤ bitWeight t b := by cases b <;> simp [bitWeight, ht, ht']

private theorem bit_total (t : ℝ) : ∑ b : Bool, bitWeight t b = 1 := by
  rw [Fintype.sum_bool]; simp [bitWeight]

theorem weight_nonnegative {I : Type*} [Fintype I] {θ : I → ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (x : I → Bool) : 0 ≤ weight θ x :=
  prod_nonneg (fun i _ => bit_nonneg (hθ i).1 (hθ i).2 _)

theorem weight_total {I : Type*} [Fintype I] [DecidableEq I] (θ : I → ℝ) : ∑ x, weight θ x = 1 := by
  classical
  unfold weight
  rw [← Fintype.prod_sum (fun i b => bitWeight (θ i) b)]
  simp only [bit_total,prod_const_one]

private theorem abs_weighted_sum {I : Type*} [Fintype I] (q d : I → ℝ) (c : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) (hd : ∀ i, |d i| ≤ c) :
    |∑ i, q i*d i| ≤ c := calc
  _ ≤ ∑ i, |q i*d i| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ i, q i*c := Finset.sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_nonneg (hq i)]; exact mul_le_mul_of_nonneg_left (hd i) (hq i)
  _ = c := by rw [←sum_mul, hqsum,one_mul]

/-- Finite-law centered exponential bound for a variable with absolute value at most c. -/
theorem bounded_scalar_mgf {I : Type*} [Fintype I] (q d : I → ℝ) (c t : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) (hcenter : ∑ i, q i*d i = 0)
    (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ c) :
    ∑ i, q i*exp (t*d i) ≤ exp (t^2*c^2/2) := by
  rcases eq_or_lt_of_le hc with hz | hpos
  · have hdz (i : I) : d i = 0 := abs_nonpos_iff.mp (hz.symm ▸ hd i)
    simp [←hz,hdz,hqsum]
  have step (i : I) : exp (t*d i) ≤ cosh (t*c)+(d i/c)*sinh (t*c) := by
    have hb : |d i/c| ≤ 1 := by rw [abs_div,abs_of_pos hpos]; exact (div_le_one hpos).2 (hd i)
    have H := exp_mul_le_cosh_add_mul_sinh hb (t*c)
    convert H using 2; field_simp
  have H := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (step i) (hq i))
  calc
    _ ≤ _ := H
    _ = cosh (t*c) := by
      simp_rw [mul_add,show ∀ i, q i*(d i/c*sinh (t*c)) =
        (q i*d i)*(sinh (t*c)/c) by intro; ring]
      rw [sum_add_distrib,←sum_mul,←sum_mul,hcenter,hqsum]; ring
    _ ≤ _ := by simpa only [mul_pow] using cosh_le_exp_half_sq (t*c)

private theorem split_expect {n : ℕ} (θ : Fin (n+1) → ℝ) (F : (Fin (n+1) → Bool) → ℝ) :
    expect θ F = ∑ b : Bool, bitWeight (θ 0) b *
      expect (fun i : Fin n => θ i.succ) (fun z => F (Fin.cons b z)) := by
  classical
  unfold expect
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,
      Fintype.sum_prod_type]
  apply sum_congr rfl; intro b _
  rw [mul_sum]
  apply sum_congr rfl; intro z _
  simp only [weight,Fin.prod_univ_succ (f:=fun i : Fin (n+1) => _),
    Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  rw [mul_assoc]
  rfl

private theorem expect_mul {I : Type*} [Fintype I] [DecidableEq I] (θ : I → ℝ)
    (r : ℝ) (F : (I → Bool) → ℝ) : expect θ (fun z => r*F z) = r*expect θ F := by
  unfold expect; rw [mul_sum]; apply sum_congr rfl; intros; ring

theorem mgf_bound {n : ℕ} (θ c : Fin n → ℝ) (F : (Fin n → Bool) → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hc : ∀ i, 0 ≤ c i) (hF : BoundedDifferences F c) (t : ℝ) :
    expect θ (fun x => exp (t*(F x-expect θ F))) ≤ exp (t^2/2*∑ i, (c i)^2) := by
  classical
  induction n with
  | zero =>
    let _ : Unique (Fin 0 → Bool) := ⟨⟨fun i => Fin.elim0 i⟩,fun x => funext fun i => Fin.elim0 i⟩
    simp [expect,weight]
  | succ n ih =>
    let tailθ (i : Fin n) := θ i.succ
    let tailc (i : Fin n) := c i.succ
    let V (b : Bool) (z : Fin n → Bool) := F (Fin.cons b z)
    let M (b : Bool) := expect tailθ (V b)
    let q (b : Bool) := bitWeight (θ 0) b
    have qnon (b) : 0 ≤ q b := bit_nonneg (hθ 0).1 (hθ 0).2 _
    have qsum : ∑ b, q b = 1 := bit_total _
    have Msum : (∑ b, q b*M b) = expect θ F := (split_expect θ F).symm
    have tθ (i) : 0 ≤ tailθ i ∧ tailθ i ≤ 1 := hθ _
    have tF (b) : BoundedDifferences (V b) tailc := by
      intro i x y agree
      apply hF i.succ
      intro j hj
      revert hj
      refine Fin.cases (by simp) (fun k => ?_) j
      intro hj
      simp only [Fin.cons_succ]
      apply agree
      intro hk
      subst k
      exact hj rfl
    have Md (b e : Bool) : |M b-M e| ≤ c 0 := by
      have h := abs_weighted_sum (weight tailθ) (fun z => V b z - V e z) (c 0)
        (weight_nonnegative tθ) (weight_total _) (fun z => by
          apply hF 0
          intro j hj
          revert hj
          refine Fin.cases (by simp) (fun k => ?_) j
          simp)
      simpa only [mul_sub, sum_sub_distrib,M,expect] using h
    have Mcent (b : Bool) : |M b-expect θ F| ≤ c 0 := by
      have h := abs_weighted_sum q (fun e => M b - M e) (c 0) qnon qsum (Md b)
      simpa only [mul_sub,sum_sub_distrib,←sum_mul,qsum,one_mul,Msum] using h
    have centered : ∑ b, q b*(M b-expect θ F) = 0 := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,qsum,one_mul,Msum,sub_self]
    have B := bounded_scalar_mgf q (fun b => M b-expect θ F) (c 0) t qnon qsum centered (hc 0) Mcent
    let C := exp (t^2/2*∑ i, (tailc i)^2)
    have cond (b : Bool) :
        expect tailθ (fun z => exp (t*(V b z - expect θ F))) ≤
          exp (t*(M b-expect θ F))*C := by
      have split (z) : exp (t*(V b z - expect θ F)) =
          exp (t*(M b-expect θ F))*exp (t*(V b z - M b)) := by
        rw [← exp_add]; congr 1; ring
      simp_rw [split]; rw [expect_mul]
      exact mul_le_mul_of_nonneg_left (ih tailθ tailc (V b) tθ (fun i => hc _) (tF b)) (exp_pos _).le
    rw [split_expect]
    calc
      _ ≤ ∑ b, q b*(exp (t*(M b-expect θ F))*C) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (cond b) (qnon b)
      _ = (∑ b, q b*exp (t*(M b-expect θ F)))*C := by simp only [←mul_assoc,←sum_mul]
      _ ≤ exp (t^2*(c 0)^2/2)*C := mul_le_mul_of_nonneg_right B (exp_pos _).le
      _ = _ := by
        dsimp [C,tailc]; rw [←exp_add,Fin.sum_univ_succ (f:=fun i => c i^2)]; congr 1; ring

private theorem chernoff {I : Type*} [Fintype I] [DecidableEq I]
    (θ : I → ℝ) (Z : (I → Bool) → ℝ) (r S : ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hr : 0 ≤ r) (hS : 0 < S)
    (H : ∀ t : ℝ, expect θ (fun x => exp (t*Z x)) ≤ exp (t^2/2*S)) :
    (∑ x, if r ≤ Z x then weight θ x else 0) ≤ exp (-(r^2)/(2*S)) := by
  let t := r/S
  have ht : 0 ≤ t := div_nonneg hr hS.le
  have hmark : (∑ x, if r ≤ Z x then weight θ x else 0)*exp (t*r) ≤ exp (t^2/2*S) := by
    apply le_trans _ (H t)
    rw [sum_mul]
    apply sum_le_sum; intro x _
    by_cases hx : r ≤ Z x
    · rw [if_pos hx]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht)) (weight_nonnegative hθ x)
    · rw [if_neg hx,zero_mul]; exact mul_nonneg (weight_nonnegative hθ x) (exp_pos _).le
  have h := (le_div_iff₀ (exp_pos _)).mpr hmark
  rw [←exp_sub] at h
  have eq : t^2/2*S-t*r = -(r^2)/(2*S) := by dsimp [t]; field_simp; ring
  rwa [eq] at h

theorem upper_tail {n : ℕ} (θ c : Fin n → ℝ) (F : (Fin n → Bool) → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hc : ∀ i, 0 ≤ c i) (hF : BoundedDifferences F c)
    (r : ℝ) (hr : 0 ≤ r) (hS : 0 < ∑ i, (c i)^2) :
    (∑ x, if r ≤ F x-expect θ F then weight θ x else 0) ≤ exp (-(r^2)/(2*∑ i,(c i)^2)) :=
  chernoff θ _ _ _ hθ hr hS (mgf_bound θ c F hθ hc hF)

theorem lower_tail {n : ℕ} (θ c : Fin n → ℝ) (F : (Fin n → Bool) → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hc : ∀ i, 0 ≤ c i) (hF : BoundedDifferences F c)
    (r : ℝ) (hr : 0 ≤ r) (hS : 0 < ∑ i, (c i)^2) :
    (∑ x, if r ≤ expect θ F - F x then weight θ x else 0) ≤ exp (-(r^2)/(2*∑ i,(c i)^2)) := by
  apply chernoff θ _ _ _ hθ hr hS
  intro t
  have h := mgf_bound θ c F hθ hc hF (-t)
  simpa only [show ∀ x, (-t)*(F x-expect θ F) = t*(expect θ F-F x) by intro; ring,neg_sq] using h

theorem two_sided_tail {n : ℕ} (θ c : Fin n → ℝ) (F : (Fin n → Bool) → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hc : ∀ i, 0 ≤ c i) (hF : BoundedDifferences F c)
    (r : ℝ) (hr : 0 ≤ r) (hS : 0 < ∑ i, (c i)^2) :
    (∑ x, if r ≤ |F x-expect θ F| then weight θ x else 0) ≤ 2*exp (-(r^2)/(2*∑ i,(c i)^2)) := by
  have h (x : Fin n → Bool) : (if r ≤ |F x-expect θ F| then weight θ x else 0) ≤
      (if r ≤ F x-expect θ F then weight θ x else 0) +
        (if r ≤ expect θ F-F x then weight θ x else 0) := by
    have w := weight_nonnegative hθ x
    rcases le_total (expect θ F) (F x) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_add_of_nonneg_right (ite_nonneg w le_rfl)
    · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      exact le_add_of_nonneg_left (ite_nonneg w le_rfl)
  have H := sum_le_sum (s:=univ) (fun x _ => h x)
  rw [sum_add_distrib] at H
  linarith only [H,upper_tail θ c F hθ hc hF r hr hS,lower_tail θ c F hθ hc hF r hr hS]

end CubicSiftBoundedDifferencesAudit
end

#print axioms CubicSiftBoundedDifferencesAudit.mgf_bound
#print axioms CubicSiftBoundedDifferencesAudit.upper_tail
#print axioms CubicSiftBoundedDifferencesAudit.lower_tail
#print axioms CubicSiftBoundedDifferencesAudit.two_sided_tail
