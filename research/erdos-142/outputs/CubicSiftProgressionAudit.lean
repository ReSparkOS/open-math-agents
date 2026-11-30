import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

/-! The five-mode progression calculation for the cubic sifting counterexample. -/

open scoped BigOperators
open Finset AddChar ZMod

namespace CubicSiftProgressionAudit

variable {n : ℕ} [NeZero n]

private lemma orth (a : ZMod n) :
    ∑ x : ZMod n, stdAddChar (a*x) = if a=0 then (n : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n h)

private lemma mode_sum (i j k : ZMod n) :
    ∑ x : ZMod n, ∑ d : ZMod n,
      stdAddChar (i*(x-d)) * stdAddChar (j*x) * stdAddChar (k*(x+d)) =
      (if i+j+k=0 then (n : ℂ) else 0) * (if k-i=0 then (n : ℂ) else 0) := by
  have e (x d : ZMod n) :
      stdAddChar (i*(x-d)) * stdAddChar (j*x) * stdAddChar (k*(x+d)) =
      stdAddChar ((i+j+k)*x) * stdAddChar ((k-i)*d) := by
    rw [← map_add_eq_mul, ← map_add_eq_mul, ← map_add_eq_mul]
    congr 1
    ring
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, orth]

private def mode : Fin 5 → ℤ := ![0,1,-1,2,-2]
private def weight (s : ℂ) (i : Fin 5) : ℂ := if i = 0 then 1 else -s

/-- The Fourier polynomial with constant coefficient one and four coefficients equal to -s. -/
noncomputable def factor (n : ℕ) [NeZero n] (s : ℂ) (x : ZMod n) : ℂ :=
  ∑ i : Fin 5, weight s i * stdAddChar ((mode i : ZMod n) * x)

omit [NeZero n] in
private lemma no_wrap {z : ℤ} (hn : 11 ≤ n) (hz : -6 ≤ z ∧ z ≤ 6) :
    ((z : ZMod n) = 0) ↔ z = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun h => ?_, fun h => h ▸ dvd_zero _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have b := Int.le_of_dvd (show 0 < -z by omega) (dvd_neg.mpr h)
    omega
  · have b := Int.le_of_dvd hpos h
    omega

private lemma mode_bound (i : Fin 5) : -2 ≤ mode i ∧ mode i ≤ 2 := by
  fin_cases i <;> decide

private lemma site (hn : 11 ≤ n) (s : ℂ) (i j k : Fin 5) :
    ∑ x : ZMod n, ∑ d : ZMod n,
       ((weight s i * stdAddChar ((mode i : ZMod n)*(x-d))) *
        (weight s j * stdAddChar ((mode j : ZMod n)*x)) *
        (weight s k * stdAddChar ((mode k : ZMod n)*(x+d)))) =
    (n : ℂ)^2 *
      (if mode i + mode j + mode k = 0 ∧ mode k - mode i = 0
       then weight s i * weight s j * weight s k else 0) := by
  simp_rw [show ∀ (a b c d e f : ℂ), (a*b)*(c*d)*(e*f) =
    (a*c*e)*(b*d*f) by intros; ring, ← Finset.mul_sum, mode_sum]
  have bi := mode_bound i
  have bj := mode_bound j
  have bk := mode_bound k
  have hz := no_wrap (n := n) (z := mode i + mode j + mode k) hn (by omega)
  have hd := no_wrap (n := n) (z := mode k - mode i) hn (by omega)
  push_cast at hz hd
  by_cases h : mode i + mode j + mode k = 0 <;>
    by_cases g : mode k - mode i = 0 <;> simp [hz, hd, h, g]
  ring

private lemma five_modes (s : ℂ) : ∑ k : Fin 5, ∑ j : Fin 5, ∑ i : Fin 5,
    (if mode i + mode j + mode k = 0 ∧ mode k - mode i = 0
     then weight s i * weight s j * weight s k else 0) = 1 - 2*s^3 := by
  norm_num [Fin.sum_univ_succ, mode, weight, Matrix.cons_val_succ]
  ring

private lemma interchange {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    (f : I → X → Y → ℂ) : ∑ x, ∑ y, ∑ i, f i x y = ∑ i, ∑ x, ∑ y, f i x y := by
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Exact ordered three-term progression sum, including the zero difference.
Dividing by n squared gives the uniform probability normalization. -/
theorem progression_sum (hn : 11 ≤ n) (s : ℂ) :
    ∑ x : ZMod n, ∑ d : ZMod n, factor n s (x-d) * factor n s x * factor n s (x+d)
    = (n : ℂ)^2 * (1 - 2*s^3) := by
  simp only [factor, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [interchange]
  conv_lhs => arg 2; ext i; rw [interchange]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [interchange]
  simp only [site hn, ← Finset.mul_sum, five_modes]

#print axioms progression_sum

noncomputable def productFactor {D : ℕ} (p : Fin D → ℕ) [∀ i, NeZero (p i)]
    (s : ℂ) (x : ∀ i, ZMod (p i)) : ℂ := ∏ i, factor (p i) s (x i)

/-- The normalized weighted count on the actual product of cyclic groups. -/
theorem product_progression_average {D : ℕ} (p : Fin D → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 11 ≤ p i) (s : ℂ) :
    (∑ x : ∀ i, ZMod (p i), ∑ d : ∀ i, ZMod (p i),
       productFactor p s (x-d) * productFactor p s x * productFactor p s (x+d)) /
       (∏ i, (p i : ℂ))^2 = (1 - 2*s^3)^D := by
  classical
  have tensor (f : ∀ i, ZMod (p i) → ZMod (p i) → ℂ) :
      ∑ x : ∀ i, ZMod (p i), ∑ d : ∀ i, ZMod (p i), ∏ i, f i (x i) (d i) =
      ∏ i, ∑ x, ∑ d, f i x d := by
    conv_lhs => arg 2; ext x; rw [← Fintype.prod_sum (fun i d => f i (x i) d)]
    exact (Fintype.prod_sum (fun i x => ∑ d, f i x d)).symm
  simp only [productFactor, ← Finset.prod_mul_distrib, Pi.sub_apply, Pi.add_apply]
  rw [tensor (fun i x d => factor (p i) s (x-d) * factor (p i) s x * factor (p i) s (x+d))]
  simp_rw [progression_sum (hp _)]
  rw [Finset.prod_mul_distrib, ← Finset.prod_pow]
  have hn : (∏ i, (p i : ℂ)^2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero 2
      (Nat.cast_ne_zero.mpr (by have := hp i; omega)))
  apply (div_eq_iff hn).mpr
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

#print axioms product_progression_average

/-- The exact normalized count falls strictly below the local quarter threshold. -/
theorem below_quarter (m : ℕ) (hm : 2 ≤ m) :
    (1 - 2 / (m:ℝ)^3)^(m^3) < 1/4 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hm' 3
  have hD : 2 ≤ (m : ℝ)^3 := by linarith
  have hpos : 0 < (m:ℝ)^3 := by linarith
  have hbase : 0 ≤ 1 - 2 / (m:ℝ)^3 := by
    have := (div_le_one hpos).mpr hD
    linarith
  have h := Real.add_one_le_exp (-(2 / (m:ℝ)^3))
  calc
    _ ≤ (Real.exp (-(2 / (m:ℝ)^3)))^(m^3) :=
      pow_le_pow_left₀ hbase (by linarith) _
    _ = Real.exp (-2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    _ < 1/4 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      have he : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)]
      rw [show (2:ℝ)=1+1 by norm_num, Real.exp_add]
      nlinarith

#print axioms below_quarter

end CubicSiftProgressionAudit
