import CubicSiftMixedNormAudit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Tensorization of positive finite kernel contractions, using the triangle
inequality in the inner Euclidean norm. Input quadrature is included in K. -/

namespace CubicSiftTensorAudit
open scoped BigOperators

noncomputable def ltwo {X : Type*} [Fintype X] (μ f : X → ℝ) : ℝ :=
  Real.sqrt (∑ x, μ x * (f x)^2)

noncomputable def lp {X : Type*} [Fintype X] (p : ℝ) (μ f : X → ℝ) : ℝ :=
  (∑ x, μ x * (f x)^p) ^ (1/p)

noncomputable def act {X : Type*} [Fintype X] (K : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ i, K x i * f i

def Contracts {X : Type*} [Fintype X] (p : ℝ) (μ : X → ℝ) (K : X → X → ℝ) : Prop :=
  ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → ltwo μ (act K f) ≤ lp p μ f

private lemma ltwo_mono {X : Type*} [Fintype X] {μ f g : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, f x ≤ g x) :
    ltwo μ f ≤ ltwo μ g := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hf i) (hg i) 2) (hμ i))

private lemma lp_mono {X : Type*} [Fintype X] {p : ℝ} {μ f g : X → ℝ}
    (hp : 0 < p) (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, f x ≤ g x) :
    lp p μ f ≤ lp p μ g := by
  unfold lp
  apply Real.rpow_le_rpow (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hμ i) (Real.rpow_nonneg (hf i) _))) _ (by positivity)
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hf i) (hg i) hp.le) (hμ i))

private lemma ltwo_product {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (hν : ∀ y, 0 ≤ ν y) (f : X × Y → ℝ) :
    ltwo (fun z : X × Y => μ z.1 * ν z.2) f =
    ltwo μ (fun x => ltwo ν (fun y => f (x,y))) := by
  unfold ltwo
  have nn (x : X) : 0 ≤ ∑ y, ν y * f (x,y)^2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hν y) (sq_nonneg _))
  simp only [Fintype.sum_prod_type, Real.sq_sqrt (nn _), Finset.mul_sum, mul_assoc]

private lemma lp_product {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (hν : ∀ y, 0 ≤ ν y) (f : X × Y → ℝ)
    (hf : ∀ z, 0 ≤ f z) {p : ℝ} (hp : 0 < p) :
    lp p μ (fun x => lp p ν (fun y => f (x,y))) =
    lp p (fun z : X × Y => μ z.1 * ν z.2) f := by
  unfold lp
  have nn (x : X) : 0 ≤ ∑ y, ν y * f (x,y)^p :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hν y) (Real.rpow_nonneg (hf _) _))
  simp only [← Real.rpow_mul (nn _), one_div_mul_cancel hp.ne', Real.rpow_one,
    Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- Positive kernels that contract to L² retain this bound on their product. -/
theorem product_contracts {X Y : Type*} [Fintype X] [Fintype Y] {p : ℝ} (hp : 0 < p)
    (μ : X → ℝ) (ν : Y → ℝ) (K : X → X → ℝ) (J : Y → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hK : ∀ x i, 0 ≤ K x i)
    (cK : Contracts p μ K) (cJ : Contracts p ν J) :
    Contracts p (fun z : X × Y => μ z.1 * ν z.2)
      (fun z u : X × Y => K z.1 u.1 * J z.2 u.2) := by
  intro f hf
  let g (i : X) (y : Y) := act J (fun j => f (i,j)) y
  have expand (x : X) (y : Y) :
      act (fun z u : X × Y => K z.1 u.1 * J z.2 u.2) f (x,y) = ∑ i, K x i * g i y := by
    simp only [act, g, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  rw [ltwo_product μ ν hν]
  calc
    _ ≤ ltwo μ (act K (fun i => ltwo ν (g i))) := by
      apply ltwo_mono hμ (fun _ => Real.sqrt_nonneg _)
      intro x
      simp only [ltwo,expand]
      exact CubicSiftMixedNormAudit.weighted_l2_triangle (K x) ν g (hK x) hν
    _ ≤ lp p μ (fun i => ltwo ν (g i)) := cK _ (fun _ => Real.sqrt_nonneg _)
    _ ≤ lp p μ (fun i => lp p ν (fun j => f (i,j))) := by
      exact lp_mono hp hμ (fun _ => Real.sqrt_nonneg _) (fun i => cJ _ (fun j => hf (i,j)))
    _ = _ := lp_product μ ν hν f hf hp

#print axioms product_contracts

private lemma reindex {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    {p : ℝ} (μ : Y → ℝ) (K : Y → Y → ℝ)
    (c : Contracts p (fun x => μ (e x)) (fun x i => K (e x) (e i))) :
    Contracts p μ K := by
  intro f hf
  have h := c (fun x => f (e x)) (fun x => hf _)
  have a (x : X) :
      act (fun x i => K (e x) (e i)) (fun x => f (e x)) x = act K f (e x) :=
    e.sum_comp (fun y => K (e x) y * f y)
  unfold ltwo lp at h ⊢
  simp_rw [a] at h
  simpa only [e.sum_comp (fun y => μ y * act K f y ^ 2),
    e.sum_comp (fun y => μ y * f y ^ p)] using h

/-- Finite tensorization on the actual coordinate-indexed product, with
the same constant for every dimension and arbitrary endpoint functions. -/
theorem finite_product_contracts (D : ℕ) (X : Fin D → Type*) [∀ i, Fintype (X i)]
    {p : ℝ} (hp : 0 < p) (μ : ∀ i, X i → ℝ) (K : ∀ i, X i → X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hK : ∀ i x z, 0 ≤ K i x z)
    (hc : ∀ i, Contracts p (μ i) (K i)) :
    Contracts p (fun x : ∀ i, X i => ∏ i, μ i (x i))
      (fun x z : ∀ i, X i => ∏ i, K i (x i) (z i)) := by
  classical
  induction D with
  | zero =>
    intro f hf
    let _ : Unique (∀ i : Fin 0, X i) := ⟨⟨fun i => Fin.elim0 i⟩, fun x => funext (fun i => Fin.elim0 i)⟩
    simp only [ltwo,lp,act,Finset.univ_eq_empty,Finset.prod_empty,
      Fintype.sum_unique,one_mul, Real.sqrt_sq (hf _)]
    rw [← Real.rpow_mul (hf _), mul_one_div_cancel hp.ne', Real.rpow_one]
  | succ D ih =>
    apply reindex (Fin.consEquiv X)
    have c := product_contracts hp (μ 0) (fun x : ∀ i : Fin D, X i.succ => ∏ i, μ i.succ (x i))
      (K 0) (fun x z : ∀ i : Fin D, X i.succ => ∏ i, K i.succ (x i) (z i))
      (hμ 0) (fun _ => Finset.prod_nonneg (fun i _ => hμ i.succ _)) (hK 0) (hc 0)
      (ih (fun i => X i.succ) (fun i => μ i.succ) (fun i => K i.succ)
        (fun i => hμ i.succ) (fun i => hK i.succ) (fun i => hc i.succ))
    simpa only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ] using c

#print axioms finite_product_contracts

end CubicSiftTensorAudit
