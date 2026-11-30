import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace QuarticGraphHessian

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K]

/-- A zero-free affine binary quadratic over a finite odd field is singular. -/
theorem singular_of_no_zero [Fintype K] (odd : Fintype.card K % 2 = 1) (h2 : (2:K) ≠ 0)
    (A B C D E F : K)
    (nz : ∀ x y, A*x^2+B*x*y+C*y^2+D*x+E*y+F ≠ 0) :
    4*A*C-B^2 = 0 := by
  by_contra nonsing
  by_cases ha : A = 0
  · have hb : B ≠ 0 := by
      intro hb
      simp [ha,hb] at nonsing
    let y : K := (1-D)/B
    have hy : B*y = 1-D := by dsimp [y]; field_simp
    let x : K := -(C*y^2+E*y+F)
    apply nz x y
    rw [ha]
    linear_combination x*hy
  · let det : K := 4*A*C-B^2
    let lin : K := 4*A*E-2*B*D
    let con : K := 4*A*F-D^2
    let g : K[X] := Polynomial.C det * X^2 + (Polynomial.C lin * X + Polynomial.C con)
    have dg : g.degree = 2 := by
      dsimp [g]
      rw [degree_add_eq_left_of_degree_lt]
      · exact degree_C_mul_X_pow 2 nonsing
      · rw [degree_C_mul_X_pow 2 nonsing]
        exact (degree_add_le _ _).trans_lt (max_lt (degree_C_mul_X_le lin |>.trans_lt (by decide))
          (degree_C_le |>.trans_lt (by decide)))
    obtain ⟨u,v,h⟩ := FiniteField.exists_root_sum_quadratic (f := (X^2 : K[X])) (g := g)
      (degree_X_pow 2) dg odd
    have huv : u^2+det*v^2+lin*v+con = 0 := by
      simpa [g,add_assoc] using h
    let x : K := (u-B*v-D)/(2*A)
    have hx : 2*A*x = u-B*v-D := by dsimp [x]; field_simp
    have hx' : u = 2*A*x+B*v+D := by linear_combination -hx
    rw [hx'] at huv
    dsimp [det,lin,con] at huv
    apply nz x v
    have h4 : (4:K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; ring
    apply (mul_eq_zero.mp (_ : (4*A)*(A*x^2+B*x*v+C*v^2+D*x+E*v+F) = 0)).resolve_left
      (mul_ne_zero h4 ha)
    linear_combination huv

/-- A general binary quartic whose leading X³Y coefficient was set to zero by a shear. -/
structure Coeff (K : Type*) where
  A : K
  C : K
  D : K
  E : K
  a : K
  b : K
  c : K
  d : K
  J : K
  L : K
  M : K
  f : K
  g : K
  h : K

def value (s : Coeff K) (x y : K) : K :=
  s.A*x^4+s.C*x^2*y^2+s.D*x*y^3+s.E*y^4 +
    s.a*x^3+s.b*x^2*y+s.c*x*y^2+s.d*y^3 +
    s.J*x^2+s.L*x*y+s.M*y^2+s.f*x+s.g*y+s.h

def diff (s : Coeff K) (v w x y : K) : K :=
  value s (x+v) (y+w) + value s (x-v) (y-w) - 2*value s x y

theorem expand_diff (s : Coeff K) (v w x y : K) :
    diff s v w x y =
      (12*s.A*v^2+2*s.C*w^2)*x^2+
      (8*s.C*v*w+6*s.D*w^2)*x*y+
      (2*s.C*v^2+6*s.D*v*w+12*s.E*w^2)*y^2+
      (6*s.a*v^2+4*s.b*v*w+2*s.c*w^2)*x+
      (2*s.b*v^2+4*s.c*v*w+6*s.d*w^2)*y+
      2*(s.A*v^4+s.C*v^2*w^2+s.D*v*w^3+s.E*w^4+s.J*v^2+s.L*v*w+s.M*w^2) := by
  unfold diff value
  ring

/-- In normalized coordinates, a graph having no proper row must have quartic
and cubic parts supported on X alone. Uses actual nonvanishing of each centered
difference, and proves singularity rather than taking it as an extra hypothesis. -/
theorem coefficients_of_row_free [Fintype K] (odd : Fintype.card K % 2 = 1)
    (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    (s : Coeff K) (hA : s.A ≠ 0)
    (free : ∀ v w : K, (v ≠ 0 ∨ w ≠ 0) → ∀ x y, diff s v w x y ≠ 0) :
    s.C=0 ∧ s.D=0 ∧ s.E=0 ∧ s.b=0 ∧ s.c=0 ∧ s.d=0 := by
  have sing (v w : K) (nonzero : v≠0 ∨ w≠0) :
      4*(12*s.A*v^2+2*s.C*w^2)*(2*s.C*v^2+6*s.D*v*w+12*s.E*w^2)-
        (8*s.C*v*w+6*s.D*w^2)^2=0 := by
    apply singular_of_no_zero odd h2 _ _ _ (6*s.a*v^2+4*s.b*v*w+2*s.c*w^2)
      (2*s.b*v^2+4*s.c*v*w+6*s.d*w^2)
      (2*(s.A*v^4+s.C*v^2*w^2+s.D*v*w^3+s.E*w^4+s.J*v^2+s.L*v*w+s.M*w^2))
    intro x y
    rw [← expand_diff]
    exact free v w nonzero x y
  have h96 : (96:K) ≠ 0 := by convert mul_ne_zero (pow_ne_zero 5 h2) h3 using 1; ring
  have h36 : (36:K) ≠ 0 := by convert mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h3) using 1; ring
  have h576 : (576:K) ≠ 0 := by convert mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 2 h3) using 1; ring
  have h8 : (8:K) ≠ 0 := by convert pow_ne_zero 3 h2 using 1; ring
  have h6 : (6:K) ≠ 0 := by convert mul_ne_zero h2 h3 using 1; ring
  have c0 : s.C=0 := by
    apply (mul_eq_zero.mp (_ : (96*s.A)*s.C=0)).resolve_left (mul_ne_zero h96 hA)
    linear_combination sing 1 0 (Or.inl one_ne_zero)
  have d0 : s.D=0 := by
    have t := sing 0 1 (Or.inr one_ne_zero)
    rw [c0] at t
    have hh : (36:K)*s.D^2=0 := by linear_combination -t
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left h36)
  have e0 : s.E=0 := by
    have t := sing 1 1 (Or.inr one_ne_zero)
    rw [c0,d0] at t
    apply (mul_eq_zero.mp (_ : (576*s.A)*s.E=0)).resolve_left (mul_ne_zero h576 hA)
    linear_combination t
  have line (t : K) : 2*s.b+4*s.c*t+6*s.d*t^2=0 := by
    by_contra n
    let rest := 2*(s.A+s.J+s.L*t+s.M*t^2)
    have at_zero := free 1 t (Or.inl one_ne_zero) 0 (-rest/(2*s.b+4*s.c*t+6*s.d*t^2))
    rw [expand_diff,c0,d0,e0] at at_zero
    apply at_zero
    simp only [one_pow,zero_mul,mul_zero,mul_one,zero_add,add_zero,zero_pow (by decide : 2 ≠ 0)]
    change (2*s.b+4*s.c*t+6*s.d*t^2)*(-rest/(2*s.b+4*s.c*t+6*s.d*t^2)) + rest = 0
    rw [mul_comm _ (-rest / _), div_mul_cancel₀ _ n, neg_add_cancel]
  have b0 : s.b=0 := by
    have t := line 0
    simpa [h2] using t
  have c1 : s.c=0 := by
    apply (mul_eq_zero.mp (_ : (8:K)*s.c=0)).resolve_left h8
    linear_combination line 1 - line (-1)
  have d1 : s.d=0 := by
    have t := line 1
    simpa [b0,c1,h6] using t
  exact ⟨c0,d0,e0,b0,c1,d1⟩

/-- A last nonsingular conic, now in the centre abscissa x and direction parameter t,
forces a row also when the quartic and cubic depend on X alone. -/
theorem normalized_graph_has_row [Fintype K] (odd : Fintype.card K % 2 = 1)
    (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (s : Coeff K) (hA : s.A ≠ 0) :
    ∃ v w x y : K, (v ≠ 0 ∨ w ≠ 0) ∧ diff s v w x y = 0 := by
  by_contra! free
  have nz (v w : K) (hn : v≠0 ∨ w≠0) (x y : K) : diff s v w x y ≠ 0 :=
    free v w x y hn
  obtain ⟨hC,hD,hE,hb,hc,hd⟩ := coefficients_of_row_free odd h2 h3 s hA nz
  have hM : s.M ≠ 0 := by
    intro hM
    have h := nz 0 1 (Or.inr one_ne_zero) 0 0
    apply h
    simp [expand_diff,hE,hM]
  have residual (x t : K) :
      (12*s.A)*x^2+0*x*t+(2*s.M)*t^2+(6*s.a)*x+(2*s.L)*t+(2*(s.A+s.J)) ≠ 0 := by
    intro h
    apply nz 1 t (Or.inl one_ne_zero) x 0
    rw [expand_diff,hC,hD,hE,hb,hc,hd]
    linear_combination h
  have ht := singular_of_no_zero odd h2 _ _ _ _ _ _ residual
  have h96 : (96:K) ≠ 0 := by convert mul_ne_zero (pow_ne_zero 5 h2) h3 using 1; ring
  have hbad := mul_ne_zero (mul_ne_zero h96 hA) hM
  apply hbad
  linear_combination ht

#print axioms singular_of_no_zero
#print axioms expand_diff
#print axioms coefficients_of_row_free
#print axioms normalized_graph_has_row

end QuarticGraphHessian
