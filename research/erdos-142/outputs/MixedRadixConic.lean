import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-! Arithmetic certificates for the uniform two-coordinate ellipse bound. -/
namespace MixedRadixConic

def discriminant (a b c : ℤ) := 4*a*c-b^2
def polynomial (a b c d e f x y : ℤ) :=
  a*x^2+b*x*y+c*y^2+d*x+e*y+f
def normValue (a b c d e f : ℤ) :=
  (2*a*e-b*d)^2+discriminant a b c*(d^2-4*a*f)
def coordinates (a b c d e x y : ℤ) : ℤ × ℤ :=
  (discriminant a b c*y+2*a*e-b*d, 2*a*x+b*y+d)

theorem square_completion {a b c d e f x y : ℤ}
    (h : polynomial a b c d e f x y = 0) :
    (coordinates a b c d e x y).1^2+
      discriminant a b c*(coordinates a b c d e x y).2^2 =
      normValue a b c d e f := by
  dsimp [coordinates,discriminant,normValue]
  dsimp [polynomial] at h
  linear_combination 4*a*(4*a*c-b^2)*h

theorem coordinate_injection {a b c d e : ℤ}
    (ha : 0<a) (hΔ : 0<discriminant a b c) :
    Function.Injective (fun p : ℤ × ℤ => coordinates a b c d e p.1 p.2) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp [coordinates] at hx hy
  have same : y=v := by
    have q : discriminant a b c*(y-v)=0 := by linear_combination hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left hΔ.ne')
  subst v
  have q : a*(x-u)=0 := by linarith only [hy]
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left ha.ne')) rfl

/-- Area and scalar product for two points of equal norm. -/
theorem determinant_identity {d x y u v m : ℤ}
    (h₁ : x^2+d*y^2=m) (h₂ : u^2+d*v^2=m) :
    (x*u+d*y*v)^2 + d*(x*v-y*u)^2=m^2 := by
  calc
    _ = (x^2+d*y^2)*(u^2+d*v^2) := by ring
    _ = _ := by rw [h₁,h₂]; ring

/-- If the determinant is a multiple of the norm and the squarefree coefficient
exceeds one, the two solutions are collinear. -/
theorem determinant_zero {d x y u v m k : ℤ}
    (hd : 1<d) (hm : 0<m) (h₁ : x^2+d*y^2=m) (h₂ : u^2+d*v^2=m)
    (hk : x*v-y*u=m*k) : x*v-y*u=0 := by
  have h := determinant_identity h₁ h₂
  rw [hk] at h ⊢
  by_contra hn
  have kn : k≠0 := fun z => hn (by rw [z,mul_zero])
  have kk : 1≤k^2 := by
    have := sq_pos_of_ne_zero kn
    omega
  have d_le : d≤d*k^2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left kk (show 0≤d by omega)
  have dkk : 1<d*k^2 := hd.trans_le d_le
  have gt := mul_lt_mul_of_pos_left dkk (sq_pos_of_pos hm)
  nlinarith only [gt,h,sq_nonneg (x*u+d*y*v)]

/-- The finite optimization used after bounding the small radices and the
two-coordinate lattice count. The inputs are additive losses in bits. -/
theorem loss_bound {k L a b u v err : ℝ} (hk : 0<k) (hL : 0≤L)
    (u_bound : k-a ≤ u) (v_bound : 2*L/k-b ≤ v) (he : a+b ≤ err) :
    2*Real.sqrt (2*L)-err ≤ u+v := by
  have q := sq_nonneg (k-Real.sqrt (2*L))
  have eqn := Real.sq_sqrt (show 0≤2*L by linarith)
  have bound : 2*Real.sqrt (2*L)-k ≤ 2*L/k :=
    (le_div_iff₀ hk).2 (by nlinarith only [q,eqn])
  linarith

#print axioms square_completion
#print axioms coordinate_injection
#print axioms determinant_zero
#print axioms loss_bound
end MixedRadixConic

