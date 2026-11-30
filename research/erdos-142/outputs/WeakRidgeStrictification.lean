import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! Algebra and first-order calculus for weak modular midpoint supports. -/
namespace WeakRidgeStrictification

/-- In an additive group a midpoint row contained in one doubling fibre
has identical endpoints. -/
theorem endpoints_equal {G : Type*} [AddCommGroup G] {x y z : G}
    (row : x+z = y+y) (double : x+x = y+y) : x=z := by
  exact (add_left_cancel (double.trans row.symm))

/-- Along a physical endpoint displacement of 2t times a direction, the
middle displacement is t times that direction. A tied weak row is a
local minimum of the gap. Its endpoint and middle directional
derivatives agree. -/
theorem equal_slopes {f g : ℝ → ℝ} {a b c : ℝ}
    (hf : HasDerivAt f (2*a) 0) (hg : HasDerivAt g b 0)
    (gap : IsLocalMin (fun t => f t+c-2*g t) 0) : a=b := by
  have hd := (hf.add_const c).sub (hg.const_mul 2)
  have hz := gap.hasDerivAt_eq_zero hd
  linarith

def amplify (t : ℝ) : ℝ := t+t^2

/-- An explicit strengthened Jensen inequality. -/
theorem amplify_gain {a b c : ℝ} (hb : 0≤b) (weak : 2*b≤a+c) :
    (a+c-2*b) + (a-c)^2/2 ≤ amplify a + amplify c - 2*amplify b := by
  have hp : 0≤(a+c-2*b)*(a+c+2*b) :=
    mul_nonneg (by linarith) (by linarith)
  unfold amplify
  nlinarith only [hp]

/-- On proper rows it suffices to rule out the simultaneous height tie. -/
theorem proper_positive {a b c : ℝ} (hb : 0≤b) (weak : 2*b≤a+c)
    (tie : ¬(a=b ∧ c=b)) : 0 < amplify a + amplify c - 2*amplify b := by
  have gap := amplify_gain hb weak
  by_cases eq : a=c
  · have pos : 0<a+c-2*b := by
      by_contra! nh
      exact tie ⟨by linarith, by linarith⟩
    nlinarith only [pos,gap,sq_nonneg (a-c)]
  · have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr eq)
    nlinarith only [weak,gap,pos]

/-- On each old chart, the second gradient component gives the level and
subtracting it from the first gives the folded abscissa. -/
theorem old_coordinates {A x y u v s t : ℝ} (hA : 0<A)
    (h1 : 2*A*(x+y)+12*(x-s)=2*A*(u+v)+12*(u-t))
    (h2 : 2*A*(x+y)=2*A*(u+v)) : x+y=u+v ∧ x-s=u-t := by
  have hh : x+y=u+v := mul_left_cancel₀ (by positivity : 2*A ≠ 0) h2
  exact ⟨hh, by linarith only [h1,h2]⟩

/-- Adding an identity-gradient quadratic makes the gradient injective
on a domain where the remaining gradient is monotone. -/
theorem energy_gradient_injective {x y u v fx fy fu fv : ℝ}
    (mono : 0 ≤ (fx-fu)*(x-u)+(fy-fv)*(y-v))
    (h1 : x+fx=u+fu) (h2 : y+fy=v+fv) : x=u ∧ y=v := by
  have h1' : fx-fu=-(x-u) := by linarith
  have h2' : fy-fv=-(y-v) := by linarith
  rw [h1',h2'] at mono
  constructor <;> nlinarith only [mono,sq_nonneg (x-u),sq_nonneg (y-v)]

#print axioms endpoints_equal
#print axioms equal_slopes
#print axioms amplify_gain
#print axioms proper_positive
#print axioms old_coordinates
#print axioms energy_gradient_injective

end WeakRidgeStrictification

