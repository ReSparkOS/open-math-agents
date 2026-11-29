import Mathlib.Tactic
import Mathlib.Analysis.Convex.Mul

/-! The midpoint inequality for the perspective of a convex function on the
nonnegative reals, specialized to the rank in the planar cap construction. -/

namespace PerspectiveMidpoint

theorem convex_perspective (g : ℝ → ℝ) (hg : ConvexOn ℝ (Set.Ici 0) g)
    (x z u v : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hu : 0 < u) (hv : 0 < v) :
    (u+v) * g ((x+z)/(u+v)) ≤ u*g (x/u) + v*g (z/v) := by
  have hs : 0 < u+v := by positivity
  have hw : u/(u+v) + v/(u+v) = 1 := by
    rw [← add_div, div_self hs.ne']
  have jensen := hg.2 (show x/u ∈ Set.Ici 0 from div_nonneg hx hu.le)
    (show z/v ∈ Set.Ici 0 from div_nonneg hz hv.le)
    (div_nonneg hu.le hs.le) (div_nonneg hv.le hs.le) hw
  simp only [smul_eq_mul] at jensen
  have mean : u/(u+v)*(x/u) + v/(u+v)*(z/v) = (x+z)/(u+v) := by
    field_simp
  rw [mean] at jensen
  calc
    _ ≤ (u+v)*(u/(u+v)*g (x/u) + v/(u+v)*g (z/v)) :=
      mul_le_mul_of_nonneg_left jensen hs.le
    _ = _ := by
      ring_nf
      field_simp
      ring

noncomputable def rank (n a : ℝ) : ℝ := n^48 / (1/2-a)^47

theorem as_perspective (x d : ℝ) (hd : 0 < d) :
    d*(x/d)^48 = x^48/d^47 := by
  rw [div_pow, mul_div_assoc']
  field_simp

/-- Here a is an ordinary affine coordinate, and the denominator is 1/2-a. -/
theorem rank_midpoint (x z a b : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (ha : a < 1/2) (hb : b < 1/2) :
    2*rank ((x+z)/2) ((a+b)/2) ≤ rank x a + rank z b := by
  let u : ℝ := 1/2-a
  let v : ℝ := 1/2-b
  have hu : 0 < u := sub_pos.mpr ha
  have hv : 0 < v := sub_pos.mpr hb
  have hs : 0 < (u+v)/2 := by positivity
  have center : 1/2 - (a+b)/2 = (u+v)/2 := by dsimp [u,v]; ring
  have cancel : ((x+z)/2)/((u+v)/2) = (x+z)/(u+v) := by field_simp
  have jensen := convex_perspective (fun t => t^48) (convexOn_pow 48)
    x z u v hx hz hu hv
  change (u+v)*((x+z)/(u+v))^48 ≤ u*(x/u)^48 + v*(z/v)^48 at jensen
  unfold rank
  rw [center, ← as_perspective _ _ hs, cancel]
  change 2 * (((u+v)/2) * ((x+z)/(u+v))^48) ≤ x^48/u^47 + z^48/v^47
  rw [← as_perspective _ _ hu, ← as_perspective _ _ hv]
  rw [← mul_assoc, show 2*((u+v)/2) = u+v by ring]
  exact jensen

#print axioms convex_perspective
#print axioms rank_midpoint

end PerspectiveMidpoint
