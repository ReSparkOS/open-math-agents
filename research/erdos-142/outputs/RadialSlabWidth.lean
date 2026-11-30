import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-! Radial growth used to bound the area of a height slab on a convex planar cell. -/
namespace RadialSlabWidth

private theorem adjusted_min {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : ConvexOn ℝ (Set.Icc 0 R) (fun r => f r - 2*r^2))
    (hmin : ∀ r ∈ Set.Icc 0 R, f 0 ≤ f r) :
    f 0 ≤ f R-2*R^2 := by
  by_contra! bad
  let gap := f 0-(f R-2*R^2)
  have pos : 0<gap := by dsimp [gap]; linarith
  let t := min (1/2:ℝ) (gap/(4*R^2))
  have ht : 0<t := lt_min (by norm_num) (div_pos pos (by positivity))
  have h1 : t≤1 := (min_le_left ..).trans (by norm_num)
  have hg : t*(4*R^2)≤gap :=
    (le_div_iff₀ (by positivity)).1 (min_le_right ..)
  have h0 : (0:ℝ) ∈ Set.Icc 0 R := ⟨le_rfl,hR.le⟩
  have hR' : R ∈ Set.Icc 0 R := ⟨hR.le,le_rfl⟩
  have hj := h.2 h0 hR' (sub_nonneg.mpr h1) ht.le (show 1-t+t=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,sub_zero] at hj
  have minval := hmin (t*R) ⟨mul_nonneg ht.le hR.le,by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hR.le]⟩
  have gapBound : 0<gap-2*t*R^2 := by linarith
  have contradiction := mul_pos ht gapBound
  dsimp [gap] at contradiction
  nlinarith

theorem radial_growth {f : ℝ → ℝ} {r R : ℝ} (hr : 0≤r) (hR : 0<R) (hrs : r≤R)
    (h : ConvexOn ℝ (Set.Icc 0 R) (fun x => f x-2*x^2))
    (hmin : ∀ x ∈ Set.Icc 0 R, f 0 ≤ f x) :
    2*(R^2-r^2) ≤ f R-f r := by
  let t := r/R
  have h0 : 0≤t := div_nonneg hr hR.le
  have h1 : t≤1 := (div_le_one hR).2 hrs
  have hj := h.2 (show (0:ℝ) ∈ Set.Icc 0 R from ⟨le_rfl,hR.le⟩)
    (show R ∈ Set.Icc 0 R from ⟨hR.le,le_rfl⟩) (sub_nonneg.mpr h1) h0
    (show 1-t+t=1 by ring)
  have hmul : t*R=r := by dsimp [t]; field_simp
  simp only [smul_eq_mul,mul_zero,zero_add,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,sub_zero,hmul] at hj
  have main := mul_le_mul_of_nonneg_left (adjusted_min hR h hmin) (sub_nonneg.mpr h1)
  linarith

theorem squared_radius_width {f : ℝ → ℝ} {r R lower width : ℝ}
    (hr : 0≤r) (hR : 0<R) (hrs : r≤R)
    (h : ConvexOn ℝ (Set.Icc 0 R) (fun x => f x-2*x^2))
    (hmin : ∀ x ∈ Set.Icc 0 R, f 0 ≤ f x)
    (hin : lower ≤ f r) (hout : f R ≤ lower+width) :
    R^2-r^2 ≤ width/2 := by linarith [radial_growth hr hR hrs h hmin]

#print axioms radial_growth
#print axioms squared_radius_width
end RadialSlabWidth
