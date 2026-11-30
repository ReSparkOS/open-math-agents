import Mathlib.Tactic

/-! The per-depth inequality for a measurable shoulder profile, after the
geometric area integrals give its two bounds on gross gain. -/
namespace ShoulderLayerCost

/-- At a fixed displacement depth, a partial-height selection cannot beat the
better of taking the whole available level and taking none. The term `u`
records clipping against the physical side of the original lower polygon. -/
theorem best_of_full_or_empty {y T r gross full : ℝ}
    (hy : 0≤y) (hT : 0≤T) (hr : 0≤r)
    (hpart : gross ≤ (3/4:ℝ)*max 0 (r-max 0 (y-T)))
    (hfull : gross≤full) :
    gross-max 0 (min y r-max 0 (y-T)/2) ≤
      max 0 (full-(y-max 0 (y-T)/2)) := by
  let u := max 0 (y-T)
  change gross ≤ (3/4:ℝ)*max 0 (r-u) at hpart
  change gross-max 0 (min y r-u/2) ≤ max 0 (full-(y-u/2))
  have hu : 0≤u := le_max_left _ _
  have huy : u≤y := max_le hy (by linarith)
  by_cases h : y≤r
  · rw [min_eq_left h, max_eq_right (by linarith : 0≤y-u/2)]
    exact le_trans (by linarith only [hfull] : gross-(y-u/2)≤full-(y-u/2))
      (le_max_right _ _)
  · rw [min_eq_right (le_of_not_ge h)]
    apply le_trans _ (le_max_left _ _)
    by_cases hru : r≤u
    · rw [max_eq_left (by linarith)] at hpart
      linarith only [hpart, le_max_left 0 (r-u/2)]
    · rw [max_eq_right (by linarith)] at hpart
      linarith only [hpart, le_max_right 0 (r-u/2),hr,hu]

/-- The sign rule selecting a single cutoff whenever the maximal gross gain
decreases and the fully activated old cost increases. -/
theorem cutoff {F P : ℝ → ℝ} (hF : Antitone F) (hP : Monotone P)
    {star : ℝ} (cross : F star=P star) (y : ℝ) :
    max 0 (F y-P y) = if y≤star then F y-P y else 0 := by
  split_ifs with h
  · exact max_eq_right (by linarith only [hF h,hP h,cross])
  · have rev : star≤y := le_of_not_ge h
    exact max_eq_left (by linarith only [hF rev,hP rev,cross])

#print axioms best_of_full_or_empty
#print axioms cutoff
end ShoulderLayerCost
