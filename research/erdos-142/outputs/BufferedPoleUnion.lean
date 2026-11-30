import Mathlib.Tactic

namespace BufferedPoleUnion

/-- Combine a new score with a previously certified one. A larger new
endpoint can cover all older scores on a newly admitted row. -/
theorem combine {m z M Z c : ℝ} (hc : 0≤c) (hm : m≤1)
    (new_gain : 2*M≤Z) (old_or_paid : 2*m≤z ∨ 2*c≤Z) :
    2*max (c*m) M ≤ max (c*z) Z := by
  rcases le_total (c*m) M with h|h
  · rw [max_eq_right h]
    exact new_gain.trans (le_max_right _ _)
  · rw [max_eq_left h]
    rcases old_or_paid with ho|hp
    · have t := mul_le_mul_of_nonneg_left ho hc
      exact (show 2*(c*m)≤c*z by linarith only [t]).trans (le_max_left _ _)
    · have t := mul_le_mul_of_nonneg_left hm hc
      exact (show 2*(c*m)≤Z by linarith only [t,hp]).trans (le_max_right _ _)

/-- Moving the pole to the right weakens the exceptional curved guard. -/
theorem guard_nested {p q x : ℝ} (pq : p≤q) (xh : x≤1)
    (den : 0<(1+x)/2-q) :
    (x-q)/((1+x)/2-q) ≤ (x-p)/((1+x)/2-p) := by
  apply (div_le_div_iff₀ den (by linarith only [den,pq])).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr pq) (sub_nonneg.mpr xh)]

/-- Vertical growth using the sloping roof and a threshold on the midpoint. -/
theorem active_vertical {x y X Y p u b r : ℝ}
    (rad : 0≤r) (xp : 0<1/2-p) (xm : 1/2≤x) (ym : 0≤y)
    (un : 0≤u) (roof : X+Y/2≤b) (vert : 2*y≤Y)
    (act : u*(x-p)≤y) (budget : r*(b-p-u*(1/2-p))≤2*(1/2-p)) :
    r*y*(X-p)≤Y*(x-p) := by
  have a := mul_le_mul_of_nonneg_left (show 1/2-p≤x-p by linarith only [xm]) un
  have c := mul_le_mul_of_nonneg_left
    (show X-p≤b-p-u*(1/2-p) by linarith only [a,act,roof,vert]) rad
  have d := mul_le_mul_of_nonneg_right (c.trans budget) ym
  have e := mul_le_mul_of_nonneg_right vert (show 0≤x-p by linarith only [xp,xm])
  have f := mul_nonneg (sub_nonneg.mpr xm) ym
  nlinarith only [d,e,f]

/-- In the zero-margin limit the two thresholds agree at p=(1-X)/2. -/
theorem balanced {X b : ℝ} (xp : 0<X) :
    let p := (1-X)/2
    (2*b-1-X)*(X-p)/((1+X)/2-p)=(X-p)*((b-p)/(1/2-p)-2) := by
  dsimp
  rw [show (1+X)/2-(1-X)/2=X by ring,show 1/2-(1-X)/2=X/2 by ring]
  field_simp [ne_of_gt xp]
  <;> ring

#print axioms combine
#print axioms guard_nested
#print axioms active_vertical
#print axioms balanced
end BufferedPoleUnion
