import Mathlib.Tactic

namespace MidpointDigitSeparation

/-- If the whole midpoint identity holds, its signed carry stays in {-1,0,1}. -/
theorem genuine_step (u v w c t : ℤ) (hu : 0 ≤ u ∧ u < 16)
    (hv : 0 ≤ v ∧ v < 16) (hw : 0 ≤ w ∧ w < 16)
    (hc : -1 ≤ c ∧ c ≤ 1) (step : u+w-2*v+c=16*t) :
    (-1 ≤ t ∧ t ≤ 1) ∧
    ((u+w-2*v)%16=0 ∨ (u+w-2*v)%16=1 ∨ (u+w-2*v)%16=15) := by omega

/-- Central digits of the actual nonzero residual force a rejected digit. -/
theorem reject_step (u v w c t d : ℤ) (hc : -2 ≤ c ∧ c ≤ 1)
    (hd : 3 ≤ d ∧ d ≤ 12) (step : u+w-2*v+c=d+16*t) :
    2 ≤ (u+w-2*v)%16 ∧ (u+w-2*v)%16 ≤ 14 := by omega

def tagged (i : ℤ) : Prop := i=0 ∨ i=4 ∨ i=9

theorem tag_zero (i j k : ℤ) (hi : tagged i) (hj : tagged j) (hk : tagged k)
    (h : (i+k-2*j)%256=0) : i=j ∧ j=k := by
  unfold tagged at *; omega

theorem tag_one (i j k : ℤ) (hi : tagged i) (hj : tagged j) (hk : tagged k)
    (h : (i+k-2*j)%256=1) : j=4 ∧ ((i=0 ∧ k=9) ∨ (i=9 ∧ k=0)) := by
  unfold tagged at *; omega

#print axioms genuine_step
#print axioms reject_step
#print axioms tag_zero
#print axioms tag_one
end MidpointDigitSeparation
