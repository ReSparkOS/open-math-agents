import Mathlib.Tactic

/-! The normalized real representatives of the two open arcs are (0,b)
and (1/2,1-b). A modular midpoint is expressed by an integral carry. -/
namespace TwoArcHeight
noncomputable section

def offset (i : Bool) : ℝ := if i then 1/2 else 0
def width (b : ℝ) (i : Bool) : ℝ := if i then 1/2-b else b
def position (i : Bool) (a : ℝ) : ℝ := a + offset i
def height (a : ℝ) : ℝ := 8*(1/2-a)^2

theorem squared_gap {b a m c : ℝ} (i j k : Bool)
    (hb : 0 < b ∧ b < 1/2)
    (ha : 0 < a ∧ a < width b i) (hm : 0 < m ∧ m < width b j)
    (hc : 0 < c ∧ c < width b k) (n : ℤ)
    (mid : position i a + position k c - 2 * position j m = (n : ℝ)) :
    (position i a - position k c)^2 ≤ height a + height c - 2*height m := by
  have in_unit {u : ℝ} {tag : Bool} (h : 0 < u ∧ u < width b tag) :
      0 < position tag u ∧ position tag u < 1 := by
    cases tag <;> simp [position, offset, width] at * <;> constructor <;> linarith
  have A := in_unit ha
  have M := in_unit hm
  have C := in_unit hc
  have left : (-2 : ℝ) < n := by linarith
  have right : (n : ℝ) < 2 := by linarith
  have ln : (-2 : ℤ) < n := by exact_mod_cast left
  have rn : n < (2 : ℤ) := by exact_mod_cast right
  have choices : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  by_cases same : i = k
  · subst k
    have mid' : 2*m = a+c := by
      cases i <;> cases j <;> rcases choices with h | h | h <;>
        simp [position, offset, width, h] at ha hm hc mid <;> linarith
    have mval : m = (a+c)/2 := by linarith
    rw [mval]
    simp only [height,position]
    nlinarith [sq_nonneg (a-c)]
  · have mids : 2*m = a+c+1/2 ∧ a+c < 1/2 := by
      cases i <;> cases j <;> cases k <;> simp at same <;>
        rcases choices with h | h | h <;>
        simp [position, offset, width, h] at ha hm hc mid <;> constructor <;> linarith
    have mval : m = (a+c)/2+1/4 := by linarith [mids.1]
    have d1 : 0 ≤ 1-(position i a - position k c) := by linarith
    have d2 : 0 ≤ 1+(position i a - position k c) := by linarith
    have dist : (position i a - position k c)^2 ≤ 1 := by
      nlinarith [mul_nonneg d1 d2]
    apply le_trans dist
    rw [mval]
    simp only [height]
    nlinarith [sq_nonneg (a-c), mids.2]

theorem cap {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2) :
    0 ≤ height a ∧ height a ≤ 2 := by
  constructor
  · dsimp [height]; positivity
  · dsimp [height]; nlinarith [mul_nonneg lo (show 0 ≤ 1-a by linarith)]

#print axioms squared_gap
#print axioms cap
end
end TwoArcHeight
