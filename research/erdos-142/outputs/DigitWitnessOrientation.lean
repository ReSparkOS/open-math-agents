import Mathlib.Tactic

/-! Exact tests on mixed-radix supports of progression-detecting tensors.
The coefficient field plays no role in these combinatorial statements. -/
namespace DigitWitnessOrientation

/-- Three integer entries in any order, with the constant triple allowed. -/
def AnyMidpoint (x y z : ℤ) : Prop :=
  x + z = 2*y ∨ x + y = 2*z ∨ y + z = 2*x

/-- The support of the ordinary ordered progression equation is an antichain
for the order that increases the endpoints and decreases the middle. -/
theorem ordered_antichain {x y z u v w : ℤ} (h : x+z = 2*y) (g : u+w = 2*v)
    (hx : x ≤ u) (hy : v ≤ y) (hz : z ≤ w) : x=u ∧ y=v ∧ z=w := by omega

private theorem word_lt {B x y a b : ℤ} (hB : 0 < B) (h : x < y)
    (ha : a < B) (hb : 0 ≤ b) : B*x + a < B*y + b := by
  have hi : x+1 ≤ y := by omega
  have hprod := mul_le_mul_of_nonneg_left hi hB.le
  linarith [show B*(x+1) = B*x+B by ring]

/-- If the high column is a nonconstant progression in increasing order,
its middle slot is the only possible middle of the concatenated words.
The low block can contain arbitrary legal digits and carries. -/
theorem two_block_iff {B x y z a b c : ℤ} (hB : 0 < B)
    (hxy : x < y) (hyz : y < z) (hh : x+z=2*y)
    (ha : 0 ≤ a ∧ a < B) (hb : 0 ≤ b ∧ b < B) (hc : 0 ≤ c ∧ c < B) :
    AnyMidpoint (B*x+a) (B*y+b) (B*z+c) ↔ a+c=2*b := by
  have h₁ := word_lt hB hxy ha.2 hb.1
  have h₂ := word_lt hB hyz hb.2 hc.1
  have scale : B*x+B*z=2*(B*y) := by linear_combination B*hh
  constructor
  · rintro (h | h | h) <;> omega
  · intro h
    left
    omega

/-- A nonconstant low word with either different choice of middle gives a
specific three-integer progression-free counterexample to a product support. -/
theorem conflicting_columns {B x y z a b c : ℤ} (hB : 0 < B)
    (hxy : x < y) (hyz : y < z) (hh : x+z=2*y)
    (ha : 0 ≤ a ∧ a < B) (hb : 0 ≤ b ∧ b < B) (hc : 0 ≤ c ∧ c < B)
    (different : a+b=2*c ∨ b+c=2*a) (nonconstant : a≠b) :
    ¬AnyMidpoint (B*x+a) (B*y+b) (B*z+c) := by
  intro h
  have same := (two_block_iff hB hxy hyz hh ha hb hc).mp h
  rcases different with h | h <;> omega

/-- The three encoded integers from high digits (0,1,2) and low digits
(0,2,1) already expose the conflict in ordinary radix three. -/
example : ¬AnyMidpoint 0 5 7 := by norm_num [AnyMidpoint]

#print axioms ordered_antichain
#print axioms two_block_iff
#print axioms conflicting_columns
end DigitWitnessOrientation
