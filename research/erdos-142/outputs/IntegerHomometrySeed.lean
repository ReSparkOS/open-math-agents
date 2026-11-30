import Mathlib.Tactic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Finset.Prod

/-! Integer homometric alphabets. All computations use kernel reduction. -/
namespace IntegerHomometrySeed
open Finset

def P : Finset ℤ := {0,1,3,12,13,15,19,20,22}
def Q : Finset ℤ := {0,1,3,7,8,10,19,20,22}

/-- The multiplicity of a signed difference counts its ordered representations. -/
def differences (A : Finset ℤ) : Multiset ℤ :=
  (A ×ˢ A).val.map (fun p => p.1-p.2)

theorem same_differences : differences P = differences Q := by decide

theorem same_difference_count (d : ℤ) :
    (differences P).count d = (differences Q).count d := by rw [same_differences]

/-- The pair (x,y) denotes the increasing ordinary progression x,y,2y-x. -/
def progressions (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => p.1<p.2 ∧ 2*p.2-p.1∈A)

theorem P_empty : progressions P = ∅ := by decide
theorem Q_two : progressions Q = {(0,10),(1,10)} := by decide

theorem different_midpoints :
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x+z=2*y → x=y ∧ y=z) ∧
    0∈Q ∧ 10∈Q ∧ 20∈Q ∧ (0:ℤ)+20=2*10 := by decide

theorem sizes : P.card=9 ∧ Q.card=9 := by decide

#print axioms same_difference_count
#print axioms P_empty
#print axioms Q_two
#print axioms different_midpoints
end IntegerHomometrySeed
