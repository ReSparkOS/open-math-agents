import IntegerHomometrySeed
import Mathlib.Data.Finset.NAry

/-! Kernel checks of the two carry counts for the radix-45 homometric seed. -/
namespace IntegerHomometryRadix
open Finset IntegerHomometrySeed

def sumset (A B : Finset ℤ) : Finset ℤ := image₂ (·+·) A B

def jfold (A : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | j+1 => sumset (jfold A j) A

/-- A set H in [0,89] has at most two representatives per residue modulo 45.
Each pair is counted by its smaller representative in the intersection below. -/
def row (H : Finset ℤ) : ℕ × ℕ :=
  let doubles := (H.filter (fun v => v+45∈H)).card
  (H.card-2*doubles,doubles)

def matrix (H : Finset ℤ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (row H,row (sumset H {0,1}))

set_option maxRecDepth 12000 in
theorem carry_one : matrix (jfold P 1)=((9,0),(15,0)) ∧
    matrix (jfold Q 1)=((9,0),(15,0)) := by decide

set_option maxRecDepth 12000 in
theorem carry_two : matrix (jfold P 2)=((35,0),(40,1)) ∧
    matrix (jfold Q 2)=((35,0),(40,1)) := by decide

set_option maxRecDepth 12000 in
theorem carry_three : matrix (jfold P 3)=((27,18),(23,22)) ∧
    matrix (jfold Q 3)=((27,18),(23,22)) := by decide

set_option maxRecDepth 12000 in
theorem carry_four : matrix (jfold P 4)=((3,42),(0,45)) ∧
    matrix (jfold Q 4)=((3,42),(0,45)) := by decide

#print axioms carry_one
#print axioms carry_two
#print axioms carry_three
#print axioms carry_four
end IntegerHomometryRadix
