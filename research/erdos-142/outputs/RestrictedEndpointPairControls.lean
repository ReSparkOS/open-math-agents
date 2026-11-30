import Std

namespace RestrictedEndpointPairControls

def evenSet : List Nat := [0, 4, 5, 7, 13, 15, 16, 20]
def oddSet : List Nat := [1, 3, 4, 8, 12, 16, 17, 19]

def insertSum (s : Nat) : List Nat → List Nat
  | [] => [s]
  | h :: t => if s ≤ h then s :: h :: t else h :: insertSum s t

/-- Each unordered pair of distinct entries contributes its sum once. -/
def sortedEndpointSums (a : List Nat) : List Nat :=
  (a.flatMap fun x => (a.filter fun z => x < z).map fun z => x + z).foldr insertSum []

/-- Every increasing progression is reported with its actual middle entry. -/
def increasingTriples (a : List Nat) : List (Nat × Nat × Nat) :=
  a.flatMap fun x => a.flatMap fun y =>
    (a.filter fun z => decide (x < y ∧ y < z ∧ x + z = 2 * y)).map fun z => (x, y, z)

set_option maxRecDepth 10000 in
theorem sameEndpointSums : sortedEndpointSums evenSet = sortedEndpointSums oddSet := by
  decide

set_option maxRecDepth 10000 in
theorem firstHasNoProgressions : increasingTriples evenSet = [] := by
  decide

set_option maxRecDepth 10000 in
theorem secondHasTwoProgressions :
    increasingTriples oddSet = [(4, 8, 12), (8, 12, 16)] := by
  decide

#print axioms sameEndpointSums
#print axioms firstHasNoProgressions
#print axioms secondHasTwoProgressions

end RestrictedEndpointPairControls
