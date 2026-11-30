import Std

namespace SmoothedShiftPeak

def points : List Nat := [0, 1, 3, 7, 8, 19, 33, 39, 41, 42, 44]
def shifts : List Nat := (List.range 52).map (· + 1)

def overlap (d : Nat) : Nat :=
  (points.filter fun x => points.contains ((x + d) % 53)).length

def profile : Array Nat := ((List.range 53).map overlap).toArray
def smoothed (d : Nat) : Nat :=
  ((List.range 53).map fun t => profile[t]! * profile[(t + d) % 53]!).sum

def properRows : List (Nat × Nat × Nat) :=
  points.flatMap fun x => points.flatMap fun y =>
    (points.filter fun z => decide (x ≠ y ∧ (x+z) % 53 = (2*y) % 53)).map fun z => (x,y,z)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem freeOfProgressions : properRows = [] := by decide
theorem rawPeaks : (shifts.filter fun d => decide (4 ≤ overlap d)) = [12,41] ∧
    overlap 12 = 4 ∧ overlap 41 = 4 := by decide
theorem smoothedPeaks : (shifts.filter fun d => decide (300 ≤ smoothed d)) = [14,39] ∧
    smoothed 14 = 300 ∧ smoothed 39 = 300 := by decide
theorem crossValues : smoothed 12 = 298 ∧ smoothed 41 = 298 ∧
    overlap 14 = 3 ∧ overlap 39 = 3 := by decide

#print axioms freeOfProgressions
#print axioms rawPeaks
#print axioms smoothedPeaks
#print axioms crossValues

namespace DensityWindow

def sites : List Nat := [0,1,3,4,11,14,31,33,36,37,40]
def counts : Array Nat := ((List.range 53).map fun d =>
  (sites.filter fun x => sites.contains ((x + d) % 53)).length).toArray
def agreement (d : Nat) : Nat :=
  ((List.range 53).map fun t => counts[t]! * counts[(t+d)%53]!).sum
def window (d a : Nat) : Nat :=
  ((List.range 17).filter fun j => sites.contains ((a + j*d) % 53)).length

theorem cap : (sites.all fun x => sites.all fun y => sites.all fun z =>
    decide (x = y ∨ (x+z)%53 ≠ (2*y)%53)) = true := by decide
theorem best : (shifts.filter fun d => decide (356 ≤ agreement d)) = [3,50] ∧
    agreement 3 = 356 ∧ agreement 50 = 356 := by decide
-- Integer rearrangement of H(d) - mean(H) ≥ (9/10)(356 - mean(H)).
theorem shortlist :
    (shifts.filter fun d => decide (9*53*356 + 11^4 ≤ 10*53*agreement d)) = [3,50] := by
  decide
theorem limitedWindows :
    ([3,50].all fun d => (List.range 53).all fun a => decide (window d a ≤ 5)) = true ∧
    window 3 51 = 5 := by decide
theorem otherWindow : window 10 40 = 7 := by decide

#print axioms cap
#print axioms best
#print axioms shortlist
#print axioms limitedWindows
#print axioms otherWindow

end DensityWindow
end SmoothedShiftPeak
