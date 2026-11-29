import Mathlib.Tactic
import Mathlib.Data.Finset.Prod

/-!
# A base-19 special case of a subproblem of Erdős #142

Take any nonempty subset of the positive integers obtained by adding one to a
length-`d` base-19 string with digits in `{0,1,2,4,5,7,8,9}`. The theorem
`base19_special_case` extracts a subset containing no nonconstant midpoint
triple and proves its size bound. The theorem `base19_chart` supplies the
one-color, zero-exception chart with constant three in the project's notation.

The finite covers are explicit witnesses. Lean checks their midpoint triples
and weighted coverage. Double counting selects a row without randomness.
Pairing successive digits works because adding two allowed digits produces
at most 18, so no carry crosses a base-19 digit boundary.
-/

namespace Base19

abbrev Row := ℕ × List ℕ

def weighted (rs : List Row) (f : List ℕ → ℕ) : ℕ :=
  (rs.map fun r => r.1 * f r.2).sum

def mass (rs : List Row) := weighted rs (fun _ => 1)

def atPoint (rs : List Row) (x : ℕ) := weighted rs (fun r => if x ∈ r then 1 else 0)

private theorem weighted_cons (r : Row) (rs : List Row) (f : List ℕ → ℕ) :
    weighted (r :: rs) f = r.1 * f r.2 + weighted rs f := by simp [weighted]

private theorem weighted_mono {rs : List Row} {f g : List ℕ → ℕ}
    (h : ∀ r ∈ rs, f r.2 ≤ g r.2) : weighted rs f ≤ weighted rs g := by
  induction rs with
  | nil => simp [weighted]
  | cons r rs ih =>
    simp only [weighted, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h r (by simp)))
      (ih (fun q hq => h q (by simp [hq])))

private theorem weighted_affine (rs : List Row) (f : List ℕ → ℕ) (a b : ℕ) :
    weighted rs (fun v => a * f v + b) = a * weighted rs f + b * mass rs := by
  induction rs with
  | nil => simp [weighted, mass]
  | cons r rs ih =>
    simp only [mass, weighted_cons] at ih ⊢
    rw [ih]
    ring

private theorem double_count (rs : List Row) (A : Finset ℕ) (f : ℕ → ℕ) :
    weighted rs (fun row => (A.filter (fun x => f x ∈ row)).card) =
      ∑ x ∈ A, atPoint rs (f x) := by
  induction rs with
  | nil => simp [weighted, atPoint]
  | cons r rs ih =>
    simp only [atPoint, weighted_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih, ← Finset.mul_sum]
    simp

private theorem choose_row (rs : List Row) (A : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ)
    (hm : 0 < mass rs) (h : ∀ x ∈ A, a * mass rs ≤ b * atPoint rs (f x)) :
    ∃ r ∈ rs, a * A.card ≤ b * (A.filter (fun x => f x ∈ r.2)).card := by
  classical
  by_contra! hn
  let counts := fun row : List ℕ => (A.filter (fun x => f x ∈ row)).card
  have hgap : weighted rs (fun row => b * counts row + 1) ≤
      weighted rs (fun _ => 0 * 1 + a * A.card) :=
    weighted_mono (fun r hr => by simpa [counts] using Nat.succ_le_of_lt (hn r hr))
  rw [weighted_affine, weighted_affine] at hgap
  simp only [one_mul, zero_mul, zero_add] at hgap
  have hs := Finset.sum_le_sum h
  rw [← Finset.mul_sum A _ b, ← double_count] at hs
  simp only [Finset.sum_const, smul_eq_mul] at hs
  dsimp [counts] at hgap
  have he : A.card * (a * mass rs) = a * A.card * mass rs := by ring
  omega

def apCheck (row : List ℕ) : Bool :=
  row.all fun x => row.all fun y =>
    decide (x = y) || decide (2*y < x) || !(row.contains (2*y-x))

private theorem row_rigid {row : List ℕ} (h : apCheck row = true)
    {x y z : ℕ} (hx : x ∈ row) (hy : y ∈ row) (hz : z ∈ row)
    (eqn : x + z = 2*y) : x = y := by
  have h1 := List.all_eq_true.mp h x hx
  have h2 := List.all_eq_true.mp h1 y hy
  by_contra hne
  have hge : ¬ 2*y < x := by omega
  have hsub : 2*y-x = z := by omega
  simp [hne, hge, hsub, hz] at h2

def digits : List ℕ := [0,1,2,4,5,7,8,9]
def pairs : List ℕ := digits.flatMap fun x => digits.map fun y => 19*x+y

def one : List Row := [
  (1, [2, 4, 5, 7]),
  (2, [0, 1, 5, 7, 8]),
  (1, [0, 4, 5, 9]),
  (1, [0, 2, 7, 9]),
  (2, [1, 2, 4, 8, 9])]

def twoPart0 : List Row := [
  (253, [0, 2, 8, 27, 38, 40, 45, 47, 77, 81, 83, 84, 96, 97, 99, 100, 133, 134, 140, 142, 157, 161, 175, 176, 178, 179]),
  (8901, [0, 2, 7, 9, 26, 38, 39, 46, 47, 77, 80, 81, 96, 99, 100, 103, 133, 135, 140, 142, 156, 157, 173, 175, 176, 178]),
  (10522, [1, 2, 4, 8, 19, 26, 27, 39, 40, 45, 47, 81, 84, 85, 97, 99, 104, 133, 137, 138, 140, 152, 156, 157, 173, 178, 180]),
  (2549, [2, 7, 8, 19, 26, 39, 42, 46, 47, 78, 80, 81, 83, 96, 97, 103, 133, 135, 138, 142, 156, 161, 171, 172, 176, 178])]

def twoPart4 : List Row := [
  (4374, [4, 5, 9, 19, 27, 38, 39, 42, 43, 76, 78, 83, 85, 100, 102, 103, 134, 135, 142, 154, 156, 159, 160, 171, 172, 175, 180]),
  (923, [1, 2, 4, 8, 9, 19, 28, 38, 40, 45, 46, 77, 80, 99, 100, 104, 133, 134, 137, 142, 157, 161, 171, 173, 176, 178]),
  (4246, [4, 7, 8, 19, 20, 27, 38, 39, 43, 45, 76, 77, 81, 84, 102, 104, 137, 138, 140, 152, 153, 156, 157, 171, 173, 179, 180]),
  (282, [0, 2, 8, 21, 26, 28, 38, 39, 43, 45, 46, 77, 80, 81, 104, 135, 137, 138, 142, 153, 159, 161, 173, 175, 178, 179])]

def twoPart8 : List Row := [
  (4190, [0, 2, 7, 8, 21, 27, 28, 38, 39, 43, 45, 80, 81, 85, 95, 96, 99, 104, 138, 140, 156, 157, 161, 173, 175, 178, 179]),
  (4585, [0, 1, 7, 8, 21, 28, 38, 40, 43, 47, 81, 83, 97, 99, 102, 103, 133, 135, 140, 142, 152, 153, 172, 175, 179, 180]),
  (4777, [0, 1, 4, 19, 21, 27, 28, 39, 40, 45, 47, 81, 84, 85, 97, 104, 133, 137, 153, 157, 159, 160, 171, 172, 176, 178, 179]),
  (4897, [0, 1, 4, 19, 21, 26, 27, 39, 45, 46, 76, 83, 84, 97, 102, 104, 134, 135, 137, 153, 154, 156, 160, 161, 176, 179, 180])]

def twoPart12 : List Row := [
  (682, [1, 4, 8, 9, 19, 21, 26, 27, 47, 76, 77, 83, 95, 96, 100, 102, 103, 134, 137, 141, 142, 152, 154, 160, 161, 175, 176]),
  (9444, [0, 1, 4, 5, 20, 21, 28, 43, 46, 47, 78, 80, 83, 84, 96, 97, 99, 103, 104, 133, 134, 137, 142, 153, 154, 157, 176, 179]),
  (4738, [2, 4, 5, 20, 21, 27, 28, 42, 43, 46, 47, 76, 78, 83, 85, 95, 96, 99, 133, 140, 141, 153, 157, 159, 175, 176, 179, 180]),
  (389, [4, 8, 9, 20, 21, 26, 27, 39, 40, 42, 47, 77, 78, 83, 95, 137, 138, 141, 153, 154, 156, 160, 161, 172, 173, 178, 180])]

def twoPart16 : List Row := [
  (4737, [5, 8, 9, 20, 21, 26, 27, 38, 39, 42, 77, 78, 83, 85, 100, 102, 103, 138, 141, 142, 152, 153, 159, 160, 171, 172, 175]),
  (634, [0, 2, 8, 23, 26, 28, 40, 45, 47, 76, 77, 81, 83, 84, 95, 96, 99, 100, 135, 137, 141, 156, 159, 161, 173, 176, 180]),
  (6544, [0, 2, 5, 9, 23, 26, 28, 38, 42, 45, 77, 78, 83, 96, 97, 100, 134, 137, 141, 153, 159, 160, 173, 175, 176, 180]),
  (3295, [1, 2, 4, 5, 19, 23, 28, 38, 39, 46, 47, 80, 84, 85, 97, 102, 133, 134, 138, 152, 154, 160, 161, 172, 173, 178, 180])]

def twoPart20 : List Row := [
  (10661, [1, 2, 5, 7, 19, 23, 28, 38, 40, 46, 47, 76, 77, 81, 84, 95, 99, 102, 137, 138, 141, 142, 154, 156, 159, 173, 178]),
  (4645, [0, 2, 8, 19, 23, 39, 40, 47, 81, 83, 84, 97, 99, 102, 103, 133, 135, 138, 142, 152, 153, 156, 161, 172, 176, 178]),
  (1749, [4, 5, 9, 19, 23, 28, 38, 39, 43, 45, 76, 83, 84, 100, 103, 134, 135, 137, 141, 142, 152, 153, 160, 173, 175, 176, 180]),
  (5441, [1, 2, 7, 9, 19, 23, 38, 40, 43, 47, 76, 80, 81, 83, 100, 103, 104, 134, 135, 140, 142, 152, 154, 171, 172, 178, 179])]

def twoPart24 : List Row := [
  (1785, [0, 2, 8, 9, 19, 23, 26, 39, 40, 42, 81, 85, 100, 102, 103, 134, 135, 140, 141, 152, 157, 159, 171, 172, 175, 176]),
  (344, [2, 7, 9, 21, 23, 26, 27, 42, 76, 83, 95, 97, 102, 104, 133, 134, 137, 138, 153, 154, 156, 160, 161, 176, 180]),
  (6580, [5, 8, 9, 21, 23, 26, 28, 40, 42, 45, 46, 77, 78, 80, 95, 96, 104, 140, 142, 153, 154, 159, 161, 172, 173, 175, 179]),
  (740, [4, 5, 8, 9, 21, 23, 39, 40, 45, 47, 77, 78, 80, 84, 95, 99, 102, 134, 138, 141, 154, 161, 171, 172, 176, 178, 179])]

def twoPart28 : List Row := [
  (217, [5, 20, 21, 23, 28, 39, 40, 42, 46, 47, 77, 78, 80, 84, 95, 102, 138, 141, 142, 152, 154, 159, 161, 173, 175, 178, 179]),
  (633, [2, 5, 20, 21, 23, 27, 28, 42, 43, 46, 47, 76, 80, 83, 85, 95, 97, 104, 134, 141, 154, 156, 157, 159, 172, 175, 176, 179]),
  (627, [2, 5, 20, 21, 23, 27, 42, 43, 46, 47, 76, 80, 83, 85, 95, 102, 134, 138, 141, 152, 154, 159, 171, 172, 176, 178, 179]),
  (3882, [5, 9, 20, 21, 23, 27, 28, 39, 40, 42, 43, 76, 78, 84, 95, 102, 137, 138, 142, 152, 153, 156, 157, 171, 173, 178, 180])]

def twoPart32 : List Row := [
  (6427, [5, 9, 20, 21, 23, 27, 28, 39, 40, 42, 46, 77, 80, 81, 84, 95, 102, 138, 154, 156, 160, 161, 172, 173, 175, 179, 180]),
  (12640, [4, 5, 8, 9, 20, 21, 23, 27, 39, 43, 76, 83, 85, 95, 100, 102, 103, 134, 135, 140, 141, 152, 154, 159, 160, 171, 172, 176]),
  (5596, [0, 2, 8, 24, 28, 38, 42, 45, 47, 77, 78, 80, 81, 96, 97, 99, 100, 133, 137, 140, 142, 157, 159, 171, 173, 179]),
  (7766, [1, 4, 9, 24, 26, 38, 40, 45, 46, 77, 78, 80, 84, 96, 97, 102, 104, 133, 135, 141, 157, 160, 161, 171, 172, 175, 176])]

def twoPart36 : List Row := [
  (487, [1, 2, 5, 7, 19, 24, 26, 27, 38, 39, 42, 78, 80, 85, 96, 103, 104, 135, 138, 140, 152, 157, 160, 161, 171, 175, 178]),
  (910, [2, 4, 8, 19, 24, 26, 27, 38, 42, 45, 47, 77, 78, 83, 85, 96, 104, 133, 134, 138, 153, 157, 159, 160, 171, 178, 179]),
  (3450, [1, 2, 4, 8, 9, 19, 24, 28, 38, 42, 43, 45, 100, 104, 135, 137, 138, 142, 152, 156, 159, 161, 171, 173, 178, 179]),
  (8327, [0, 4, 20, 24, 26, 42, 43, 46, 47, 76, 78, 81, 83, 96, 97, 99, 134, 135, 141, 153, 154, 159, 161, 175, 176, 179, 180])]

def twoPart40 : List Row := [
  (814, [0, 1, 4, 9, 20, 24, 26, 42, 45, 46, 76, 77, 85, 96, 97, 103, 104, 133, 135, 138, 142, 156, 157, 159, 171, 175, 178]),
  (278, [0, 2, 8, 9, 20, 24, 42, 77, 78, 83, 85, 97, 99, 102, 103, 133, 138, 140, 141, 153, 159, 160, 171, 172, 175, 176]),
  (4244, [4, 19, 20, 24, 26, 27, 39, 40, 42, 43, 77, 81, 83, 84, 95, 97, 104, 133, 137, 156, 157, 160, 161, 172, 173, 178, 180]),
  (2993, [4, 19, 20, 24, 26, 27, 38, 39, 43, 45, 46, 76, 77, 81, 83, 96, 97, 104, 137, 141, 152, 157, 159, 171, 176, 179, 180])]

def twoPart44 : List Row := [
  (608, [2, 7, 8, 19, 20, 24, 39, 45, 47, 77, 80, 84, 85, 95, 97, 100, 104, 133, 137, 138, 142, 154, 156, 157, 159, 173, 178]),
  (18185, [0, 1, 5, 7, 8, 19, 20, 24, 26, 27, 42, 78, 85, 95, 96, 100, 102, 103, 133, 134, 138, 140, 141, 152, 153, 160, 161, 175]),
  (1750, [1, 7, 9, 21, 24, 28, 38, 40, 45, 46, 76, 77, 80, 97, 100, 104, 135, 137, 140, 142, 152, 157, 161, 171, 175, 178]),
  (11435, [1, 7, 9, 21, 24, 28, 38, 40, 45, 46, 77, 78, 80, 84, 95, 99, 100, 137, 138, 142, 156, 157, 171, 173, 178, 180])]

def twoPart48 : List Row := [
  (104, [2, 23, 24, 27, 28, 38, 42, 45, 47, 76, 77, 83, 85, 97, 99, 104, 133, 134, 137, 154, 157, 159, 172, 176, 178, 179]),
  (2072, [4, 23, 24, 26, 38, 39, 43, 45, 46, 76, 77, 81, 83, 84, 100, 104, 134, 135, 137, 141, 152, 159, 160, 171, 172, 175, 180]),
  (723, [4, 5, 23, 24, 27, 39, 40, 46, 47, 77, 78, 80, 84, 85, 95, 96, 102, 104, 134, 135, 138, 154, 159, 160, 171, 176, 178, 179]),
  (208, [2, 4, 5, 7, 19, 23, 24, 38, 45, 76, 77, 81, 84, 95, 100, 103, 134, 137, 141, 142, 153, 154, 159, 175, 178, 180])]

def twoPart52 : List Row := [
  (896, [1, 2, 7, 9, 19, 23, 24, 26, 38, 42, 76, 78, 85, 96, 100, 102, 103, 138, 140, 152, 153, 157, 159, 160, 171, 172, 179]),
  (4006, [0, 2, 7, 20, 23, 24, 27, 42, 43, 45, 76, 80, 85, 95, 97, 100, 104, 134, 135, 141, 142, 154, 156, 159, 161, 172, 179]),
  (1660, [4, 8, 20, 23, 24, 39, 43, 45, 76, 77, 81, 83, 84, 97, 104, 135, 137, 140, 141, 152, 153, 159, 161, 172, 175, 179, 180]),
  (7485, [2, 7, 9, 19, 20, 23, 24, 40, 42, 43, 45, 76, 80, 85, 103, 104, 134, 135, 152, 154, 159, 160, 171, 172, 176, 178, 179])]

def twoPart56 : List Row := [
  (1211, [21, 23, 24, 26, 39, 40, 42, 46, 47, 77, 78, 80, 84, 85, 95, 102, 103, 138, 140, 141, 152, 153, 161, 171, 172, 175, 176]),
  (193, [5, 21, 23, 24, 26, 39, 40, 42, 76, 77, 84, 85, 95, 103, 134, 135, 138, 140, 152, 154, 160, 161, 171, 172, 176, 178, 179]),
  (2166, [7, 21, 23, 24, 28, 38, 40, 45, 46, 76, 77, 80, 81, 95, 99, 102, 104, 142, 154, 156, 157, 161, 171, 173, 178, 179]),
  (75, [0, 2, 5, 7, 21, 23, 24, 28, 45, 47, 80, 84, 96, 97, 99, 100, 133, 135, 141, 142, 154, 156, 157, 159, 178, 180])]

def twoPart60 : List Row := [
  (5875, [0, 2, 7, 8, 21, 23, 24, 28, 43, 47, 76, 80, 83, 85, 96, 97, 99, 103, 133, 135, 140, 141, 154, 157, 161, 172, 180]),
  (3069, [0, 2, 7, 8, 21, 23, 24, 26, 43, 76, 77, 83, 85, 95, 99, 100, 104, 137, 138, 153, 156, 160, 161, 171, 173, 178, 180]),
  (579, [4, 20, 21, 23, 24, 39, 40, 45, 46, 80, 83, 84, 95, 97, 104, 133, 134, 141, 152, 153, 159, 161, 175, 176, 179, 180]),
  (2850, [0, 4, 5, 7, 20, 21, 23, 24, 47, 76, 81, 84, 85, 96, 97, 99, 103, 104, 134, 135, 137, 153, 154, 156, 160, 176, 179, 180])]

def two : List Row := twoPart0 ++ twoPart4 ++ twoPart8 ++ twoPart12 ++ twoPart16 ++ twoPart20 ++ twoPart24 ++ twoPart28 ++ twoPart32 ++ twoPart36 ++ twoPart40 ++ twoPart44 ++ twoPart48 ++ twoPart52 ++ twoPart56 ++ twoPart60


private theorem twoPart0_rigid : twoPart0.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart4_rigid : twoPart4.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart8_rigid : twoPart8.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart12_rigid : twoPart12.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart16_rigid : twoPart16.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart20_rigid : twoPart20.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart24_rigid : twoPart24.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart28_rigid : twoPart28.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart32_rigid : twoPart32.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart36_rigid : twoPart36.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart40_rigid : twoPart40.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart44_rigid : twoPart44.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart48_rigid : twoPart48.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart52_rigid : twoPart52.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart56_rigid : twoPart56.all (fun r => apCheck r.2) = true := by decide
private theorem twoPart60_rigid : twoPart60.all (fun r => apCheck r.2) = true := by decide

set_option maxHeartbeats 8000000 in
private theorem one_rigid : one.all (fun r => apCheck r.2) = true := by decide
set_option maxHeartbeats 8000000 in
private theorem two_rigid : two.all (fun r => apCheck r.2) = true := by
  simp only [two, List.all_append, twoPart0_rigid, twoPart4_rigid, twoPart8_rigid, twoPart12_rigid, twoPart16_rigid, twoPart20_rigid, twoPart24_rigid, twoPart28_rigid, twoPart32_rigid, twoPart36_rigid, twoPart40_rigid, twoPart44_rigid, twoPart48_rigid, twoPart52_rigid, twoPart56_rigid, twoPart60_rigid, Bool.and_self]
private theorem one_mass : 0 < mass one := by decide
private theorem two_mass : 0 < mass two := by decide
set_option maxHeartbeats 8000000 in
private theorem one_covers :
    digits.all (fun x => decide (4 * mass one ≤ 7 * atPoint one x)) = true := by decide
set_option maxHeartbeats 8000000 in
private theorem two_covers :
    pairs.all (fun x => decide (8 * mass two ≤ 19 * atPoint two x)) = true := by
  have hm : mass two = 237348 := by decide
  rw [hm]
  decide


/-- All unshifted digit strings, grouped into pairs starting at the units digit. -/
def words : ℕ → Finset ℕ
  | 0 => {0}
  | 1 => digits.toFinset
  | d+2 => ((words d) ×ˢ pairs.toFinset).image (fun p => 361*p.1+p.2)

def numerator : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | d+2 => 8 * numerator d

def denominator : ℕ → ℕ
  | 0 => 1
  | 1 => 7
  | d+2 => 19 * denominator d

private theorem pair_bound {v : ℕ} (h : v ∈ pairs) : v ≤ 180 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show pairs.all (fun x => decide (x ≤ 180)) = true by decide) v h)

private theorem split_word {d v : ℕ} (h : v ∈ words (d+2)) :
    v / 361 ∈ words d ∧ v % 361 ∈ pairs := by
  obtain ⟨⟨u,l⟩, hm, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hu, hl⟩ := Finset.mem_product.mp hm
  have hl' : l ∈ pairs := List.mem_toFinset.mp hl
  have small := pair_bound hl'
  have e1 : (361*u+l)/361 = u := by omega
  have e2 : (361*u+l)%361 = l := by omega
  change (361*u+l)/361 ∈ words d ∧ (361*u+l)%361 ∈ pairs
  simpa only [e1, e2] using And.intro hu hl'

private theorem words_card : ∀ d, (words d).card ≤ 8^d
  | 0 => by simp [words]
  | 1 => by decide
  | d+2 => by
    have hp : pairs.toFinset.card = 64 := by decide
    calc
      (words (d+2)).card ≤ ((words d) ×ˢ pairs.toFinset).card := Finset.card_image_le
      _ = (words d).card * 64 := by rw [Finset.card_product, hp]
      _ ≤ 8^d * 64 := Nat.mul_le_mul_right _ (words_card d)
      _ = 8^(d+2) := by ring

private theorem select_block (rows : List Row) (values : List ℕ)
    (a b : ℕ) (positive : 0 < mass rows)
    (covered : values.all (fun x => decide (a*mass rows ≤ b*atPoint rows x)) = true)
    (rigid : rows.all (fun r => apCheck r.2) = true)
    (A : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ A, f x ∈ values) :
    ∃ B ⊆ A, a*A.card ≤ b*B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, f x + f z = 2*f y → f x = f y := by
  obtain ⟨r,hr,hsize⟩ := choose_row rows A f a b positive
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp covered _ (hf x hx)))
  refine ⟨A.filter (fun x => f x ∈ r.2), Finset.filter_subset _ _, hsize, ?_⟩
  intro x hx y hy z hz he
  exact row_rigid (List.all_eq_true.mp rigid _ hr)
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 he

private theorem extract : ∀ (d : ℕ) (A : Finset ℕ) (f : ℕ → ℕ),
    (∀ x ∈ A, f x ∈ words d) →
    ∃ B ⊆ A, numerator d * A.card ≤ denominator d * B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, f x + f z = 2*f y → f x = f y
  | 0, A, f, hf => by
    refine ⟨A, Finset.Subset.rfl, by simp [numerator, denominator], ?_⟩
    intro x hx y hy z hz he
    have ex : f x = 0 := by simpa [words] using hf x hx
    have ey : f y = 0 := by simpa [words] using hf y hy
    exact ex.trans ey.symm
  | 1, A, f, hf => select_block one digits 4 7 one_mass one_covers one_rigid A f
      (fun x hx => List.mem_toFinset.mp (hf x hx))
  | d+2, A, f, hf => by
    obtain ⟨D,hDA,hD,low⟩ := select_block two pairs 8 19 two_mass two_covers two_rigid A
      (fun x => f x % 361) (fun x hx => (split_word (hf x hx)).2)
    obtain ⟨B,hBD,hB,high⟩ := extract d D (fun x => f x / 361)
      (fun x hx => (split_word (hf x (hDA hx))).1)
    refine ⟨B, hBD.trans hDA, ?_, ?_⟩
    · change (8*numerator d)*A.card ≤ (19*denominator d)*B.card
      calc
        _ = numerator d * (8*A.card) := by ring
        _ ≤ numerator d * (19*D.card) := Nat.mul_le_mul_left _ hD
        _ = 19 * (numerator d * D.card) := by ring
        _ ≤ 19 * (denominator d * B.card) := Nat.mul_le_mul_left _ hB
        _ = _ := by ring
    · intro x hx y hy z hz he
      have small (v) (hv : v ∈ B) := pair_bound (split_word (hf v (hDA (hBD hv)))).2
      have sx := small x hx
      have sy := small y hy
      have sz := small z hz
      have hlow : f x % 361 + f z % 361 = 2*(f y % 361) := by omega
      have hhigh : f x / 361 + f z / 361 = 2*(f y / 361) := by omega
      have el := low x (hBD hx) y (hBD hy) z (hBD hz) hlow
      have eh := high x hx y hy z hz hhigh
      omega

private theorem num_pos : ∀ d, 0 < numerator d
  | 0 => by decide
  | 1 => by decide
  | d+2 => Nat.mul_pos (by decide) (num_pos d)

private theorem scale : ∀ d, 2*8^d*(denominator d)^2 ≤ 3*19^d*(numerator d)^2
  | 0 => by decide
  | 1 => by decide
  | d+2 => by
    change 2*8^(d+2)*(19*denominator d)^2 ≤ 3*19^(d+2)*(8*numerator d)^2
    calc
      _ = 23104 * (2*8^d*(denominator d)^2) := by ring
      _ ≤ 23104 * (3*19^d*(numerator d)^2) := Nat.mul_le_mul_left _ (scale d)
      _ = _ := by ring

/-- The base-19 special case, for arbitrary subsets in every dimension. -/
theorem base19_special_case (d : ℕ) (A : Finset ℕ)
    (hA : A ⊆ (words d).image (fun x => x+1)) (hne : A.Nonempty) :
    ∃ B ⊆ A, B.Nonempty ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=2*y → x=y) ∧
      A.card^3 ≤ 3*((19^d+1)/2)*B.card^2 := by
  let N := (19^d+1)/2
  have posx (x) (hx : x ∈ A) : 0 < x ∧ x-1 ∈ words d := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hA hx)
    simpa using And.intro (Nat.zero_lt_succ v) hv
  obtain ⟨B,hBA,hsize,hfree⟩ := extract d A (fun x => x-1) (fun x hx => (posx x hx).2)
  have hp := num_pos d
  have hp2 := Nat.pow_pos hp (n := 2)
  have hApos := Finset.card_pos.mpr hne
  have hbne : B.Nonempty := by
    by_contra! h
    have hzero : B.card = 0 := by simp [h]
    rw [hzero, Nat.mul_zero] at hsize
    exact (Nat.not_lt_of_ge hsize) (Nat.mul_pos hp hApos)
  refine ⟨B,hBA,hbne,?_,?_⟩
  · intro x hx y hy z hz he
    have ex := (posx x (hBA hx)).1
    have ey := (posx y (hBA hy)).1
    have ez := (posx z (hBA hz)).1
    have eqn := hfree x hx y hy z hz (by omega)
    omega
  · have hac : A.card ≤ 8^d :=
      (Finset.card_le_card hA).trans (Finset.card_image_le.trans (words_card d))
    have hN : 19^d ≤ 2*N := by dsimp [N]; omega
    have hbound : 2*(A.card*(denominator d)^2) ≤ 2*(3*N*(numerator d)^2) := by
      calc
        _ = (2*A.card)*(denominator d)^2 := by ring
        _ ≤ (2*8^d)*(denominator d)^2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hac)
        _ ≤ 3*19^d*(numerator d)^2 := scale d
        _ ≤ 3*(2*N)*(numerator d)^2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
        _ = _ := by ring
    have hbound' : A.card*(denominator d)^2 ≤ 3*N*(numerator d)^2 := by omega
    have hsquare := Nat.pow_le_pow_left hsize 2
    have result : A.card^3*(numerator d)^2 ≤ (3*N*B.card^2)*(numerator d)^2 := by
      calc
        _ = A.card*(numerator d*A.card)^2 := by ring
        _ ≤ A.card*(denominator d*B.card)^2 := Nat.mul_le_mul_left _ hsquare
        _ = (A.card*(denominator d)^2)*B.card^2 := by ring
        _ ≤ (3*N*(numerator d)^2)*B.card^2 := Nat.mul_le_mul_right _ hbound'
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right result hp2

/-- The project's chart conclusion restricted to the digit family above. -/
theorem base19_chart (d : ℕ) (A : Finset ℕ)
    (hA : A ⊆ (words d).image (fun x => x+1)) (hne : A.Nonempty) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B →
        c a = c (a+t) → c (a+t) = c (a+2*t) → (a,t) ∈ E) ∧
      A.card^3*q^2*(B.card+E.card) ≤ 3*((19^d+1)/2)*B.card^3 := by
  obtain ⟨B, hBA, hB, hf, hc⟩ := base19_special_case d A hA hne
  refine ⟨B, hBA, hB, 1, fun _ => 0, ∅, ?_, ?_⟩
  · intro a t ht h1 h2 h3 _ _
    have eqn := hf a h1 (a+t) h2 (a+2*t) h3 (by omega)
    omega
  · simp only [one_pow, mul_one, Finset.card_empty, add_zero]
    calc
      _ ≤ (3*((19^d+1)/2)*B.card^2)*B.card := Nat.mul_le_mul_right _ hc
      _ = _ := by ring

#print axioms base19_special_case
#print axioms base19_chart

end Base19
