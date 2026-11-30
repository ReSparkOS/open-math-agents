import Mathlib.Tactic

/-! The subscripts below are names of sites from two modular examples.
The assigned values and the addition equations in both lemmas are in ℤ. -/
namespace PropagatedAdditionRows

/-- Six addition rows with sites indexed by residues modulo eleven. -/
theorem six_rows (x y z : ℕ → ℤ)
    (h1 : x 3 + y 10 = z 2) (h2 : x 4 + y 10 = z 3)
    (h3 : x 10 + y 3 = z 2) (h4 : x 10 + y 4 = z 3)
    (h5 : x 4 + y 4 = z 8) (h6 : x 5 + y 3 = z 8) :
    x 3 + x 5 = 2 * x 4 := by omega

/-- Eight addition rows with sites indexed by residues modulo seven. -/
theorem eight_rows (x y z : ℕ → ℤ)
    (h1 : x 0 + y 2 = z 2) (h2 : x 0 + y 4 = z 4)
    (h3 : x 2 + y 0 = z 2) (h4 : x 3 + y 2 = z 5)
    (h5 : x 4 + y 0 = z 4) (h6 : x 4 + y 6 = z 3)
    (h7 : x 6 + y 4 = z 3) (h8 : x 6 + y 6 = z 5) :
    x 2 + x 3 = 2 * x 6 := by omega

#print axioms six_rows
#print axioms eight_rows

end PropagatedAdditionRows
