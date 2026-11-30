import Mathlib.Tactic

namespace SharedAnchorHoles

def IsCap (A : Set ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = y

/-- Across any two placements, reflection would complete a progression. -/
theorem reflected_hole {A C R : Set ℤ} (cap : IsCap A)
    (hcA : C ⊆ A) (hrA : R ⊆ A) (sep : ∀ z ∈ C, z ∉ R)
    {a c r t u v : ℤ} (anchor : a = 2*c-r+t)
    (hc : c+u ∈ C) (hr : r+2*v ∈ R) :
    a-t+2*(u-v) ∉ A := by
  intro hit
  have h := cap (r+2*v) (hrA hr) (c+u) (hcA hc) _ hit (by omega)
  exact sep _ hc (h ▸ hr)

def Tag (k : ℤ) : Prop := k = 0 ∨ k = 4 ∨ k = 9

theorem tag_residual {x y z : ℤ} (hx : Tag x) (hy : Tag y) (hz : Tag z) :
    ((x+z-2*y) % 32 = 0 → x = y ∧ y = z) ∧
    ((x+z-2*y) % 32 = 1 → y = 4 ∧ ((x = 0 ∧ z = 9) ∨ (x = 9 ∧ z = 0))) := by
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rcases hz with hz | hz | hz <;> subst x <;> subst y <;> subst z <;> decide

#print axioms reflected_hole
#print axioms tag_residual

end SharedAnchorHoles
