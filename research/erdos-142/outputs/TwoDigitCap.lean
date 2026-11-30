import Mathlib.Tactic

namespace TwoDigitCap

/-- A cyclic cap given by integer representatives with no repeated residues. -/
def CyclicCap (p : ℤ) (S : Set ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, p ∣ a + c - 2*b → a = b

def IntegerCap (S : Set ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a+c = 2*b → a=b

/-- High digits can use different cyclic caps above different low digits.
The representatives for the output may be chosen on either side of p. -/
theorem fiber_union {p : ℤ} (hp : p ≠ 0) {S : Set ℤ} {F : ℤ → Set ℤ}
    (low : CyclicCap p S) (high : ∀ i ∈ S, CyclicCap p (F i)) :
    IntegerCap {z | ∃ i ∈ S, ∃ j ∈ F i, z = i + p*j} := by
  rintro _ ⟨a, ha, x, hx, rfl⟩ _ ⟨b, hb, y, hy, rfl⟩ _ ⟨c, hc, z, hz, rfl⟩ eq
  have hmod : p ∣ a+c-2*b := by
    refine ⟨2*y-x-z, ?_⟩
    linear_combination eq
  have hab := low a ha b hb c hc hmod
  have hcb := low c hc b hb a ha (by simpa [add_comm] using hmod)
  subst a
  subst c
  have hprod : p * (x+z-2*y) = 0 := by linear_combination eq
  have hzero := (mul_eq_zero.mp hprod).resolve_left hp
  have hxy := high b hb x hx y hy z hz (by rw [hzero]; exact dvd_zero p)
  rw [hxy]

#print axioms fiber_union
end TwoDigitCap
