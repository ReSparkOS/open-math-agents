import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-! A local integer lemma for alternating walks with two different step lengths. -/
namespace AlternatingCapPaths

def step (d x y : ℤ) : Prop := y=x+d ∨ y=x-d

def four (p q r s : ℤ) : Finset ℤ := {p,q,r,s}
def corners (t d e : ℤ) : Finset ℤ := four t (t+d) (t+e) (t+d+e)

theorem corners_card {t d e : ℤ} (hd : 0<d) (he : 0<e) (hne : d≠e) :
    (corners t d e).card=4 := by
  unfold corners four
  have h₁ : t ≠ t+d := by omega
  have h₂ : t ≠ t+e := by omega
  have h₃ : t ≠ t+d+e := by omega
  have h₄ : t+d ≠ t+e := by omega
  have h₅ : t+d ≠ t+d+e := by omega
  have h₆ : t+e ≠ t+d+e := by omega
  simp [h₁,h₂,h₃,h₄,h₅,h₆]

private theorem opposite {d p q r s : ℤ}
    (h : step d p q) (j : step d r s) (ne : s-r≠q-p) : p+r=q+s := by
  rcases h with h|h <;> rcases j with j|j <;> omega

private theorem rectangle {d e p q r s : ℤ} (h : step d p q) (j : step e q r)
    (op : p+r=q+s) : ∃ t, four p q r s=corners t d e := by
  rcases h with h|h <;> rcases j with j|j
  · refine ⟨p,?_⟩; ext x; simp [four,corners]; omega
  · refine ⟨s,?_⟩; ext x; simp [four,corners]; omega
  · refine ⟨q,?_⟩; ext x; simp [four,corners]; omega
  · refine ⟨r,?_⟩; ext x; simp [four,corners]; omega

/-- Same signs at the corresponding steps give a genuine progression at indices
0,2,4. A sign reversal closes a square on the first or last three edges. -/
theorem classify {d e p₀ p₁ p₂ p₃ p₄ : ℤ} (hd : 0<d) (he : 0<e) (hne : d≠e)
    (s₁ : step d p₀ p₁) (s₂ : step e p₁ p₂)
    (s₃ : step d p₂ p₃) (s₄ : step e p₃ p₄) :
    (p₃-p₂=p₁-p₀ ∧ p₄-p₃=p₂-p₁ ∧ p₀+p₄=p₂+p₂ ∧ p₀≠p₂) ∨
    (p₃-p₂= -(p₁-p₀) ∧ ∃ t, four p₀ p₁ p₂ p₃=corners t d e) ∨
    (p₄-p₃= -(p₂-p₁) ∧ ∃ t, four p₁ p₂ p₃ p₄=corners t d e) := by
  by_cases f : p₃-p₂=p₁-p₀
  · by_cases g : p₄-p₃=p₂-p₁
    · left; refine ⟨f,g,by omega,?_⟩
      rcases s₁ with h|h <;> rcases s₂ with j|j <;> omega
    · right; right
      have op := opposite s₂ s₄ g
      obtain ⟨t,rect⟩ := rectangle s₂ s₃ op
      refine ⟨by omega,t,rect.trans ?_⟩
      ext x; simp [four,corners]; omega
  · right; left
    have op := opposite s₁ s₃ f
    exact ⟨by omega,rectangle s₁ s₂ op⟩

/-- On a progression-free set, all four distinct vertices of the square belong
to A, and they are exactly four consecutive vertices of the given walk. -/
theorem cap_consecutive_square {A : Set ℤ} (free : ThreeAPFree A)
    {d e p₀ p₁ p₂ p₃ p₄ : ℤ} (hd : 0<d) (he : 0<e) (hne : d≠e)
    (h₀ : p₀∈A) (h₁ : p₁∈A) (h₂ : p₂∈A) (h₃ : p₃∈A) (h₄ : p₄∈A)
    (s₁ : step d p₀ p₁) (s₂ : step e p₁ p₂)
    (s₃ : step d p₂ p₃) (s₄ : step e p₃ p₄) :
    ∃ t, ((corners t d e : Finset ℤ) : Set ℤ) ⊆ A ∧ (corners t d e).card=4 ∧
      (four p₀ p₁ p₂ p₃=corners t d e ∨ four p₁ p₂ p₃ p₄=corners t d e) := by
  rcases classify hd he hne s₁ s₂ s₃ s₄ with ⟨_,_,row,ne⟩ | ⟨_,t,eq⟩ | ⟨_,t,eq⟩
  · exact (ne (free h₀ h₂ h₄ row)).elim
  · refine ⟨t,?_,corners_card hd he hne,Or.inl eq⟩
    rw [←eq]; intro x hx
    simp [four] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  · refine ⟨t,?_,corners_card hd he hne,Or.inr eq⟩
    rw [←eq]; intro x hx
    simp [four] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption

#print axioms corners_card
#print axioms classify
#print axioms cap_consecutive_square
end AlternatingCapPaths
