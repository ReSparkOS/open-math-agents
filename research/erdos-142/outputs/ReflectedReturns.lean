import Mathlib.Tactic

namespace ReflectedReturns

def IsCap (A : Set ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2*y → x = y

def Center (A : Set ℤ) (b x : ℤ) : Prop := x ∈ A ∧ 2*x-b ∈ A

/-- If the positive wing returns to the original cap, the pair of centers
is determined uniquely and the remaining endpoint must be in the cap too. -/
theorem positive_return {A : Set ℤ} (cap : IsCap A) (b d x : ℤ) :
    (Center A b x ∧ Center A b (x-d) ∧ b+2*d ∈ A) ↔
    (x = b+2*d ∧ b+d ∈ A ∧ b+2*d ∈ A ∧ b+4*d ∈ A) := by
  constructor
  · rintro ⟨⟨hx, hr⟩, ⟨hy, hs⟩, hit⟩
    have eq : 2*(x-d)-b = x := cap _ hs _ hx _ hit (by omega)
    have hxval : x = b+2*d := by omega
    refine ⟨hxval, ?_, hit, ?_⟩
    · convert hy using 1
      omega
    · convert hr using 1
      omega
  · rintro ⟨rfl, h1, h2, h4⟩
    refine ⟨⟨h2, ?_⟩, ⟨?_, ?_⟩, h2⟩
    · convert h4 using 1
      omega
    · convert h1 using 1
      omega
    · convert h2 using 1
      omega

/-- Both wings cannot return for the same aligned pair at nonzero spacing. -/
theorem at_most_one_wing {A : Set ℤ} (cap : IsCap A) {b d x : ℤ}
    (hd : d ≠ 0) (hx : Center A b x) (hy : Center A b (x-d)) :
    ¬ (b+2*d ∈ A ∧ b-2*d ∈ A) := by
  rintro ⟨hp, hm⟩
  obtain ⟨_, h1, _, h4⟩ := (positive_return cap b d x).mp ⟨hx, hy, hp⟩
  have eq := cap _ hm _ h1 _ h4 (by omega)
  omega

#print axioms positive_return
#print axioms at_most_one_wing

end ReflectedReturns
