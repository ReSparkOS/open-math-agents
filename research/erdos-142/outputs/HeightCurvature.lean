import Mathlib.Tactic

/-! A height cap limits the length of an ordinary progression inside a cyclic
block whenever its consecutive three-term progressions have distinct endpoints. -/
namespace HeightCurvature

private theorem radial_growth (s : ℕ → ℤ) (r : ℕ) (start : s 0 + 1 ≤ s 1)
    (curve : ∀ i < r, 2 * s (i + 1) + 2 ≤ s i + s (i + 2)) :
    s 0 + (r : ℤ)^2 ≤ s r ∧ s r + 2*(r : ℤ) + 1 ≤ s (r+1) := by
  induction r with
  | zero => simpa using start
  | succ r ih =>
    obtain ⟨base, step⟩ := ih (fun i hi => curve i (by omega))
    have last := curve r (by omega)
    push_cast
    constructor <;> nlinarith

/-- On a progression of 2r+1 points the endpoint sum exceeds twice the
central height by at least r² when all adjacent second differences are ≥ 1. -/
theorem midpoint_square (h : ℤ → ℤ) (r : ℕ)
    (curve : ∀ t : ℤ, -(r : ℤ) < t → t < (r : ℤ) →
      2*h t + 1 ≤ h (t-1) + h (t+1)) :
    2*h 0 + (r : ℤ)^2 ≤ h (-(r : ℤ)) + h r := by
  cases r with
  | zero => simp; omega
  | succ k =>
    let s (j : ℕ) := h (-(j : ℤ)) + h j
    have start : s 0 + 1 ≤ s 1 := by
      have c := curve 0 (by push_cast; omega) (by push_cast; omega)
      simpa [s, two_mul] using c
    have radial (i : ℕ) (hi : i < k) : 2*s (i+1)+2 ≤ s i + s (i+2) := by
      have pos := curve ((i : ℤ)+1) (by push_cast; omega) (by push_cast; omega)
      have neg := curve (-((i : ℤ)+1)) (by push_cast; omega) (by push_cast; omega)
      dsimp [s]
      ring_nf at pos neg ⊢
      linarith
    obtain ⟨initial,step⟩ := radial_growth s k start radial
    have next : s 0 + ((k : ℤ)+1)^2 ≤ s (k+1) := by nlinarith
    simpa [s, two_mul] using next

theorem cap_on_progression (h : ℤ → ℤ) (r : ℕ) (H : ℤ) (nonneg : 0 ≤ h 0)
    (left : h (-(r : ℤ)) ≤ H) (right : h r ≤ H)
    (curve : ∀ t : ℤ, -(r : ℤ) < t → t < (r : ℤ) →
      2*h t + 1 ≤ h (t-1) + h (t+1)) : (r : ℤ)^2 ≤ 2*H := by
  linarith [midpoint_square h r curve]

private theorem side_growth (s : ℕ → ℤ) (r : ℕ) (start : s 0 + 1 ≤ s 1)
    (curve : ∀ i < r, 2*s (i+1)+1 ≤ s i + s (i+2)) :
    2*s 0 + (r : ℤ)*(r+1) ≤ 2*s r ∧ s r+(r:ℤ)+1 ≤ s (r+1) := by
  induction r with
  | zero => simpa using start
  | succ r ih =>
    obtain ⟨base,step⟩ := ih (fun i hi => curve i (by omega))
    have last := curve r (by omega)
    push_cast
    constructor <;> nlinarith

/-- For integer heights the exact minimum cap on a length 2r+1 progression
is the triangular number r(r+1)/2. This is the necessary direction. -/
theorem sharp_cap (h : ℤ → ℤ) (r : ℕ) (H : ℤ) (nonneg : 0 ≤ h 0)
    (left : h (-(r : ℤ)) ≤ H) (right : h r ≤ H)
    (curve : ∀ t : ℤ, -(r : ℤ) < t → t < (r : ℤ) →
      2*h t + 1 ≤ h (t-1) + h (t+1)) : (r : ℤ)*(r+1) ≤ 2*H := by
  cases r with
  | zero => simp_all; omega
  | succ k =>
    have center := curve 0 (by push_cast; omega) (by push_cast; omega)
    norm_num at center
    have side : h 0+1 ≤ h 1 ∨ h 0+1 ≤ h (-1) := by omega
    push_cast at left right ⊢
    rcases side with first | first
    · let s (j : ℕ) := h (j : ℤ)
      have c (i : ℕ) (hi : i < k) : 2*s (i+1)+1 ≤ s i + s (i+2) := by
        have q := curve ((i : ℤ)+1) (by push_cast; omega) (by push_cast; omega)
        dsimp [s]
        ring_nf at q ⊢
        exact q
      obtain ⟨a,b⟩ := side_growth s k (by simpa [s] using first) c
      dsimp [s] at a b
      nlinarith
    · let s (j : ℕ) := h (-(j : ℤ))
      have c (i : ℕ) (hi : i < k) : 2*s (i+1)+1 ≤ s i + s (i+2) := by
        have q := curve (-((i : ℤ)+1)) (by push_cast; omega) (by push_cast; omega)
        dsimp [s]
        ring_nf at q ⊢
        linarith
      obtain ⟨a,b⟩ := side_growth s k (by simpa [s] using first) c
      dsimp [s] at a b
      nlinarith

#print axioms midpoint_square
#print axioms cap_on_progression
#print axioms sharp_cap
end HeightCurvature
