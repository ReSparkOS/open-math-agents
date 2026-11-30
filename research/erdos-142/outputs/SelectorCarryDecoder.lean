import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-! Integer cell decoder for a complete selector on a circle of grid side 4QB. -/
namespace SelectorCarryDecoder
open Set

private theorem small_multiple {a m t : ℤ} (hm : 0 < m) (lo : -m < a) (hi : a < m)
    (eqn : a = m*t) : a = 0 ∧ t = 0 := by
  have z : t = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with neg | pos
    · have h' := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) hm.le
      omega
    · have h' := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) hm.le
      omega
  exact ⟨by simp [eqn,z],z⟩

/-- Restrict a translate modulo 2B to the ordinary integer interval [0,B). -/
def translated (B c : ℤ) (R : Set ℤ) : Set ℤ :=
  {i | i ∈ Ico 0 B ∧ ∃ r ∈ R, ∃ v : ℤ, i = r+c+2*B*v}

theorem translated_cap {B c : ℤ} (hB : 0 < B) {R : Set ℤ} (sub : R ⊆ Ico 0 B)
    (cap : ThreeAPFree R) : ThreeAPFree (translated B c R) := by
  rintro i ⟨⟨il,ih⟩,a,ha,u,ei⟩ j ⟨⟨jl,jh⟩,b,hb,v,ej⟩ k ⟨⟨kl,kh⟩,d,hd,w,ek⟩ row
  obtain ⟨al,ah⟩ := sub ha
  obtain ⟨bl,bh⟩ := sub hb
  obtain ⟨dl,dh⟩ := sub hd
  have mulrow : a+d-2*b = (2*B)*(2*v-u-w) := by linear_combination row - ei - ek + 2*ej
  have rzero := (small_multiple (by omega) (by omega) (by omega) mulrow).1
  have ab := cap ha hb hd (by omega)
  have idiff : i-j = (2*B)*(u-v) := by rw [ei,ej,ab]; ring
  have iz := (small_multiple (by omega) (by omega) (by omega) idiff).1
  omega

def cellIndex (B : ℤ) (label : ℤ → ℤ) (i : ℤ) := i+4*B*label i

/-- The signed cell defect can be -1, 0 or 1; the integer wrap is arbitrary.
The modulus is qB with q=4Q. A parity-refined cap coloring eliminates all
rows except three occurrences of the same low index, with zero defect. -/
theorem robust_row {B Q K : ℤ} (hB : 0 < B) (hQ : 2*K ≤ Q)
    (label : ℤ → ℤ) {P : Set ℤ} (cap : ThreeAPFree P) (sub : P ⊆ Ico 0 K)
    (hlabel : ∀ i ∈ Ico 0 B, label i ∈ P)
    (parity : ∀ i ∈ Ico 0 B, ∀ k ∈ Ico 0 B, label i = label k → i%2 = k%2)
    (classes : ∀ p, ThreeAPFree {i | i ∈ Ico 0 B ∧ label i = p})
    {i j k σ w : ℤ} (hi : i ∈ Ico 0 B) (hj : j ∈ Ico 0 B) (hk : k ∈ Ico 0 B)
    (slo : -1 ≤ σ) (shi : σ ≤ 1)
    (row : cellIndex B label i + cellIndex B label k - 2*cellIndex B label j =
      σ + (4*Q*B)*w) : i=j ∧ k=j ∧ σ=0 ∧ w=0 := by
  have il := hi.1
  have ih := hi.2
  have jl := hj.1
  have jh := hj.2
  have kl := hk.1
  have kh := hk.2
  have pi := hlabel i hi
  have pj := hlabel j hj
  have pk := hlabel k hk
  obtain ⟨ail,aih⟩ := sub pi
  obtain ⟨ajl,ajh⟩ := sub pj
  obtain ⟨akl,akh⟩ := sub pk
  unfold cellIndex at row
  have split : i+k-2*j-σ = (4*B)*(Q*w-(label i+label k-2*label j)) := by
    linear_combination row
  obtain ⟨low,high⟩ := small_multiple (by omega) (by omega) (by omega) split
  have labelrow : label i+label k-2*label j = Q*w := by omega
  obtain ⟨lzero,wzero⟩ := small_multiple (by omega) (by omega) (by omega) labelrow
  have ij := cap pi pj pk (by omega)
  have kj : label k = label j := by omega
  have eqmod := parity i hi k hk (ij.trans kj.symm)
  have s : σ=0 := by omega
  have eq1 : i=j := classes (label j) (show i ∈ _ from ⟨hi,ij⟩)
    (show j ∈ _ from ⟨hj,rfl⟩) (show k ∈ _ from ⟨hk,kj⟩) (by omega)
  exact ⟨eq1,by omega,s,wzero⟩

#print axioms translated_cap
#print axioms robust_row
end SelectorCarryDecoder
