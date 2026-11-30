import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-! Removing the middle of every proper increasing arithmetic progression
leaves an ordinary integer cap. Each removed point costs at most one row. -/
namespace OrbitDeletion

/-- Each pair consists of the first integer and the positive common difference. -/
def rows (N : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range N).product (Finset.range N)).filter fun q =>
    0 < q.2 ∧ q.1 ∈ S ∧ q.1 + q.2 ∈ S ∧ q.1 + 2*q.2 ∈ S

def badMiddles (N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (rows N S).image fun q => q.1 + q.2

private theorem middle_of_increasing {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range N)
    {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (lt : x < y)
    (eqn : x+z=y+y) : y ∈ badMiddles N S := by
  have xn := Finset.mem_range.mp (hS hx)
  have yn := Finset.mem_range.mp (hS hy)
  have hm : x+(y-x)=y := by omega
  have he : x+2*(y-x)=z := by omega
  apply Finset.mem_image.mpr
  refine ⟨(x,y-x), ?_, hm⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr xn, Finset.mem_range.mpr (by omega)⟩,
    by change 0 < y-x ∧ x ∈ S ∧ x+(y-x) ∈ S ∧ x+2*(y-x) ∈ S
       rw [hm,he]
       exact ⟨by omega,hx,hy,hz⟩⟩

theorem free_after_deletion {N : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.range N) :
    ThreeAPFree ((S \ badMiddles N S : Finset ℕ) : Set ℕ) := by
  intro x hx y hy z hz eqn
  obtain ⟨xs,_⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨ys,ym⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨zs,_⟩ := Finset.mem_sdiff.mp hz
  rcases lt_trichotomy x y with h | h | h
  · exact (ym (middle_of_increasing hS xs ys zs h eqn)).elim
  · exact h
  · exact (ym (middle_of_increasing hS zs ys xs (by omega) (by omega))).elim

/-- Finite alteration, counting each increasing progression exactly once. -/
theorem card_le_roth_add_rows {N : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.range N) :
    S.card ≤ rothNumberNat N + (rows N S).card := by
  have hfree := free_after_deletion S hS
  have cap := hfree.le_addRothNumber (Finset.Subset.trans Finset.sdiff_subset hS)
  have himg : (badMiddles N S).card ≤ (rows N S).card := Finset.card_image_le
  have hsplit : S.card ≤ (S \ badMiddles N S).card + (badMiddles N S).card :=
    Finset.card_le_card_sdiff_add_card
  exact hsplit.trans (Nat.add_le_add cap himg)

#print axioms card_le_roth_add_rows
end OrbitDeletion
