import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-! A common output of two different integer columns of a progression-free
output set must come from an input present in just one of the columns. -/
namespace ColumnOverlap

/-- The inputs of the column indexed by the summand \(y\). -/
def neighbors (X Z : Finset ℤ) (y : ℤ) : Finset ℤ :=
  X.filter (fun x => x + y ∈ Z)

/-- The outputs of the column indexed by the summand \(y\). -/
def outputs (X Z : Finset ℤ) (y : ℤ) : Finset ℤ :=
  (neighbors X Z y).image (fun x => x + y)

theorem card_overlap_le (X Z : Finset ℤ) {y w : ℤ} (distinct : y ≠ w)
    (free : ThreeAPFree (Z : Set ℤ)) :
    (outputs X Z y ∩ outputs X Z w).card ≤
      (neighbors X Z y \ neighbors X Z w).card +
      (neighbors X Z w \ neighbors X Z y).card := by
  let left := (neighbors X Z y \ neighbors X Z w).image (fun x => x + y)
  let right := (neighbors X Z w \ neighbors X Z y).image (fun x => x + w)
  have cover : outputs X Z y ∩ outputs X Z w ⊆ left ∪ right := by
    intro s hs
    obtain ⟨sy, sw⟩ := Finset.mem_inter.mp hs
    obtain ⟨a, ha, has⟩ := Finset.mem_image.mp sy
    obtain ⟨b, hb, hbs⟩ := Finset.mem_image.mp sw
    by_cases haw : a ∈ neighbors X Z w
    · by_cases hby : b ∈ neighbors X Z y
      · have az : a + w ∈ Z := (Finset.mem_filter.mp haw).2
        have sz : a + y ∈ Z := (Finset.mem_filter.mp ha).2
        have bz : b + y ∈ Z := (Finset.mem_filter.mp hby).2
        have row : (a + w) + (b + y) = (a + y) + (a + y) := by omega
        have collision := free az sz bz row
        omega
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨b, Finset.mem_sdiff.mpr ⟨hb, hby⟩, hbs⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨a, Finset.mem_sdiff.mpr ⟨ha, haw⟩, has⟩)
  calc
    _ ≤ (left ∪ right).card := Finset.card_le_card cover
    _ ≤ left.card + right.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add Finset.card_image_le Finset.card_image_le

#print axioms card_overlap_le

end ColumnOverlap
