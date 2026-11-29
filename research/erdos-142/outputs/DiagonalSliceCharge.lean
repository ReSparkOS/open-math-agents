import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Length comparison for two reflected diagonal sections in the planar
endpoint theorem. The virtual endpoint e handles an empty lower section. -/
namespace DiagonalSliceCharge

open Set MeasureTheory

/-- A is the occupied part of the lower high-first-coordinate interval.
B is the extra low-first-coordinate part of the paired upper section.
An endpoint at e imposes the last inequality even when A is empty. -/
theorem paired_lengths (A B : Set ℝ) (e : ℝ) (he : 1 / 2 ≤ e)
    (rangeA : A ⊆ Icc (1 / 2) e) (rangeB : ∀ b ∈ B, b ≤ 1 / 2)
    (pairs : ∀ a ∈ A, ∀ b ∈ B, 1 ≤ a + b)
    (anchor : ∀ b ∈ B, 1 ≤ e + b) :
    volume.real A + volume.real B ≤ e - 1 / 2 := by
  let m := sInf (insert e A)
  have members : (insert e A).Nonempty := ⟨e, mem_insert e A⟩
  have floor_mem : ∀ a ∈ insert e A, (1 / 2 : ℝ) ≤ a := by
    intro a ha
    rcases mem_insert_iff.mp ha with rfl | ha
    · exact he
    · exact (rangeA ha).1
  have bounded : BddBelow (insert e A) := ⟨1 / 2, floor_mem⟩
  have lower : 1 / 2 ≤ m := le_csInf members floor_mem
  have upper : m ≤ e := csInf_le bounded (mem_insert e A)
  have insideA : A ⊆ Icc m e := fun a ha =>
    ⟨csInf_le bounded (mem_insert_of_mem e ha), (rangeA ha).2⟩
  have insideB : B ⊆ Icc (1 - m) (1 / 2) := by
    intro b hb
    have sep : 1 - b ≤ m := by
      apply le_csInf members
      intro a ha
      rcases mem_insert_iff.mp ha with rfl | ha
      · linarith [anchor b hb]
      · linarith [pairs a ha b hb]
    exact ⟨by linarith, rangeB b hb⟩
  have ha := measureReal_mono (μ := volume) insideA (by simp [Real.volume_Icc])
  have hb := measureReal_mono (μ := volume) insideB (by simp [Real.volume_Icc])
  rw [Real.volume_real_Icc_of_le upper] at ha
  rw [Real.volume_real_Icc_of_le (show 1 - m ≤ 1 / 2 by linarith)] at hb
  linarith

#print axioms paired_lengths
end DiagonalSliceCharge
