import FlatCornerData
import RationalTrapezoidMass

/-! The physical area excluded by a horizontal four-point pattern of period five. -/
namespace FlatFiveArea
open MeasureTheory Set RationalTrapezoidMass
noncomputable section

def region : Set (ℝ × ℝ) :=
  {p | let a := 1-2*p.1
       let n := 2*p.1+2*p.2-17/12
       1/5<a ∧ a<2/5 ∧ FlatCornerGeometry.ε<n ∧ n<7/40 ∧
         (n<1/20 ∨ n+3/20+(1/12+FlatCornerGeometry.ξ-FlatCornerGeometry.δ)<a)}

theorem measurable_region : MeasurableSet region := by
  unfold region
  simp only [Set.ofPred_and,Set.ofPred_or]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.union
  all_goals apply measurableSet_lt <;> fun_prop

private def first : Cell :=
  ⟨3/10,63962499799/201000000000,-1,4250000003/6000000000,-1,191/240⟩
private def middle : Cell :=
  ⟨63962499799/201000000000,76524999799/201000000000,
    -1,4250000003/6000000000,-2,223924999799/201000000000⟩
private def last : Cell :=
  ⟨76524999799/201000000000,2/5,-1,4250000003/6000000000,-1,11/15⟩
private def cells : List Cell := [first,middle,last]
private def x₁ : ℝ := 63962499799/201000000000
private def x₂ : ℝ := 76524999799/201000000000

private theorem agree {p : ℝ × ℝ} (hc₁ : p.1 ≠ x₁) (hc₂ : p.1 ≠ x₂) :
    p ∈ region ↔ p ∈ window cells := by
  rw [mem_window_iff]
  constructor
  · rintro ⟨hl,hr,he,hs,ht⟩
    dsimp [FlatCornerGeometry.ξ,FlatCornerGeometry.ε,FlatCornerGeometry.δ] at *
    by_cases h₁ : p.1<x₁
    · refine ⟨first,by simp [cells],?_⟩
      norm_num [Cell.contains,first]
      dsimp [x₁] at h₁
      repeat' first | apply And.intro | linarith
    · have h₁' := lt_of_le_of_ne (le_of_not_gt h₁) (Ne.symm hc₁)
      by_cases h₂ : p.1<x₂
      · refine ⟨middle,by simp [cells],?_⟩
        norm_num [Cell.contains,middle]
        dsimp [x₁,x₂] at h₁' h₂
        rcases ht with ht|ht <;> repeat' first | apply And.intro | linarith
      · have h₂' := lt_of_le_of_ne (le_of_not_gt h₂) (Ne.symm hc₂)
        refine ⟨last,by simp [cells],?_⟩
        norm_num [Cell.contains,last]
        dsimp [x₂] at h₂'
        rcases ht with ht|ht <;> repeat' first | apply And.intro | linarith
  · rintro ⟨c,hc,hs⟩
    simp [cells] at hc
    rcases hc with rfl|rfl|rfl <;> rcases hs with ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;>
      norm_num [region,FlatCornerGeometry.ξ,FlatCornerGeometry.δ,FlatCornerGeometry.ε,
        first,middle,last] at * <;>
      refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩ <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

private theorem off_vertical (t : ℝ) : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ t := by
  apply ae_iff.mpr
  have he : {p : ℝ × ℝ | ¬p.1 ≠ t} = ({t} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    ext p
    simp
  rw [he]
  change (volume.prod volume) _ = 0
  rw [Measure.prod_prod]
  simp

theorem volume_region : volume region =
    ENNReal.ofReal (89918748191/16080000000000) := by
  have hw : volume region = volume (window cells) := measure_congr (by
    filter_upwards [off_vertical x₁,off_vertical x₂] with p hp hq
    exact propext (agree hp hq))
  have hv : cells.all (fun c => decide c.valid) = true := by decide +kernel
  have sep : cells.Pairwise Cell.separated := by decide +kernel
  have mass_eq : mass cells = (89918748191/16080000000000 : ℚ) := by decide +kernel
  rw [hw,volume_window cells (fun c hc => of_decide_eq_true ((List.all_eq_true.mp hv) c hc)) sep,
    mass_eq]
  norm_num

#print axioms volume_region
end
end FlatFiveArea
