import FlatCornerData
import RationalTrapezoidMass

/-! Physical area of the zero sites excluded by the horizontal order-three orbit. -/
namespace FlatZeroCycleArea
open MeasureTheory Set RationalTrapezoidMass
noncomputable section

def region : Set (ℝ × ℝ) :=
  {p | FlatCornerGeometry.ε < 2*p.1+2*p.2-17/12 ∧
    2*p.1+2*p.2-17/12 < 1/24 ∧
    1/2+FlatCornerGeometry.ξ-FlatCornerGeometry.δ+(2*p.1+2*p.2-17/12) < 1-2*p.1 ∧
    1-2*p.1 < 1/2}

theorem measurable_region : MeasurableSet region := by
  unfold region
  simp only [Set.ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals apply measurableSet_lt <;> fun_prop

private def left : Cell :=
  ⟨1/4,50562499799/201000000000,-1,4250000003/6000000000,-1,35/48⟩
private def right : Cell :=
  ⟨50562499799/201000000000,36499999799/134000000000,
    -1,4250000003/6000000000,-2,197124999799/201000000000⟩
private def cells : List Cell := [left,right]
private def cut : ℝ := 50562499799/201000000000

private theorem agree {p : ℝ × ℝ} (hc : p.1 ≠ cut) :
    p ∈ region ↔ p ∈ window cells := by
  rw [mem_window_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    by_cases h : p.1 < cut
    · refine ⟨left,by simp [cells],?_⟩
      norm_num [Cell.contains,left]
      dsimp [FlatCornerGeometry.ξ,FlatCornerGeometry.ε,FlatCornerGeometry.δ,cut] at *
      repeat' first | apply And.intro | linarith
    · have h' := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hc)
      refine ⟨right,by simp [cells],?_⟩
      norm_num [Cell.contains,right]
      dsimp [FlatCornerGeometry.ξ,FlatCornerGeometry.ε,FlatCornerGeometry.δ,cut] at *
      repeat' first | apply And.intro | linarith
  · rintro ⟨c,hc',hs⟩
    simp [cells] at hc'
    rcases hc' with rfl | rfl <;> rcases hs with ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;>
      norm_num [region,FlatCornerGeometry.ξ,FlatCornerGeometry.δ,FlatCornerGeometry.ε,
        left,right] at * <;> repeat' first | apply And.intro | linarith

private theorem ae_off_cut : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ cut := by
  apply ae_iff.mpr
  have he : {p : ℝ × ℝ | ¬p.1 ≠ cut} = ({cut} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    ext p
    simp
  rw [he]
  change (volume.prod volume) _ = 0
  rw [Measure.prod_prod]
  simp

theorem volume_region : volume region =
    ENNReal.ofReal (240624969100000603/964800000000000000000) := by
  have hw : volume region = volume (window cells) := measure_congr (by
    filter_upwards [ae_off_cut] with p hp
    exact propext (agree hp))
  have hv : cells.all (fun c => decide c.valid) = true := by decide +kernel
  have sep : cells.Pairwise Cell.separated := by decide +kernel
  have mass_eq : mass cells = (240624969100000603/964800000000000000000 : ℚ) := by
    decide +kernel
  rw [hw,volume_window cells (fun c hc => of_decide_eq_true ((List.all_eq_true.mp hv) c hc)) sep,
    mass_eq]
  norm_num

#print axioms volume_region
end
end FlatZeroCycleArea
