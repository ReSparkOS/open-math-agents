import ShiftedCutBaseArea
import ShiftedCutSheetArea
import ShiftedCutExhaustion
import ShiftedCutTile

/-! The logarithmic-area shifted tile gives an unconditional lower bound for
the integer Roth number, for every positive error and all sufficiently large N. -/
namespace ShiftedCutIntegerBound
open ShiftedCutGeometry ShiftedCutExhaustion MeasureTheory Set Filter
noncomputable section

def theta : ℝ := 4823/18432+(43/768)*Real.log (43/24)

private theorem base_in {p : Pt} (hp : ShiftedCutBaseArea.base 0 0 p) : footprint 0 p := by
  rcases hp with hp | ⟨w,hw,rfl | rfl⟩
  · exact Or.inl hp
  · exact Or.inr ⟨w,1,0,⟨hw,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩
  · exact Or.inr ⟨w,0,1,⟨hw,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,rfl⟩

private theorem separate :
    Disjoint {p : Pt | ShiftedCutBaseArea.base 0 0 p} ShiftedCutSheetArea.sheet := by
  apply Set.disjoint_left.2
  intro p hp hs
  obtain ⟨_,xu,_,yu,_⟩ := hs
  rcases hp with ⟨_,_,h | h | h⟩ | ⟨w,hw,leq | leq⟩
  · linarith only [h.1,xu]
  · linarith only [h.1,xu]
  · linarith only [h.2.1,yu]
  · rw [leq] at xu
    simp only [lift,RefinedRowGeometry.lift,Int.cast_one] at xu
    linarith only [hw.1.1,xu]
  · rw [leq] at yu
    simp only [lift,RefinedRowGeometry.lift,Int.cast_one] at yu
    linarith only [hw.1.2.2.1,yu]

theorem limiting_area : ENNReal.ofReal theta ≤ volume {p | footprint 0 p} := by
  have curve := ShiftedCutSheetArea.volume_sheet
  have nonneg : 0 ≤ (43/768)*Real.log (43/24)-2185/73728 := curve ▸ measureReal_nonneg
  have sheet_bound : ENNReal.ofReal ((43/768)*Real.log (43/24)-2185/73728) ≤
      volume ShiftedCutSheetArea.sheet := by
    rw [← curve, measureReal_def]
    exact ENNReal.ofReal_toReal_le
  rw [show theta = 7159/24576+((43/768)*Real.log (43/24)-2185/73728) by unfold theta; ring,
    ENNReal.ofReal_add (by norm_num) nonneg]
  refine (add_le_add ShiftedCutBaseArea.volume_base_zero sheet_bound).trans ?_
  rw [← measure_union separate ShiftedCutSheetArea.measurableSet_sheet]
  apply measure_mono
  intro p hp
  rcases hp with h | ⟨xlo,xhi,ylow,yhi,xyhi⟩
  · exact base_in h
  · exact sheet_inside xlo xhi ylow yhi xyhi

theorem improved_integer_lower_bound (ε : ℝ) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^
      (-(SevenCoefficient.coefficient theta+ε)*Real.sqrt (Real.logb 2 N)) ≤
        (rothNumberNat N : ℝ) := by
  have loglo := Real.log_nonneg (show (1:ℝ)≤43/24 by norm_num)
  have loghi := Real.log_le_sub_one_of_pos (show (0:ℝ)<43/24 by norm_num)
  refine integer_limit (θ:=theta) (by unfold theta; linarith) (by unfold theta; linarith)
    limiting_area ?_ ε he
  intro j r hr hr1 mass δ hδ
  let s := trim j
  have pos : 0<s := trim_pos j
  have small : s≤1/100 := trim_small j
  have scale : s*(43/96+s)≤s := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show 43/96+s≤(1:ℝ) by linarith) pos.le
  obtain ⟨meas,H,B,hm,hb,hgain⟩ := ShiftedCutTile.admissible_scorePatch
    pos (by linarith : s<1/48) pos pos pos scale
  exact PlanarTileIntegerBound.eventual_lower_bound meas ShiftedCutTile.tile_unit hm hb
    hgain hr hr1 mass δ hδ

end
#print axioms limiting_area
#print axioms improved_integer_lower_bound
end ShiftedCutIntegerBound
