import CornerTriangleInner
import PlanarTileIntegerBound

/-! The positive-area lower-corner witness transferred to ordinary integers. -/
namespace CornerTriangleArea
open Set MeasureTheory CornerTriangleTile
open CornerTriangleWindow (witness volume_witness measurable_witness)
open CornerTriangleInner (trim witness_subset)
noncomputable section

abbrev area := CornerTriangleWindow.area

theorem integer_lower_bound (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient area+ε)*
      Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨_,H,B,hH,hb,hg⟩ := admissible_scorePatch (ε:=trim) (η:=trim) (u:=trim) (t:=trim)
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
    (by norm_num [trim])
  apply PlanarTileIntegerBound.eventual_lower_bound (T:=fun p => p∈witness) (h:=H) (B:=B)
    measurable_witness (fun p hp => tile_unit _ (witness_subset hp)) hH
    (fun p hp => hb p (witness_subset hp))
    (fun x y z hx hy hz => hg x y z (witness_subset hx) (witness_subset hy) (witness_subset hz))
    (by norm_num [area,CornerTriangleWindow.area]) (by norm_num [area,CornerTriangleWindow.area]) ?_ ε hε
  change area ≤ volume.real witness
  rw [measureReal_def,volume_witness,ENNReal.toReal_ofReal (by norm_num [CornerTriangleWindow.area])]

#print axioms integer_lower_bound
end
end CornerTriangleArea
