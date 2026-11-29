import IntegerHeightSlice
import SevenTileArea
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-! The Haar mass of a product of tiles, using the same half-open physical
representatives as the affine integer transfer. -/
namespace TileHaarMass

open Set MeasureTheory IntegerHeightSlice RefinedRowGeometry
noncomputable section

/-- The physical representative in [0,1) sends unit-circle Haar measure to
the restriction of one-dimensional Lebesgue measure to that half-open interval. -/
theorem representative_preserving :
    MeasurePreserving representative volume (volume.restrict (Ico 0 1)) := by
  have mk : MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ico 0 1)) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using UnitAddCircle.measurePreserving_mk 0
  have mr : Measurable representative :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  refine ⟨mr,?_⟩
  rw [← mk.map_eq,Measure.map_map mr mk.measurable]
  refine (Measure.map_congr (g:=id) ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico (a:=0) (b:=1))] with x hx
  have hx' : x ∈ Ico (0:ℝ) (0+1) := by simpa using hx
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hx')

private theorem one_block {T : Pt → Prop} (hm : MeasurableSet {p | T p})
    (hs : {p | T p} ⊆ (Ico (0:ℝ) 1) ×ˢ (Ico 0 1)) :
    volume {z : UnitAddCircle × UnitAddCircle | T (representative z.1, representative z.2)} =
      volume {p | T p} := by
  have hp := (representative_preserving.prod representative_preserving).measure_preimage
    hm.nullMeasurableSet
  rw [Measure.prod_restrict,Measure.restrict_apply hm,inter_eq_self_of_subset_left hs] at hp
  exact hp

/-- Independent planar coordinates in the product torus each contribute the
ordinary Lebesgue area of the tile. This includes the empty product. -/
theorem tile_mass (k : ℕ) {T : Pt → Prop} (hm : MeasurableSet {p | T p})
    (hs : {p | T p} ⊆ (Ico (0:ℝ) 1) ×ˢ (Ico 0 1)) :
    volume.real {x : Torus k | ∀ i, T (actual x i)} = (volume.real {p | T p})^k := by
  let S : Set (UnitAddCircle × UnitAddCircle) :=
    {z | T (representative z.1, representative z.2)}
  have product_eq : {x : Torus k | ∀ i, T (actual x i)} = univ.pi (fun _ : Fin k => S) := by
    ext x; simp [S,actual]
  rw [product_eq,measureReal_def,volume_pi_pi]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  rw [show volume S = volume {p | T p} from one_block hm hs]
  rfl

/-- Exact probability of the k-fold base event used for the seven-polygon
height slice, with the physical set from the area and admissibility theorem. -/
theorem seven_tile_mass (k : ℕ) :
    volume.real {x : Torus k | ∀ i, SevenTileHeight.tile (actual x i)} =
      (17164320660371/58500000000000 : ℝ)^k := by
  have hs : {p : Pt | SevenTileHeight.tile p} ⊆ (Ico (0:ℝ) 1) ×ˢ (Ico 0 1) := by
    intro p hp
    have h : unitOpen p := by
      rcases hp with h | ⟨w,i,j,h,rfl⟩
      · exact P_unit h
      · exact SevenRowGeometry.physical_unit h
    exact ⟨⟨h.1.le,h.2.1⟩,⟨h.2.2.1.le,h.2.2.2⟩⟩
  rw [tile_mass k SevenTileHeight.tile_measurable hs,measureReal_def,SevenTileArea.volume_tile,
    ENNReal.toReal_ofReal (by norm_num)]

#print axioms representative_preserving
#print axioms tile_mass
#print axioms seven_tile_mass

end
end TileHaarMass
