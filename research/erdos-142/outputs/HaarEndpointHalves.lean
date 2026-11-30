import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-! The two endpoint coordinates of a uniformly sampled circle progression
are independent. A partition exchanged by a half turn has half the endpoint mass. -/
namespace HaarEndpointHalves
open Set MeasureTheory
noncomputable section
abbrev Pair := UnitAddCircle × UnitAddCircle

private local instance : (volume : Measure Pair).IsAddHaarMeasure := by
  change (((volume : Measure UnitAddCircle).prod volume)).IsAddHaarMeasure
  infer_instance

def endpoints (p : Pair) : Pair := (p.1-p.2,p.1+p.2)

private def endpointHom : Pair →+ Pair where
  toFun := endpoints
  map_zero' := by simp [endpoints]
  map_add' p q := by ext <;> simp [endpoints] <;> abel

theorem endpoint_preserving : MeasurePreserving endpoints := by
  change MeasurePreserving endpointHom
  apply AddMonoidHom.measurePreserving (μ:=volume) (ν:=volume)
  · change Continuous (fun p : Pair => (p.1-p.2,p.1+p.2))
    fun_prop
  · rintro ⟨a,b⟩
    let α : ℝ := ((AddCircle.equivIco 1 0) a).val
    let β : ℝ := ((AddCircle.equivIco 1 0) b).val
    have ha : (α : UnitAddCircle)=a := (AddCircle.equivIco 1 0).symm_apply_apply a
    have hb : (β : UnitAddCircle)=b := (AddCircle.equivIco 1 0).symm_apply_apply b
    refine ⟨(((α+β)/2 : ℝ),( (β-α)/2 : ℝ)), ?_⟩
    apply Prod.ext
    · change (((α+β)/2:ℝ):UnitAddCircle)-(((β-α)/2:ℝ):UnitAddCircle)=a
      rw [← AddCircle.coe_sub, show (α+β)/2-(β-α)/2=α by ring, ha]
    · change (((α+β)/2:ℝ):UnitAddCircle)+(((β-α)/2:ℝ):UnitAddCircle)=b
      rw [← AddCircle.coe_add, show (α+β)/2+(β-α)/2=β by ring, hb]
  · rfl

def flip (p : Pair) : Pair := ((((1/2:ℝ):UnitAddCircle),((1/2:ℝ):UnitAddCircle)) : Pair)+p

theorem flip_preserving : MeasurePreserving flip :=
  measurePreserving_add_left volume _

theorem even_mass {E A : Set Pair} (hE : MeasurableSet E)
    (split : A=E∪flip ⁻¹' E) (apart : Disjoint E (flip ⁻¹' E)) :
    2*volume.real E=volume.real A := by
  have m := flip_preserving.measure_preimage hE.nullMeasurableSet
  rw [split,measureReal_union apart (flip_preserving.measurable hE)]
  rw [show volume.real (flip ⁻¹' E)=volume.real E from congrArg ENNReal.toReal m,two_mul]

theorem endpoint_halves {E D : Set Pair} (hE : MeasurableSet E) (hD : MeasurableSet D)
    (split : endpoints ⁻¹' D=E∪flip ⁻¹' E) (apart : Disjoint E (flip ⁻¹' E)) :
    2*volume.real E=volume.real D := by
  calc
    _ = volume.real (endpoints ⁻¹' D) := even_mass hE split apart
    _ = _ := congrArg ENNReal.toReal (endpoint_preserving.measure_preimage hD.nullMeasurableSet)

#print axioms endpoint_preserving
#print axioms endpoint_halves
end
end HaarEndpointHalves

