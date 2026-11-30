import HorizonSeamCommon
import HorizonCornerMass

namespace HorizonSeamFrame
open RefinedRowGeometry (Pt unitOpen)
noncomputable section

def Old (p : Pt) : Prop := p∈HorizonCornerMass.witness ∧ t*(p.1-c)<p.2

theorem old_unit {p : Pt} (hp : Old p) : unitOpen p := by
  rcases hp.1 with h|h
  · exact HorizonCornerBase.params.tile_unit p (HorizonCornerMass.old_mem h).1
  · obtain ⟨w,i,j,⟨x,X,y,Y⟩,_,_,_,_,ht,rfl⟩ := HorizonCornerMass.new_mem h
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [unitOpen,RefinedRowGeometry.lift] <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem measurable_old : MeasurableSet {p | Old p} := by
  apply MeasurableSet.inter (HorizonCornerMass.measurable_old.union HorizonCornerMass.measurable_new)
  exact measurableSet_lt (f := fun p : Pt => t*(p.1-c)) (g := fun p : Pt => p.2)
    (by fun_prop) measurable_snd

#print axioms old_unit
end
end HorizonSeamFrame
