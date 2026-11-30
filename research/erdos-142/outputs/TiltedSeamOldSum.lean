import TiltedSeamFrame
import TiltedSeamSeparation

/-! No modular midpoint of two clipped old points belongs to the tilted upper sheet. -/
namespace TiltedSeamOldSum
open RefinedRowGeometry (Pt ModRow)
open TiltedSeamFrame (Old Patch)
noncomputable section

theorem no_old_sum {p q r : Pt} (hp : Old p) (hq : Patch q) (hr : Old r)
    (row : ModRow p q r) : False := by
  obtain ⟨w,i,j,hw,_,rfl⟩ := hq
  obtain ⟨k,l,hk,hl,hx,hy⟩ := TiltedSeamFrame.carries (TiltedSeamFrame.old_unit hp)
    (TiltedSeamFrame.old_unit hr) hw row
  obtain ⟨u,hu⟩ := TiltedSeamSupport.covered hp.1 hp.2
  obtain ⟨v,hv⟩ := TiltedSeamSupport.covered hr.1 hr.2
  exact TiltedSeamSeparation.excluded hu hv hw hk hl hx hy

#print axioms no_old_sum
end
end TiltedSeamOldSum
