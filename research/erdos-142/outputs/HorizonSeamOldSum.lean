import HorizonSeamFrame
import HorizonSeamSeparation
import HorizonSeamSupport

/-! Modular old-sum exclusion for the larger tilted corner. -/
namespace HorizonSeamOldSum
open RefinedRowGeometry (Pt ModRow)
open HorizonSeamFrame (Old Patch)
noncomputable section

theorem no_old_sum {p q r : Pt} (hp : Old p) (hq : Patch q) (hr : Old r)
    (row : ModRow p q r) : False := by
  obtain ⟨w,i,j,hw,_,rfl⟩ := hq
  obtain ⟨k,l,hk,hl,hx,hy⟩ := HorizonSeamFrame.carries (HorizonSeamFrame.old_unit hp)
    (HorizonSeamFrame.old_unit hr) hw row
  obtain ⟨u,hu⟩ := HorizonSeamSupport.covered hp.1
  obtain ⟨v,hv⟩ := HorizonSeamSupport.covered hr.1
  obtain ⟨xl,roof,yl,line⟩ := hw
  have generic : HorizonSeamSeparation.Base w := by
    dsimp [HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t] at roof line
    unfold HorizonSeamSeparation.Base
    exact ⟨xl,by linarith only [roof],by linarith only [yl],by linarith only [roof,line,yl]⟩
  have skip : ¬(k=1 ∧ l=0) := by
    rintro ⟨rfl,rfl⟩
    have a := hp.2
    have b := hr.2
    dsimp [HorizonSeamFrame.t,HorizonSeamFrame.c] at a b line
    norm_num at hx hy
    linarith only [a,b,line,hx,hy]
  exact HorizonSeamSeparation.excluded hu hv generic hk hl skip hx hy

#print axioms no_old_sum
end
end HorizonSeamOldSum
