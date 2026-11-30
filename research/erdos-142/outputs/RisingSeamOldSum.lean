import RisingSeamFrame
import RisingSeamSeparation

/-! Modular old-sum exclusion for the larger tilted corner. -/
namespace RisingSeamOldSum
open RefinedRowGeometry (Pt ModRow)
open RisingSeamFrame (Old Patch)
noncomputable section

theorem no_old_sum {p q r : Pt} (hp : Old p) (hq : Patch q) (hr : Old r)
    (row : ModRow p q r) : False := by
  obtain ⟨w,i,j,hw,_,rfl⟩ := hq
  obtain ⟨k,l,hk,hl,hx,hy⟩ := RisingSeamFrame.carries (RisingSeamFrame.old_unit hp)
    (RisingSeamFrame.old_unit hr) hw row
  obtain ⟨u,hu⟩ := RisingSeamSupport.covered hp.1
  obtain ⟨v,hv⟩ := RisingSeamSupport.covered hr.1
  obtain ⟨xl,roof,yl,line⟩ := hw
  have generic : RisingSeamSeparation.Base w := by
    dsimp [RisingSeamFrame.b,RisingSeamFrame.c,RisingSeamFrame.t] at roof line
    unfold RisingSeamSeparation.Base
    exact ⟨xl,by linarith only [roof],by linarith only [yl],by linarith only [roof,line,yl]⟩
  have skip : ¬(k=1 ∧ l=0) := by
    rintro ⟨rfl,rfl⟩
    have a := hp.2
    have b := hr.2
    dsimp [RisingSeamFrame.t,RisingSeamFrame.c] at a b line
    norm_num at hx hy
    linarith only [a,b,line,hx,hy]
  exact RisingSeamSeparation.excluded hu hv generic hk hl skip hx hy

#print axioms no_old_sum
end
end RisingSeamOldSum
