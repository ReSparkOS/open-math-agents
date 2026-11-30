import HorizonGateFrame
import HorizonSeamReturn

/-! The physical returns of the twice extended tile. The third tag has one
extra branch with an abscissa restriction instead of a vertical doubling. -/
namespace HorizonGateFrame
open RefinedRowGeometry (Pt ModRow lift)
open RefinedTileHeight (basePoint)
open HorizonCornerBase (params)
noncomputable section

open private old_bands power from HorizonSeamReturn

private theorem returns {p m e : Pt} {i j h k : ℤ} (hp : Old p) (hm : Base m)
    (he : Base e) (te : Tag e i j) (kh : h=0 ∨ h=1) (kk : k=0 ∨ k=1)
    (rx : p.1+(lift e i j).1=m.1+h) (ry : p.2+(lift e i j).2=m.2+k) :
    2*m.2 ≤ e.2 ∨ ((1+e.1)/2 ≤ m.1 ∧ m.2 ≤ 2*b-1-e.1 ∧
      Gate e) := by
  by_cases step : 2*m.2 ≤ e.2
  · exact Or.inl step
  right
  have geom := old_bands hp
  obtain ⟨bot,mid⟩ := geom
  obtain ⟨px,pX,py,pY⟩ := old_unit hp
  obtain ⟨⟨mx,mX⟩,my,mY⟩ := base_box hm
  obtain ⟨⟨ex,eX⟩,ey,eY⟩ := base_box he
  have mt := hm.2.1
  have maxsum := base_sum_cap hm
  dsimp [b,HorizonSeamFrame.b] at mt mX eX ⊢
  rcases te with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,gate⟩ <;>
    rcases kh with rfl|rfl <;> rcases kk with rfl|rfl <;>
    norm_num [lift] at rx ry
  all_goals first
    | exfalso; linarith only [rx,ry,px,pX,py,pY,mx,mX,my,mY,ex,eX,ey,eY,step]
    | have low : p.2<13/100 := by linarith only [ry,mY,ey]
      rcases bot low with g|g <;> exfalso <;> linarith only [rx,ry,mt,ex,ey,mX,mY,g]
    | have yl : 1/2 ≤ p.2 := by linarith only [ry,step]
      have yh : p.2<63/100 := by linarith only [ry,mY,ey]
      rcases mid yl yh with ⟨xl,sh⟩|⟨xh,sl⟩ <;> exfalso
      · linarith only [rx,ry,px,pX,mx,mX,ex,eX,yl,yh,sh,xl]
      · linarith only [rx,ry,px,pX,mx,mX,ex,eX,yl,yh,xh,sl]
    | have yl : 1/2 ≤ p.2 := by linarith only [ry,step]
      have yh : p.2<63/100 := by linarith only [ry,mY,ey]
      have glinear := gate.1
      dsimp [s] at glinear
      have far : (1+e.1)/2 ≤ m.1 := by
        by_contra! near
        rcases mid yl yh with ⟨xl,sh⟩|⟨xh,sl⟩
        · linarith only [near,rx,xl]
        · linarith only [rx,ry,sl,maxsum,glinear]
      exact ⟨far,by linarith only [far,mt],gate⟩

theorem mixed_gain {p q z : Pt} (hp : Old p) (hq : Patch q) (hz : Patch z)
    (r : ModRow p q z) : 2*level (basePoint q) ≤ level (basePoint z) := by
  have zu := patch_unit hz
  obtain ⟨m,k,l,hm,tm,rfl⟩ := hq
  obtain ⟨e,i,j,he,te,rfl⟩ := hz
  obtain ⟨h,k',hk,kk,rx,ry⟩ := carries (old_unit hp) zu hm r
  rw [base_lift hm tm,base_lift he te]
  have mm := (base_unit hm).2.2.1.le
  have ee := (base_unit he).2.2.1.le
  apply SeamPerspectiveRank.amplify 10000 (r := 10009/10000) (by norm_num) mm
    (by norm_num : (0:ℝ) < 33/100) (den_bounds hm).1 (den_bounds he).1 (den_bounds hm).2 _ power
  obtain ⟨⟨ml,mh⟩,_⟩ := base_box hm
  obtain ⟨⟨el,eh⟩,_⟩ := base_box he
  rcases returns hp hm he te hk kk rx ry with step|⟨far,upper,gate⟩
  · apply SeamPerspectiveRank.vertical_margin mm (by linarith only [(den_bounds hm).1]) step
    dsimp [den,b,HorizonSeamFrame.den,HorizonSeamFrame.b] at *
    linarith only [eh,ml]
  · apply SeamPerspectiveRank.gated_margin (r := 10009/10000) (by norm_num) ee
      (by linarith only [(den_bounds he).1]) upper
      (show (1+e.1)/2-17/100 ≤ den m by dsimp [den,HorizonSeamFrame.den]; linarith only [far])
    exact gate.2.le

theorem old_new {p : Pt} (hnew : Patch p) (hold : Old p) : False := by
  have row : ModRow p p p := ⟨0,0,by norm_num; ring,by norm_num; ring⟩
  have h := mixed_gain hold hnew hnew row
  have pos := floor_pos.trans_le (level_bounds hnew).1
  linarith only [h,pos]

#print axioms mixed_gain
#print axioms old_new
end
end HorizonGateFrame
