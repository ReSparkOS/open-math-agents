import BufferedSeamStrip

namespace BufferedSeam
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open RefinedTileHeight (basePoint chord)
open private same_half_base from ThreeSupportGeometry
open private old_bands from HorizonSeamReturn
noncomputable section

abbrev Old := HorizonGateFrame.Old
def Gate (w : Pt) := HorizonGateFrame.Gate w ∨ Band w
theorem gate_linear {w : Pt} (hg : Gate w) : s-w.1<w.2 :=
  hg.elim And.left (fun hb => (band_facts hb).2.1)
theorem gate_wide {w : Pt} (hw : Base w) (hg : Gate w) : wider w :=
  hg.elim (from_old_gate hw) (fun hb => (band_facts hb).2.2.2.1)

def Tag (w : Pt) (i j : ℤ) : Prop :=
  (i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ (i=0 ∧ j=1 ∧ Gate w)

def Patch (p : Pt) : Prop := ∃ w i j, Base w ∧ Tag w i j ∧ p=lift w i j
theorem tag_bounds {w : Pt} {i j : ℤ} (t : Tag w i j) :
    (0 ≤ i ∧ i ≤ 1) ∧ (0 ≤ j ∧ j ≤ 1) := by
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;> decide

theorem base_lift {w : Pt} {i j : ℤ} (h : Base w) (t : Tag w i j) :
    basePoint (lift w i j)=w :=
  TopPatchTransfer.basePoint_lift (HorizonGateFrame.base_unit h) (tag_bounds t).1 (tag_bounds t).2

theorem patch_base {p : Pt} (h : Patch p) : Base (basePoint p) := by
  obtain ⟨w,i,j,hw,ht,rfl⟩ := h
  rwa [base_lift hw ht]

theorem patch_unit {p : Pt} (h : Patch p) : unitOpen p := by
  obtain ⟨w,i,j,h,t,rfl⟩ := h
  obtain ⟨x,X,y,Y⟩ := HorizonGateFrame.base_unit h
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;>
    norm_num [lift,unitOpen] <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem all_new_coords {x y z : Pt} (hx : Patch x) (hy : Patch y) (hz : Patch z)
    (r : ModRow x y z) :
    (basePoint x).1+(basePoint z).1=2*(basePoint y).1 ∧
    (basePoint x).2+(basePoint z).2=2*(basePoint y).2 ∧
    chord x z=chord (basePoint x) (basePoint z)/4 := by
  obtain ⟨u,i,j,hu,tu,rfl⟩ := hx
  obtain ⟨m,k,l,hm,tm,rfl⟩ := hy
  obtain ⟨w,b,c,hw,tw,rfl⟩ := hz
  obtain ⟨s,t,rx,ry⟩ := r
  have xbound {v : Pt} (h : Base v) : 1/2<v.1 ∧ v.1<1 :=
    ⟨(HorizonGateFrame.base_box h).1.1,(HorizonGateFrame.base_unit h).2.1⟩
  have ybound {v : Pt} (h : Base v) : 1/2<v.2+1/2 ∧ v.2+1/2<1 := by
    obtain ⟨_,lo,hi⟩ := HorizonGateFrame.base_box h
    exact ⟨by linarith,by linarith⟩
  obtain ⟨sx,ix⟩ := same_half_base (xbound hu) (xbound hm) (xbound hw) (tag_bounds tu).1 (tag_bounds tw).1 rx
  have turned : (u.2+1/2+j)/2+(w.2+1/2+c)/2=2*((m.2+1/2+l)/2)+t := by
    change (u.2+j)/2+(w.2+c)/2=2*((m.2+l)/2)+t at ry
    linarith only [ry]
  obtain ⟨sy,jy⟩ := same_half_base (ybound hu) (ybound hm) (ybound hw) (tag_bounds tu).2 (tag_bounds tw).2 turned
  rw [base_lift hu tu,base_lift hm tm,base_lift hw tw]
  subst b
  subst c
  exact ⟨sx,by linarith only [sy],
    TopPatchTransfer.same_tag_chord u w i j⟩

theorem returns {p m e : Pt} {i j h k : ℤ} (hp : Old p) (hm : Base m)
    (he : Base e) (te : Tag e i j) (kh : h=0 ∨ h=1) (kk : k=0 ∨ k=1)
    (rx : p.1+(lift e i j).1=m.1+h) (ry : p.2+(lift e i j).2=m.2+k) :
    2*m.2 ≤ e.2 ∨ ((1+e.1)/2 ≤ m.1 ∧ m.2 ≤ 2*b-1-e.1 ∧
      Gate e) := by
  by_cases step : 2*m.2 ≤ e.2
  · exact Or.inl step
  right
  have geom := old_bands hp
  obtain ⟨bot,mid⟩ := geom
  obtain ⟨px,pX,py,pY⟩ := HorizonGateFrame.old_unit hp
  obtain ⟨⟨mx,mX⟩,my,mY⟩ := HorizonGateFrame.base_box hm
  obtain ⟨⟨ex,eX⟩,ey,eY⟩ := HorizonGateFrame.base_box he
  have mt := hm.2.1
  have maxsum := HorizonGateFrame.base_sum_cap hm
  dsimp [b,HorizonGateFrame.b,HorizonSeamFrame.b] at mt mX eX ⊢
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
      have glinear := gate_linear gate
      dsimp [s,HorizonGateFrame.s] at glinear
      have far : (1+e.1)/2 ≤ m.1 := by
        by_contra! near
        rcases mid yl yh with ⟨xl,sh⟩|⟨xh,sl⟩
        · linarith only [near,rx,xl]
        · linarith only [rx,ry,sl,maxsum,glinear]
      exact ⟨far,by linarith only [far,mt],gate⟩


theorem no_old_sum {p q r : Pt} (hp : Old p) (hq : Patch q) (hr : Old r)
    (row : ModRow p q r) : False := by
  obtain ⟨w,i,j,hw,_,rfl⟩ := hq
  obtain ⟨k,l,_,_,rx,ry⟩ := HorizonGateFrame.carries (HorizonGateFrame.old_unit hp)
    (HorizonGateFrame.old_unit hr) hw row
  apply HorizonGateFrame.no_old_sum hp (show HorizonGateFrame.Patch (lift w 0 0) from
    ⟨w,0,0,hw,Or.inl ⟨rfl,rfl⟩,rfl⟩) hr
  exact ⟨k,l,by norm_num [lift]; linarith only [rx],by norm_num [lift]; linarith only [ry]⟩

theorem old_patch {p : Pt} (hp : HorizonGateFrame.Patch p) : Patch p := by
  obtain ⟨w,i,j,hw,tag,rfl⟩ := hp
  refine ⟨w,i,j,hw,?_,rfl⟩
  rcases tag with h|h|⟨a,c,g⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a,c,Or.inl g⟩)

end
end BufferedSeam
