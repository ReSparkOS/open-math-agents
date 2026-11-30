import HorizonSeamFrame

/-! The physical returns of the twice extended tile. The third tag has one
extra branch with an abscissa restriction instead of a vertical doubling. -/
namespace HorizonSeamFrame
open RefinedRowGeometry (Pt ModRow lift)
open RefinedTileHeight (basePoint)
open HorizonCornerBase (params)
noncomputable section

private def Bands (p : Pt) : Prop :=
  (p.2<13/100 → 2199981/1900000<2*p.1+p.2 ∨ 41/38<p.1+p.2) ∧
  (1/2 ≤ p.2 → p.2<63/100 →
    (1/2<p.1 ∧ p.1+p.2<41/38) ∨ (p.1<1/2 ∧ 41/38<p.1+p.2))

private theorem lift_bands {w : Pt} {i j : ℤ} (lw : 2/5<w.2) (up : w.2<1)
    (t : j=0 ∨ j=1) : Bands (lift w i j) := by
  rcases t with rfl|rfl <;> norm_num [lift,Bands]
  all_goals first | linarith | exact ⟨fun _ => by linarith,fun _ _ => by linarith⟩

private theorem old_bands {p : Pt} (hp : Old p) : Bands p := by
  rcases hp.1 with hold|hn
  · rcases (HorizonCornerMass.old_mem hold).1 with hP|⟨w,i,j,⟨hs,ht⟩,rfl⟩
    · obtain ⟨⟨px,pX,py,pY⟩,cap,cases⟩ := hP
      rcases cases with ⟨x,s,S,slant⟩|⟨x,y,s⟩|⟨x,y,s,_⟩ <;>
        norm_num [params] at * <;> unfold Bands <;> constructor
      all_goals first
        | intro l h; exact Or.inl ⟨by linarith,by linarith⟩
        | intro l h; exact Or.inr ⟨by linarith,by linarith⟩
        | intro h; exact Or.inl (by linarith)
    · obtain ⟨hw,h,_,_,_⟩ := hs
      have wlow : 2/5<w.2 := by
        dsimp [HorizonRidgeParameters.Data.n,params] at h
        linarith only [h,hw.2.1]
      apply lift_bands wlow hw.2.2.2
      rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl,_⟩ <;> decide
  · obtain ⟨w,i,j,hw,_,_,lo,_,ht,rfl⟩ := HorizonCornerMass.new_mem hn
    apply lift_bands (by linarith only [lo,hw.2.1]) hw.2.2.2
    rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

private theorem returns {p m e : Pt} {i j h k : ℤ} (hp : Old p) (hm : Base m)
    (he : Base e) (te : Tag e i j) (kh : h=0 ∨ h=1) (kk : k=0 ∨ k=1)
    (rx : p.1+(lift e i j).1=m.1+h) (ry : p.2+(lift e i j).2=m.2+k) :
    2*m.2 ≤ e.2 ∨ ((1+e.1)/2 ≤ m.1 ∧ m.2 ≤ 2*b-1-e.1 ∧
      (741/1000)*(2*b-1-e.1)<e.2) := by
  by_cases step : 2*m.2 ≤ e.2
  · exact Or.inl step
  right
  have geom := old_bands hp
  obtain ⟨bot,mid⟩ := geom
  obtain ⟨px,pX,py,pY⟩ := old_unit hp
  obtain ⟨⟨mx,mX⟩,my,mY⟩ := base_box hm
  obtain ⟨⟨ex,eX⟩,ey,eY⟩ := base_box he
  have mt := hm.2.1
  have mr := hm.2.2.2
  have er := he.2.2.2
  dsimp [b,c,t] at mt mr er mX eX ⊢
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
      dsimp [b] at gate
      have far : (1+e.1)/2 ≤ m.1 := by
        by_contra! near
        rcases mid yl yh with ⟨xl,sh⟩|⟨xh,sl⟩
        · linarith only [near,rx,xl]
        · linarith only [rx,ry,gate,mr,er,mt,sl]
      exact ⟨far,by linarith only [far,mt],gate⟩

private theorem power : 2*(66/100:ℝ) ≤ (33/100)*(10009/10000)^10000 := by
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 9/10000) 10000
  change 1+(10000:ℝ)*(9/10000) ≤ (1+9/10000)^10000 at h
  rw [show (1:ℝ)+9/10000=10009/10000 by norm_num] at h
  calc
    _ ≤ (33/100:ℝ)*(1+10000*(9/10000)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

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
    dsimp [den,b] at *
    linarith only [eh,ml]
  · have xu : e.1 ≤ 2*b-1 := by linarith only [upper,mm]
    have line : (10009/10000)*(e.1-17/100) ≤ (741/1000)*((1+e.1)/2-17/100) := by
      dsimp [b] at xu; linarith only [xu]
    have dg : 0 ≤ (1+e.1)/2-17/100 := by linarith only [el]
    have scal : (741/1000)*m.2 ≤ e.2 := by linarith only [upper,gate]
    dsimp [den]
    nlinarith only [mul_le_mul_of_nonneg_right line mm,mul_le_mul_of_nonneg_right scal dg,
      mul_le_mul_of_nonneg_left far ee]

theorem old_new {p : Pt} (hnew : Patch p) (hold : Old p) : False := by
  have row : ModRow p p p := ⟨0,0,by norm_num; ring,by norm_num; ring⟩
  have h := mixed_gain hold hnew hnew row
  have pos := floor_pos.trans_le (level_bounds hnew).1
  linarith only [h,pos]

#print axioms mixed_gain
#print axioms old_new
end
end HorizonSeamFrame
