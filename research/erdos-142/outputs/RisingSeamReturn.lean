import RisingSeamFrame

/-! The existing joint tile has two narrow horizontal bands. These exclude
bad mixed returns for all positions of the three permitted seam labels. -/
namespace RisingSeamFrame
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open RefinedTileHeight (basePoint)
open JointCornerBase (params)
noncomputable section

private def Bands (p : Pt) : Prop :=
  (p.2<1/15 → 11/10<2*p.1+p.2) ∧
  (1/2 ≤ p.2 → p.2<17/30 → 1/2<p.1 ∧ p.1<3/5)

private theorem lifted_bands {w : Pt} {i j : ℤ} (lw : 2/5<w.2) (up : w.2<1)
    (tj : j=0 ∨ j=1) : Bands (lift w i j) := by
  rcases tj with rfl|rfl <;> norm_num [lift,Bands]
  all_goals first | linarith | exact ⟨fun _ => by linarith,fun _ _ => by linarith⟩

private theorem old_bands {p : Pt} (hp : Old p) : Bands p := by
  rcases hp.1 with hold | hpatch
  · rcases (JointCornerMass.old_mem hold).1 with hP|⟨w,i,j,⟨h,ht⟩,rfl⟩
    · obtain ⟨⟨px,pX,py,pY⟩,cap,cases⟩ := hP
      rcases cases with ⟨x,s,S,slant⟩|⟨x,y,s⟩|⟨x,y,s,_⟩ <;>
        norm_num [params] at * <;> unfold Bands <;>
        (constructor
         · intro lo
           linarith
         · intro lo hi
           constructor <;> linarith)
    · obtain ⟨hw,hn,_,_,_⟩ := h
      have wlow : 2/5<w.2 := by
        dsimp [JointRidgeParameters.Data.n,params] at hn
        linarith only [hn,hw.2.1]
      apply lifted_bands wlow hw.2.2.2
      rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl,_⟩ <;> decide
  · obtain ⟨w,i,j,hw,_,_,lo,_,ht,rfl⟩ := JointCornerMass.new_mem hpatch
    apply lifted_bands (by linarith only [lo,hw.2.1]) hw.2.2.2
    rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

theorem mixed_gain {p q r : Pt} (hp : Old p) (hq : Patch q) (hr : Patch r)
    (row : ModRow p q r) : 2*level (basePoint q) ≤ level (basePoint r) := by
  have pu := old_unit hp
  have ru := patch_unit hr
  obtain ⟨m,k,l,hm,tm,rfl⟩ := hq
  obtain ⟨e,i,j,he,te,rfl⟩ := hr
  obtain ⟨k',l',hk,hl,rx,ry⟩ := carries pu ru hm row
  rw [base_lift hm tm, base_lift he te]
  dsimp [level]
  by_contra! ng
  obtain ⟨⟨mx,mX⟩,my,mY⟩ := base_box hm
  obtain ⟨⟨ex,eX⟩,ey,eY⟩ := base_box he
  have mtop := hm.2.1
  dsimp [b] at ex eX mx mX mtop
  obtain ⟨px,pX,py,pY⟩ := pu
  obtain ⟨bot,mid⟩ := old_bands hp
  rcases te with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,tagx⟩ <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    norm_num [lift] at rx ry
  all_goals first
    | linarith only [rx,ry,px,pX,py,pY,mx,mX,my,mY,ex,eX,ey,eY,ng]
    | have low : p.2<1/15 := by linarith only [ry,mY,ey]
      linarith only [bot low,rx,ry,mtop,ex,ey]
    | have low : 1/2 ≤ p.2 := by linarith only [ry,ng]
      have high : p.2<17/30 := by linarith only [ry,mY,ey]
      obtain ⟨b,B⟩ := mid low high
      first | linarith only [rx,b,B,px,pX,mx,mX,ex,eX]
            | dsimp [RisingSeamFrame.b] at tagx
              linarith only [rx,b,B,ng,mtop,tagx]

theorem old_new {p : Pt} (hnew : Patch p) (hold : Old p) : False := by
  have r : ModRow p p p := ⟨0,0,by norm_num; ring,by norm_num; ring⟩
  have out := mixed_gain hold hnew hnew r
  have pos := (base_box (patch_base hnew)).2.1
  dsimp [level] at out
  linarith

#print axioms mixed_gain
#print axioms old_new
end
end RisingSeamFrame
