import RidgeAnchorTree

namespace RidgeAnchor
open RefinedRowGeometry (Pt ModRow lift)
open HorizonRidgeParameters RidgeConvexBarrier
open RefinedTileHeight (chord)
noncomputable section

theorem anchor_y {e t : ℝ} (ep : 0<e) (es : e≤1/100000000)
    (tl : 7/50≤t) (th : t≤3/20) :
    11/25 < (zeroAnchor e t).2 ∧ (zeroAnchor e t).2 < 47/100 := by
  have den : 0<11/19-(t+32*e) := by linarith
  have lo : 3/5≤theta e t := by
    unfold theta; apply (le_div_iff₀ den).mpr; linarith only [tl,es]
  have hi : theta e t≤3/4 := by
    unfold theta; apply (div_le_iff₀ den).mpr; linarith only [th,ep]
  have small := mul_nonneg ep.le (show 0≤theta e t by linarith only [lo])
  have big := mul_nonneg ep.le (show 0≤1-theta e t by linarith only [hi])
  dsimp [zeroAnchor,level]
  constructor <;> nlinarith only [lo,hi,small,big,ep,es]

def reflected (p v : Pt) : Pt := (2*p.1-v.1,2*p.2-v.2)

theorem anchor_gap {e t : ℝ} (ep : 0<e) (es : e≤1/100000000)
    (tl : 7/50≤t) (th : t≤3/20) {V B} (c : Height (frame e ep es) V B) :
    V (zeroAnchor e t)≤V (node e 8 0)-1/8 ∧ V (oddAnchor e)≤V (node e 8 0)-1/8 := by
  let f := frame e ep es
  let X (i : ℤ) := 43/100+(i:ℝ)/16
  let Y (j : ℤ) := 883/1900+(j:ℝ)/16-e
  let K := V (node e 8 0)
  have rect0 (x y : ℝ) (l : X 3≤x) (r : x≤X 4) (b : Y (-6)≤y) (h : y≤Y (-4)) :
      InTile f (x,y) := by
    dsimp [X,Y] at l r b h
    apply Or.inl
    unfold Data.P RefinedRowGeometry.unitOpen
    refine ⟨⟨?_,?_,?_,?_⟩,?_,Or.inl ⟨?_,?_,?_,?_⟩⟩ <;> dsimp [f,frame] <;>
      push_cast at * <;> linarith only [l,r,b,h,ep,es]
  have rect1 (x y : ℝ) (l : X 8≤x) (r : x≤X 9) (b : Y (-5)≤y) (h : y≤Y (-4)) :
      InTile f (x,y) := by
    dsimp [X,Y] at l r b h
    apply Or.inl
    unfold Data.P RefinedRowGeometry.unitOpen
    refine ⟨⟨?_,?_,?_,?_⟩,?_,Or.inr (Or.inl ⟨?_,?_,?_⟩)⟩ <;> dsimp [f,frame] <;>
      push_cast at * <;> linarith only [l,r,b,h,ep,es]
  obtain ⟨v0,a0,b0,c0,d0,v1,a1,b1,c1,d1⟩ := tree_bounds ep es c
  have bounds (p v : Pt) (hp : InTile f p) (hv : InTile f v)
      (hV : V v≤K) (hw : InTile f (reflected p v)) (hW : V (reflected p v)≤K)
      (dy : 1/2≤v.2-(reflected p v).2) : V p≤K-1/8 := by
    have row : ModRow v p (reflected p v) := ⟨0,0,by dsimp [reflected]; push_cast; ring,
      by dsimp [reflected]; push_cast; ring⟩
    have strong := c.rows _ _ _ hv hp hw row
    dsimp only [chord] at strong
    have pos := mul_nonneg (sub_nonneg.mpr dy)
      (show 0≤v.2-(reflected p v).2+1/2 by linarith only [dy])
    nlinarith only [strong,sq_nonneg (v.1-(reflected p v).1),pos,hV,hW]
  obtain ⟨m0,m1⟩ := endpoints_in_tile ep es
  constructor
  · let p := zeroAnchor e t
    let v := node e (-1) 5
    let w := reflected p v
    obtain ⟨yl,yh⟩ := anchor_y ep es tl th
    have px : p.1=1/2+e/2 := rfl
    change 11/25<p.2 at yl
    change p.2<47/100 at yh
    have loc : X 3≤w.1 ∧ w.1≤X 4 ∧ Y (-6)≤w.2 ∧ w.2≤Y (-4) := by
      dsimp [w,reflected,v,node,X,Y]; rw [px]
      push_cast; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ep,es,yl,yh]
    have xsep : X 3<X 4 := by norm_num [X]
    have ysep : Y (-6)<Y (-4) := by dsimp [Y]; push_cast; linarith
    apply bounds p v (Or.inl (zero_anchor_P ep es tl th)) m0 v0
      (rect0 _ _ loc.1 loc.2.1 loc.2.2.1 loc.2.2.2)
      (rectangle_bound c xsep ysep rect0 a0 b0 c0 d0 loc.1 loc.2.1 loc.2.2.1 loc.2.2.2)
    dsimp [reflected,v,node]; push_cast; linarith only [yh,es]
  · let p := oddAnchor e
    let v := node e 0 6
    let w := reflected p v
    have loc : X 8≤w.1 ∧ w.1≤X 9 ∧ Y (-5)≤w.2 ∧ w.2≤Y (-4) := by
      dsimp [w,reflected,p,oddAnchor,v,node,X,Y]; push_cast
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ep,es]
    have xsep : X 8<X 9 := by norm_num [X]
    have ysep : Y (-5)<Y (-4) := by dsimp [Y]; push_cast; linarith
    apply bounds p v (Or.inl (odd_anchor_P ep es)) m1 v1
      (rect1 _ _ loc.1 loc.2.1 loc.2.2.1 loc.2.2.2)
      (rectangle_bound c xsep ysep rect1 a1 b1 c1 d1 loc.1 loc.2.1 loc.2.2.1 loc.2.2.2)
    dsimp [reflected,v,p,oddAnchor,node]; push_cast; linarith only [ep,es]

#print axioms anchor_gap
end
end RidgeAnchor
