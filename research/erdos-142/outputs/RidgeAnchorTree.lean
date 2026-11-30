import RidgeAnchorRect

namespace RidgeAnchor
open RefinedRowGeometry (Pt ModRow lift)
open HorizonRidgeParameters RidgeConvexBarrier
noncomputable section

theorem seed_zero_score {e : ℝ} (ep : 0<e) (es : e≤1/100000000) :
    (frame e ep es).scorePatch (top e (7/50)) := by
  let f := frame e ep es
  have roof : f.roof (Data.a (top e (7/50))/2) ≤ 7/19 :=
    ((min_le_right ..).trans (min_le_left ..)).trans (by norm_num [f,frame,Data.H,Data.h,Data.V])
  have a : Data.a (top e (7/50)) = 7/50 := by norm_num [Data.a,RefinedRowGeometry.a,top,site]
  have n : f.n (top e (7/50)) = 7/19-2*e := by dsimp [Data.n,f,frame,top,site]; ring
  have left := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roof (show 0≤1+e by linarith)) (show 0≤11/19-e-7/50 by linarith)
  change (1+e)*f.roof _*(f.C-Data.a _) < f.n _*(f.C-Data.a _/2)
  rw [a,n]
  change (1+e)*f.roof (7/50/2)*(11/19-e-7/50)<(7/19-2*e)*(11/19-e-7/50/2)
  rw [a] at left
  nlinarith only [left,ep,es,sq_nonneg e]

private theorem seed_strip {e : ℝ} (ep : 0<e) (es : e≤1/100000000) :
    (frame e ep es).strip (top e (7/50)) := by
  rw [← line_zero]
  apply strip_line ep es <;> norm_num

private theorem old0 {f : Data} {p : Pt} (box : RefinedRowGeometry.unitOpen p)
    (cap : p.1+p.2<(3-f.L)/2) (h : 1/2<p.1 ∧ f.L<p.1+p.2 ∧ p.1+p.2<f.L+1/2 ∧
      f.δ<p.1-1/2+(p.1+p.2-f.L)) : InTile f p := Or.inl ⟨box,cap,Or.inl h⟩
private theorem old1 {f : Data} {p : Pt} (box : RefinedRowGeometry.unitOpen p)
    (cap : p.1+p.2<(3-f.L)/2) (h : 1/2<p.1 ∧ p.2<1/2-2*f.e ∧ f.L+1/2+f.e<p.1+p.2) :
    InTile f p := Or.inl ⟨box,cap,Or.inr (Or.inl h)⟩
private theorem old2 {f : Data} {p : Pt} (box : RefinedRowGeometry.unitOpen p)
    (cap : p.1+p.2<(3-f.L)/2) (h : p.1<1/2 ∧ 1/2<p.2 ∧ f.L+1/2+f.e<p.1+p.2 ∧
      3/2+f.e-2*f.e<2*p.1+p.2) : InTile f p := Or.inl ⟨box,cap,Or.inr (Or.inr h)⟩

section
variable {e : ℝ} (ep : 0<e) (es : e≤1/100000000)

private theorem p8_0 : InTile (frame e ep es) (node e 8 0) := by
  exact Or.inr ⟨top e (7/50),1,0,⟨seed_strip ep es,Or.inl ⟨rfl,rfl⟩⟩,by
    apply Prod.ext <;> dsimp [node,lift,top,site] <;> push_cast <;> ring⟩

private theorem p0_8 : InTile (frame e ep es) (node e 0 8) := by
  exact Or.inr ⟨top e (7/50),0,1,⟨seed_strip ep es,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,by
    apply Prod.ext <;> dsimp [node,lift,top,site] <;> push_cast <;> ring⟩

private theorem p0_0 : InTile (frame e ep es) (node e 0 0) := by
  exact Or.inr ⟨top e (7/50),0,0,⟨seed_strip ep es,Or.inr (Or.inr ⟨rfl,rfl,seed_zero_score ep es⟩)⟩,by
    apply Prod.ext <;> dsimp [node,lift,top,site] <;> push_cast <;> ring⟩

private theorem p8_12 : InTile (frame e ep es) (node e 8 (-4)) := by
  apply old1 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p4_12 : InTile (frame e ep es) (node e 4 (-4)) := by
  apply old0 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p4_0 : InTile (frame e ep es) (node e 4 0) := by
  apply old1 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p0_4 : InTile (frame e ep es) (node e 0 4) := by
  apply old2 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p4_10 : InTile (frame e ep es) (node e 4 (-6)) := by
  apply old0 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p6_0 : InTile (frame e ep es) (node e 6 0) := by
  let p := node e 6 0
  let w : Pt := (2*p.1-1,2*p.2-0)
  refine Or.inr ⟨w,1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
  · refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,Or.inl ?_⟩ <;>
      dsimp [w,p,node,Data.n,Data.a,RefinedRowGeometry.a,Data.H,Data.h,Data.V,frame] <;>
      push_cast <;> linarith only [ep,es]
  · apply Prod.ext <;> dsimp [p,w,node,lift] <;> push_cast <;> ring

private theorem p6_14 : InTile (frame e ep es) (node e 6 (-2)) := by
  apply old1 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p0_6 : InTile (frame e ep es) (node e 0 6) := by
  let p := node e 0 6
  let w : Pt := (2*p.1-0,2*p.2-1)
  refine Or.inr ⟨w,0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
  · refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,Or.inl ?_⟩ <;>
      dsimp [w,p,node,Data.n,Data.a,RefinedRowGeometry.a,Data.H,Data.h,Data.V,frame] <;>
      push_cast <;> linarith only [ep,es]
  · apply Prod.ext <;> dsimp [p,w,node,lift] <;> push_cast <;> ring

private theorem p2_14 : InTile (frame e ep es) (node e 2 (-2)) := by
  apply old0 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p2_0 : InTile (frame e ep es) (node e 2 0) := by
  apply old0 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p8_11 : InTile (frame e ep es) (node e 8 (-5)) := by
  apply old1 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p9_11 : InTile (frame e ep es) (node e 9 (-5)) := by
  apply old1 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p9_12 : InTile (frame e ep es) (node e 9 (-4)) := by
  apply old1 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p3_12 : InTile (frame e ep es) (node e 3 (-4)) := by
  apply old0 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p6_12 : InTile (frame e ep es) (node e 6 (-4)) := by
  apply old0 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p15_5 : InTile (frame e ep es) (node e (-1) 5) := by
  apply old2 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

private theorem p3_10 : InTile (frame e ep es) (node e 3 (-6)) := by
  apply old0 <;> dsimp [RefinedRowGeometry.unitOpen,node,frame] <;>
    push_cast <;> repeat' first | apply And.intro | linarith only [ep,es]

theorem endpoints_in_tile : InTile (frame e ep es) (node e (-1) 5) ∧
    InTile (frame e ep es) (node e 0 6) := ⟨p15_5 ep es,p0_6 ep es⟩
end

theorem tree_bounds {e : ℝ} (ep : 0<e) (es : e≤1/100000000)
    {V B} (c : Height (frame e ep es) V B) :
    V (node e (-1) 5)≤V (node e 8 0) ∧
    V (node e 3 (-6))≤V (node e 8 0) ∧
    V (node e 3 (-4))≤V (node e 8 0) ∧
    V (node e 4 (-6))≤V (node e 8 0) ∧
    V (node e 4 (-4))≤V (node e 8 0) ∧
    V (node e 0 6)≤V (node e 8 0) ∧
    V (node e 8 (-5))≤V (node e 8 0) ∧
    V (node e 8 (-4))≤V (node e 8 0) ∧
    V (node e 9 (-5))≤V (node e 8 0) ∧
    V (node e 9 (-4))≤V (node e 8 0) := by
  have v8_0 : V (node e 8 0)≤V (node e 8 0) := le_rfl
  have v0_8 := c.descend (p8_0 ep es) (p8_0 ep es) (p0_8 ep es)
    (show ModRow (node e 8 0) (node e 0 8) (node e 8 0) from
      ⟨1,-1,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v8_0 v8_0
  have v0_0 := c.descend (p8_0 ep es) (p8_0 ep es) (p0_0 ep es)
    (show ModRow (node e 8 0) (node e 0 0) (node e 8 0) from
      ⟨1,0,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v8_0 v8_0
  have v8_12 := c.descend (p0_0 ep es) (p0_8 ep es) (p8_12 ep es)
    (show ModRow (node e 0 0) (node e 8 (-4)) (node e 0 8) from
      ⟨-1,1,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_0 v0_8
  have v4_12 := c.descend (p0_8 ep es) (p8_0 ep es) (p4_12 ep es)
    (show ModRow (node e 0 8) (node e 4 (-4)) (node e 8 0) from
      ⟨0,1,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_8 v8_0
  have v4_0 := c.descend (p0_0 ep es) (p8_0 ep es) (p4_0 ep es)
    (show ModRow (node e 0 0) (node e 4 0) (node e 8 0) from
      ⟨0,0,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_0 v8_0
  have v0_4 := c.descend (p0_0 ep es) (p0_8 ep es) (p0_4 ep es)
    (show ModRow (node e 0 0) (node e 0 4) (node e 0 8) from
      ⟨0,0,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_0 v0_8
  have v4_10 := c.descend (p0_8 ep es) (p8_12 ep es) (p4_10 ep es)
    (show ModRow (node e 0 8) (node e 4 (-6)) (node e 8 (-4)) from
      ⟨0,1,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_8 v8_12
  have v6_0 := c.descend (p8_0 ep es) (p4_0 ep es) (p6_0 ep es)
    (show ModRow (node e 8 0) (node e 6 0) (node e 4 0) from
      ⟨0,0,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v8_0 v4_0
  have v6_14 := c.descend (p8_0 ep es) (p4_12 ep es) (p6_14 ep es)
    (show ModRow (node e 8 0) (node e 6 (-2)) (node e 4 (-4)) from
      ⟨0,0,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v8_0 v4_12
  have v0_6 := c.descend (p0_8 ep es) (p0_4 ep es) (p0_6 ep es)
    (show ModRow (node e 0 8) (node e 0 6) (node e 0 4) from
      ⟨0,0,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_8 v0_4
  have v2_14 := c.descend (p0_0 ep es) (p4_12 ep es) (p2_14 ep es)
    (show ModRow (node e 0 0) (node e 2 (-2)) (node e 4 (-4)) from
      ⟨0,0,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_0 v4_12
  have v2_0 := c.descend (p0_0 ep es) (p4_0 ep es) (p2_0 ep es)
    (show ModRow (node e 0 0) (node e 2 0) (node e 4 0) from
      ⟨0,0,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_0 v4_0
  have v8_11 := c.descend (p0_0 ep es) (p0_6 ep es) (p8_11 ep es)
    (show ModRow (node e 0 0) (node e 8 (-5)) (node e 0 6) from
      ⟨-1,1,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_0 v0_6
  have v9_11 := c.descend (p0_8 ep es) (p2_14 ep es) (p9_11 ep es)
    (show ModRow (node e 0 8) (node e 9 (-5)) (node e 2 (-2)) from
      ⟨-1,1,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_8 v2_14
  have v9_12 := c.descend (p0_8 ep es) (p2_0 ep es) (p9_12 ep es)
    (show ModRow (node e 0 8) (node e 9 (-4)) (node e 2 0) from
      ⟨-1,1,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_8 v2_0
  have v3_12 := c.descend (p0_8 ep es) (p6_0 ep es) (p3_12 ep es)
    (show ModRow (node e 0 8) (node e 3 (-4)) (node e 6 0) from
      ⟨0,1,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_8 v6_0
  have v6_12 := c.descend (p8_12 ep es) (p4_12 ep es) (p6_12 ep es)
    (show ModRow (node e 8 (-4)) (node e 6 (-4)) (node e 4 (-4)) from
      ⟨0,0,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v8_12 v4_12
  have v15_5 := c.descend (p8_12 ep es) (p6_14 ep es) (p15_5 ep es)
    (show ModRow (node e 8 (-4)) (node e (-1) 5) (node e 6 (-2)) from
      ⟨1,-1,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v8_12 v6_14
  have v3_10 := c.descend (p0_8 ep es) (p6_12 ep es) (p3_10 ep es)
    (show ModRow (node e 0 8) (node e 3 (-6)) (node e 6 (-4)) from
      ⟨0,1,by dsimp [node]; push_cast; ring,by dsimp [node]; push_cast; ring⟩)
    v0_8 v6_12
  exact ⟨v15_5,v3_10,v3_12,v4_10,v4_12,v0_6,v8_11,v8_12,v9_11,v9_12⟩

#print axioms tree_bounds
end
end RidgeAnchor
