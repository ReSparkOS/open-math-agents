import JointCornerFrame
import SeamPerspectiveRank

/-! A tilted seam patch with a rising boundary for its third tag. -/
namespace HorizonSeamFrame
open Set MeasureTheory
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open RefinedTileHeight (basePoint chord)
open private same_half_base toBase from ThreeSupportGeometry
noncomputable section

def b : ℝ := 62995820000019/76000000000000
def c : ℝ := 191/300
def t : ℝ := 13/50

def Base (w : Pt) : Prop :=
  1/2<w.1 ∧ 2*w.1+w.2<2*b ∧ (1/100000000:ℝ)<w.2 ∧ w.2<t*(1+w.1-2*c)

def Tag (w : Pt) (i j : ℤ) : Prop :=
  (i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ (i=0 ∧ j=1 ∧ (741/1000)*(2*b-1-w.1)<w.2)

def Patch (p : Pt) : Prop := ∃ w i j, Base w ∧ Tag w i j ∧ p=lift w i j
theorem base_box {w : Pt} (h : Base w) :
    (1/2<w.1 ∧ w.1<b) ∧ ((1/100000000:ℝ)<w.2 ∧ w.2<13/100) := by
  obtain ⟨x,top,y,roof⟩ := h
  norm_num [b,c,t] at *
  exact ⟨⟨x,by linarith⟩,y,by linarith⟩

theorem base_unit {w : Pt} (h : Base w) : unitOpen w := by
  obtain ⟨⟨_,_⟩,_,_⟩ := base_box h
  unfold unitOpen
  dsimp [b] at *
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem tag_bounds {w : Pt} {i j : ℤ} (t : Tag w i j) :
    (0 ≤ i ∧ i ≤ 1) ∧ (0 ≤ j ∧ j ≤ 1) := by
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;> decide

theorem base_lift {w : Pt} {i j : ℤ} (h : Base w) (t : Tag w i j) :
    basePoint (lift w i j)=w :=
  TopPatchTransfer.basePoint_lift (base_unit h) (tag_bounds t).1 (tag_bounds t).2

theorem patch_base {p : Pt} (h : Patch p) : Base (basePoint p) := by
  obtain ⟨w,i,j,hw,ht,rfl⟩ := h
  rwa [base_lift hw ht]

theorem patch_unit {p : Pt} (h : Patch p) : unitOpen p := by
  obtain ⟨w,i,j,h,t,rfl⟩ := h
  obtain ⟨x,X,y,Y⟩ := base_unit h
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;>
    norm_num [lift,unitOpen] <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private def raw (p : Pt) (i j : ℤ) : Pt := (2*p.1-i,2*p.2-j)

private theorem raw_lift (p : Pt) (i j : ℤ) : lift (raw p i j) i j = p := by
  ext <;> simp [lift,raw]

private theorem lift_raw (w : Pt) (i j : ℤ) : raw (lift w i j) i j=w := by
  ext <;> simp [lift,raw] <;> ring

theorem measurable_patch : MeasurableSet {p | Patch p} := by
  have eq : {p | Patch p} = {p | Base (raw p 0 0)} ∪ {p | Base (raw p 1 1)} ∪
      {p | Base (raw p 0 1) ∧ (741/1000)*(2*b-1-(raw p 0 1).1)<(raw p 0 1).2} := by
    ext p
    change Patch p ↔ (_ ∨ _) ∨ _
    constructor
    · rintro ⟨w,i,j,hw,ht,rfl⟩
      rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,hx⟩
      · exact Or.inl (Or.inl (by simpa only [mem_ofPred_eq,lift_raw] using hw))
      · exact Or.inl (Or.inr (by simpa only [mem_ofPred_eq,lift_raw] using hw))
      · exact Or.inr (by simpa only [mem_ofPred_eq,lift_raw] using And.intro hw hx)
    · rintro ((h|h)|⟨h,e⟩)
      · exact ⟨_,0,0,h,Or.inl ⟨rfl,rfl⟩,(raw_lift p 0 0).symm⟩
      · exact ⟨_,1,1,h,Or.inr (Or.inl ⟨rfl,rfl⟩),(raw_lift p 1 1).symm⟩
      · exact ⟨_,0,1,h,Or.inr (Or.inr ⟨rfl,rfl,e⟩),(raw_lift p 0 1).symm⟩
  rw [eq]
  simp only [Base, raw, Set.ofPred_and]
  repeat' first | apply MeasurableSet.union | apply MeasurableSet.inter
  all_goals apply measurableSet_lt <;> fun_prop

theorem carries {x z w : Pt} {i j : ℤ} (hx : unitOpen x) (hz : unitOpen z)
    (hw : Base w) (row : ModRow x (lift w i j) z) :
    ∃ k l : ℤ, (k=0 ∨ k=1) ∧ (l=0 ∨ l=1) ∧ x.1+z.1=w.1+k ∧ x.2+z.2=w.2+l :=
  toBase hx hz (base_unit hw) row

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
    ⟨(base_box h).1.1,(base_unit h).2.1⟩
  have ybound {v : Pt} (h : Base v) : 1/2<v.2+1/2 ∧ v.2+1/2<1 := by
    obtain ⟨_,lo,hi⟩ := base_box h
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

def den (w : Pt) : ℝ := w.1-17/100
def level (w : Pt) : ℝ := SeamPerspectiveRank.rank 10000 w.2 (den w)
def levelFloor : ℝ := (33/100)*((1/100000000)/(66/100))^10000

theorem floor_pos : 0<levelFloor := by unfold levelFloor; positivity

theorem measurable_level : Measurable level := by
  apply SeamPerspectiveRank.measurable_rank _ measurable_snd
  unfold den
  fun_prop

theorem den_bounds {w : Pt} (hw : Base w) : 33/100 ≤ den w ∧ den w ≤ 66/100 := by
  obtain ⟨⟨l,h⟩,_⟩ := base_box hw
  dsimp [den,b] at *
  exact ⟨by linarith,by linarith⟩

theorem level_bounds {p : Pt} (hp : Patch p) :
    levelFloor ≤ level (basePoint p) ∧ level (basePoint p) ≤ 1 := by
  have h := patch_base hp
  obtain ⟨⟨_,_⟩,y,Y⟩ := base_box h
  obtain ⟨l,r⟩ := den_bounds h
  apply SeamPerspectiveRank.bounds _ (by norm_num) y.le (by norm_num) l r (by linarith) (by norm_num)

theorem all_new {x y z : Pt} (hx : Patch x) (hy : Patch y) (hz : Patch z)
    (r : ModRow x y z) :
    (basePoint x).1+(basePoint z).1=2*(basePoint y).1 ∧
    (basePoint x).2+(basePoint z).2=2*(basePoint y).2 ∧
    2*level (basePoint y) ≤ level (basePoint x)+level (basePoint z) ∧
    chord x z=chord (basePoint x) (basePoint z)/4 := by
  obtain ⟨ux,uy,ch⟩ := all_new_coords hx hy hz r
  refine ⟨ux,uy,?_,ch⟩
  apply SeamPerspectiveRank.midpoint 10000
    (base_unit (patch_base hx)).2.2.1.le (base_unit (patch_base hz)).2.2.1.le
    (by linarith only [(den_bounds (patch_base hx)).1])
    (by linarith only [(den_bounds (patch_base hz)).1]) uy
  dsimp [den]
  linarith only [ux]

#print axioms all_new
#print axioms measurable_patch
#print axioms level_bounds
end
end HorizonSeamFrame
