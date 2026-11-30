import JointCornerFrame
import JointCornerMass

/-! A tilted seam patch with a rising boundary for its third tag. -/
namespace RisingSeamFrame
open Set MeasureTheory
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open RefinedTileHeight (basePoint chord)
open private same_half_base toBase from ThreeSupportGeometry
noncomputable section

def b : ℝ := 4321967500001358019/5432076000000000000
def c : ℝ := 293/457
def t : ℝ := 5/37

def Base (w : Pt) : Prop :=
  1/2<w.1 ∧ 2*w.1+w.2<2*b ∧ (1/100000000:ℝ)<w.2 ∧ w.2<t*(1+w.1-2*c)

def Tag (w : Pt) (i j : ℤ) : Prop :=
  (i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ (i=0 ∧ j=1 ∧ 4*b-2<2*w.1+w.2)

def Patch (p : Pt) : Prop := ∃ w i j, Base w ∧ Tag w i j ∧ p=lift w i j
def Old (p : Pt) : Prop := p∈JointCornerMass.witness ∧ t*(p.1-c)<p.2
def level (w : Pt) : ℝ := w.2

theorem base_box {w : Pt} (h : Base w) :
    (1/2<w.1 ∧ w.1<b) ∧ ((1/100000000:ℝ)<w.2 ∧ w.2<1/15) := by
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

theorem old_unit {p : Pt} (h : Old p) : unitOpen p := by
  rcases h.1 with hp | hp
  · exact JointCornerBase.params.tile_unit p (JointCornerMass.old_mem hp).1
  · exact JointCornerFrame.patch_unit (JointCornerFrame.patch_of_raw (JointCornerMass.new_mem hp))

theorem measurable_old : MeasurableSet {p | Old p} := by
  apply MeasurableSet.inter (JointCornerMass.measurable_old.union JointCornerMass.measurable_new)
  exact measurableSet_lt (f := fun p : Pt => t*(p.1-c)) (g := fun p : Pt => p.2)
    (by fun_prop) measurable_snd

private def raw (p : Pt) (i j : ℤ) : Pt := (2*p.1-i,2*p.2-j)

private theorem raw_lift (p : Pt) (i j : ℤ) : lift (raw p i j) i j = p := by
  ext <;> simp [lift,raw]

private theorem lift_raw (w : Pt) (i j : ℤ) : raw (lift w i j) i j=w := by
  ext <;> simp [lift,raw] <;> ring

theorem measurable_patch : MeasurableSet {p | Patch p} := by
  have eq : {p | Patch p} = {p | Base (raw p 0 0)} ∪ {p | Base (raw p 1 1)} ∪
      {p | Base (raw p 0 1) ∧ 4*b-2<2*(raw p 0 1).1+(raw p 0 1).2} := by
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

theorem all_new {x y z : Pt} (hx : Patch x) (hy : Patch y) (hz : Patch z)
    (r : ModRow x y z) :
    (basePoint x).1+(basePoint z).1=2*(basePoint y).1 ∧
    (basePoint x).2+(basePoint z).2=2*(basePoint y).2 ∧
    level (basePoint x)+level (basePoint z)=2*level (basePoint y) ∧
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
  exact ⟨sx,by linarith only [sy],by dsimp [level]; linarith only [sy],
    TopPatchTransfer.same_tag_chord u w i j⟩

#print axioms all_new
#print axioms measurable_patch
end
end RisingSeamFrame
