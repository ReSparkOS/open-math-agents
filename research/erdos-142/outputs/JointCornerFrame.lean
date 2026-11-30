import JointCornerBase
import JointRidgeTile
import TopPatchTransfer

/-! Coordinate bounds for the three lifted triangles above a clipped ridge. -/
namespace JointCornerFrame
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open RefinedTileHeight (basePoint baseCoord chord)
open JointCornerBase (params)
open private base_coord_lift from RefinedTileHeight
open private same_half_base toBase from ThreeSupportGeometry
noncomputable section

def A : ℝ := 209/265
def D : ℝ := 9/848
def η : ℝ := 1/100000000
def cap : ℝ := 37801900001358019/2716038000000000000
def X : ℝ := 153/530
def level (w : Pt) : ℝ := w.1+w.2-1-A
def Triangle (w : Pt) : Prop := unitOpen w ∧ w.1<A+D ∧ w.2<1 ∧ η<level w ∧ w.1-A+level w<cap
def Tag (i j : ℤ) : Prop := (i=0 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)
def Old (p : Pt) : Prop := params.tile params.scorePatch p ∧ (1/2<p.1 ∨ 1/2<p.2 ∨ X+D<p.1) ∧
  (1/2<p.1 ∨ p.1+p.2≤321/265 ∨ 11328900000003869/7738000000000000≤2*p.1+p.2)
def Patch (p : Pt) : Prop := ∃ w i j, Triangle w ∧ Tag i j ∧ p=lift w i j

theorem patch_of_raw {p : Pt} (hp : ∃ (w:Pt) (i j:ℤ), unitOpen w ∧ w.1<209/265+9/848 ∧
    w.2<1 ∧ 1/100000000<w.1+w.2-1-209/265 ∧
    w.1-209/265+(w.1+w.2-1-209/265)<37801900001358019/2716038000000000000 ∧
    ((i=0 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) ∧ p=lift w i j) : Patch p := by
  obtain ⟨w,i,j,hw,hx,hy,hl,hc,ht,hp⟩ := hp
  exact ⟨w,i,j,⟨hw,hx,hy,hl,hc⟩,ht,hp⟩

theorem tag_bounds {i j : ℤ} (ht : Tag i j) : (0 ≤ i ∧ i ≤ 1) ∧ (0 ≤ j ∧ j ≤ 1) ∧ i+j ≤ 1 := by
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem base_lift {w : Pt} {i j : ℤ} (hw : Triangle w) (ht : Tag i j) : basePoint (lift w i j)=w := by
  have b := tag_bounds ht
  exact Prod.ext (base_coord_lift _ _ ⟨hw.1.1,hw.1.2.1⟩ b.1)
    (base_coord_lift _ _ hw.1.2.2 b.2.1)

theorem patch_unit {p : Pt} (hp : Patch p) : unitOpen p := by
  obtain ⟨w,i,j,hw,ht,rfl⟩ := hp
  obtain ⟨⟨x,X,y,Y⟩,_⟩ := hw
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [unitOpen,lift] <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem patch_base {p : Pt} (hp : Patch p) : Triangle (basePoint p) := by
  obtain ⟨w,i,j,hw,ht,rfl⟩ := hp
  rwa [base_lift hw ht]

theorem tri_half {w : Pt} (h : Triangle w) : (1/2<w.1 ∧ w.1<1) ∧ (1/2<w.2 ∧ w.2<1) := by
  obtain ⟨⟨_,wx,_,wy⟩,x,_,v,_⟩ := h
  dsimp [A,D,η,level] at x v
  exact ⟨⟨by linarith,wx⟩,⟨by linarith,wy⟩⟩

theorem all_new {x y z : Pt} (hx : Patch x) (hy : Patch y) (hz : Patch z) (r : ModRow x y z) :
    (basePoint x).1+(basePoint z).1=2*(basePoint y).1 ∧
    (basePoint x).2+(basePoint z).2=2*(basePoint y).2 ∧
    level (basePoint x)+level (basePoint z)=2*level (basePoint y) ∧
    chord x z=chord (basePoint x) (basePoint z)/4 := by
  obtain ⟨u,i,j,hu,ti,rfl⟩ := hx
  obtain ⟨m,k,l,hm,tk,rfl⟩ := hy
  obtain ⟨w,b,c,hw,tb,rfl⟩ := hz
  obtain ⟨s,t,rx,ry⟩ := r
  have iu := tag_bounds ti
  have bw := tag_bounds tb
  obtain ⟨ux,ix⟩ := same_half_base (tri_half hu).1 (tri_half hm).1 (tri_half hw).1 iu.1 bw.1 rx
  obtain ⟨uy,iy⟩ := same_half_base (tri_half hu).2 (tri_half hm).2 (tri_half hw).2 iu.2.1 bw.2.1 ry
  rw [base_lift hu ti,base_lift hm tk,base_lift hw tb]
  subst b
  subst c
  exact ⟨ux,uy,by unfold level; linarith only [ux,uy],TopPatchTransfer.same_tag_chord u w i j⟩

theorem carries {x z w : Pt} {i j : ℤ} (ux : unitOpen x) (uz : unitOpen z) (uw : Triangle w)
    (r : ModRow x (lift w i j) z) :
    ∃ k l : ℤ, (k=0 ∨ k=1) ∧ (l=0 ∨ l=1) ∧ x.1+z.1=w.1+k ∧ x.2+z.2=w.2+l :=
  toBase ux uz uw.1 r

theorem zero_level_min {w : Pt} (hs : params.strip w) (hpatch : params.scorePatch w) :
    18/25 < (lift w 0 0).1+(lift w 0 0).2 := by
  have a0 : 0 < RefinedRowGeometry.a w := by unfold RefinedRowGeometry.a; linarith only [hs.1.2.1]
  have a1 := hs.2.2.2.1
  have n0 := hs.2.1
  have roof : (1/5:ℝ)  ≤  params.roof (RefinedRowGeometry.a w/2) := by
    simp only [JointRidgeParameters.Data.roof,le_min_iff]
    refine ⟨?_,?_,le_trans ?_ (le_max_left _ _)⟩
    · dsimp [params] at *; linarith
    · norm_num [JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,params]
    · norm_num [JointRidgeParameters.Data.h,params]
  have c1 : (77/1000:ℝ)  ≤  params.C-RefinedRowGeometry.a w := by
    dsimp [JointRidgeParameters.Data.C,params] at *; linarith
  have c2 : params.C-RefinedRowGeometry.a w/2  ≤  3/5 := by
    dsimp [JointRidgeParameters.Data.C,params]; linarith
  have a := mul_le_mul roof c1 (by norm_num) (by linarith only [roof])
  have nonneg : 0  ≤  params.roof (RefinedRowGeometry.a w/2)*(params.C-RefinedRowGeometry.a w) := by linarith only [a]
  have step := mul_le_mul_of_nonneg_right (show (1:ℝ)  ≤  1+params.e by norm_num [params]) nonneg
  have b := mul_le_mul_of_nonneg_left c2 (show 0 ≤ params.n w by linarith only [n0,params.epos])
  unfold JointRidgeParameters.Data.scorePatch at hpatch
  rw [mul_assoc] at hpatch
  have nmin : (1/40:ℝ)<params.n w := by linarith only [a,step,hpatch,b]
  dsimp [JointRidgeParameters.Data.n,params] at nmin
  dsimp [lift]; push_cast; linarith only [nmin]

#print axioms all_new
#print axioms zero_level_min
end
end JointCornerFrame

