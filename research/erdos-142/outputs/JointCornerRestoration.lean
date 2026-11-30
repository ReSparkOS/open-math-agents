import JointCornerFrame
import JointCornerMass

/-! Pointwise restoration obstruction for both cropped old sheets, using the actual
finite inner window for both partners. All rows below are ordinary real midpoints. -/
namespace JointCornerRestoration
open RefinedRowGeometry (Pt lift ModRow)
open JointCornerBase (params)
open JointCornerFrame (A D X η cap)
open private rightCell from JointCornerMass
noncomputable section

def HasRetainedRow (p : Pt) : Prop :=
  ∃ q ∈ JointCornerMass.oldWitness, ∃ m ∈ JointCornerMass.newWitness,
    p.1+q.1=2*m.1 ∧ p.2+q.2=2*m.2 ∧ p.1<q.1

private theorem from_cells {p : Pt} {s v : ℝ}
    (sl : cap/2<s) (sr : s<D) (vl : η<v) (vr : s+v<cap)
    (xl : 1/2<A+s-p.1) (xr : A+s-p.1<193/351)
    (lo : 104848/93015<2*(A+s-p.1)+(1-s+v-p.2))
    (hi : (A+s-p.1)+(1-s+v-p.2)<571/530)
    (ne : p.1<A+s-p.1) : HasRetainedRow p := by
  let q : Pt := (A+s-p.1,1-s+v-p.2)
  let m : Pt := ((A+s)/2,(1-s+v)/2)
  refine ⟨q,Or.inl ?_,m,?_,by dsimp [q,m]; ring,by dsimp [q,m]; ring,ne⟩
  · apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨1/2,193/351,-2,104848/93015,-1,571/530⟩,by simp [JointCornerBase.cells],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,q]
    exact ⟨⟨xl,xr⟩,by linarith only [lo],by linarith only [hi]⟩
  · apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨rightCell 0 0,by simp [JointCornerMass.triangles],?_⟩
    norm_num [RationalTrapezoidMass.Cell.contains,rightCell,m,A]
    dsimp [A,D,η,cap] at sl sr vl vr
    exact ⟨⟨by linarith only [sl],by linarith only [sr]⟩,by linarith only [vl],by linarith only [vr]⟩

theorem vertical_zero_cover {w : Pt} (hs : params.strip w) (score : params.scorePatch w)
    (crop : (lift w 0 0).1<X+D) : HasRetainedRow (lift w 0 0) := by
  let p := lift w 0 0
  have pmin := JointCornerFrame.zero_level_min hs score
  change 18/25<p.1+p.2 at pmin
  change p.1<X+D at crop
  have xlo : 1/4<p.1 := by
    have t := hs.2.2.2.1
    change 1-w.1<1/2 at t
    dsimp [p,lift]; push_cast; linarith
  have yhi : p.2<1/2 := by
    have t := hs.1.2.2.2
    dsimp [p,lift]; push_cast; linarith
  let s := (max (p.1-X) (cap/2)+D)/2
  have dm : cap/2<D := by norm_num [cap,D]
  have sd : max (p.1-X) (cap/2)<D := max_lt (by linarith only [crop]) dm
  have sl : cap/2<s := by dsimp [s]; linarith only [le_max_right (p.1-X) (cap/2),sd]
  have sr : s<D := by dsimp [s]; linarith only [sd]
  have sx : p.1-X<s := by dsimp [s]; linarith only [le_max_left (p.1-X) (cap/2),sd]
  apply from_cells (s:=s) (v:=2*η) sl sr
  all_goals dsimp [X,A,D,η,cap] at *; linarith

theorem odd_notch_cover {w : Pt} (hs : params.strip w)
    (crop : 2*(lift w 0 1).1+(lift w 0 1).2<11328900000003869/7738000000000000) :
    HasRetainedRow (lift w 0 1) := by
  let p := lift w 0 1
  change 2*p.1+p.2<_ at crop
  have xlo : 1/4<p.1 := by
    have t := hs.2.2.2.1
    change 1-w.1<1/2 at t
    dsimp [p,lift]; push_cast; linarith
  have ps : (321/265:ℝ)+1/2000000000000<p.1+p.2 := by
    have t := hs.2.1
    dsimp [JointRidgeParameters.Data.n,params] at t
    dsimp [p,lift]; push_cast; linarith
  let s : ℝ := (cap/2+D)/2
  let v : ℝ := cap-s-(11328900000003869/7738000000000000-(2*p.1+p.2))/2
  apply from_cells (s:=s) (v:=v)
  all_goals dsimp [s,v,A,D,η,cap]; linarith only [crop,xlo,ps]

#print axioms vertical_zero_cover
#print axioms odd_notch_cover
end
end JointCornerRestoration
