import JointCornerBase
import JointCornerMass

/-! One retained old endpoint serves every middle of the removed 01 notch. -/
namespace JointCornerNotchMixed
open RefinedRowGeometry (Pt lift ModRow)
open JointCornerBase (params)
noncomputable section

def polygonCell : RationalTrapezoidMass.Cell :=
  ⟨153/265,1,0,0,-1,571/530⟩
def oddCell : RationalTrapezoidMass.Cell :=
  ⟨877/1060,237/265,-1,1407/1060,0,1/2⟩
def fixedPoint : Pt := (31/50,9/20)
def endpoint (p : Pt) : Pt := (1+2*p.1-31/50,2*p.2-1-9/20)
theorem fixed_old : polygonCell.contains fixedPoint := by
  norm_num [polygonCell,fixedPoint,RationalTrapezoidMass.Cell.contains]

theorem mixed_row {w : Pt} (hs : params.strip w)
    (crop : 2*(lift w 0 1).1+(lift w 0 1).2≤11328900000003869/7738000000000000) :
    let p := lift w 0 1
    oddCell.contains (endpoint p) ∧ ModRow fixedPoint p (endpoint p) ∧
    fixedPoint.1<(endpoint p).1 := by
  let p := lift w 0 1
  change oddCell.contains (endpoint p) ∧ ModRow fixedPoint p (endpoint p) ∧ _
  change 2*p.1+p.2≤_ at crop
  have x : 1/4<p.1 := by
    have a : 1-w.1<1/2 := hs.2.2.2.1
    dsimp [p,lift]; push_cast; linarith only [a]
  have s : (321/265:ℝ)+1/2000000000000<p.1+p.2 := by
    have n := hs.2.1
    dsimp [JointRidgeParameters.Data.n,params] at n
    dsimp [p,lift]; push_cast; linarith only [n]
  refine ⟨?_,?_,?_⟩
  · norm_num [oddCell,RationalTrapezoidMass.Cell.contains,endpoint]
    exact ⟨⟨by linarith only [x],by linarith only [s,crop]⟩,
      by linarith only [s],by linarith only [x,crop]⟩
  · refine ⟨1,-1,?_,?_⟩ <;> norm_num [endpoint,fixedPoint] <;> ring
  · dsimp [endpoint,fixedPoint]; linarith only [x]

theorem both_retained {w : Pt} (hs : params.strip w)
    (crop : 2*(lift w 0 1).1+(lift w 0 1).2≤11328900000003869/7738000000000000) :
    fixedPoint∈JointCornerMass.oldWitness ∧ endpoint (lift w 0 1)∈JointCornerMass.oldWitness := by
  exact ⟨Or.inl (RationalTrapezoidMass.mem_window_iff.mpr
      ⟨polygonCell,by simp [JointCornerBase.cells,polygonCell],fixed_old⟩),
    Or.inl (RationalTrapezoidMass.mem_window_iff.mpr
      ⟨oddCell,by simp [JointCornerBase.cells,oddCell],(mixed_row hs crop).1⟩)⟩

#print axioms mixed_row
#print axioms both_retained
end
end JointCornerNotchMixed
