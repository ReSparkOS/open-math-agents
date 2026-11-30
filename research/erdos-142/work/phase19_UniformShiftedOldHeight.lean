import RefinedOldHeight

/-! Old EHPS folded height for a common shift of its lower level, gap level and top cutoff. -/
namespace UniformShiftedOldHeight
open RefinedRowGeometry (Pt ModRow)
open RefinedTileHeight (chord)
open RefinedRowGeometry (unitOpen)
open RefinedOldHeight (level shift folded)
open private int_carry square_chord from RefinedOldHeight
noncomputable section

def oldCases (t e : ℝ) (p : Pt) : Prop :=
  (1/2<p.1 ∧ 2/3+t<p.1+p.2 ∧ p.1+p.2<7/6+t) ∨
  (1/2<p.1 ∧ p.2<1/2 ∧ 7/6+t+e<p.1+p.2) ∨
  (p.1<1/2 ∧ 1/2<p.2 ∧ 7/6+t+e<p.1+p.2 ∧ 3/2+e<2*p.1+p.2)

def P (t e : ℝ) (p : Pt) : Prop := unitOpen p ∧ p.1+p.2<31/24+t ∧ oldCases t e p

def oldHeight (e : ℝ) (p : Pt) : ℝ := (24/e^2)*(level p)^2 + 6*(folded p)^2
def M (e : ℝ) : ℝ := 96/e^2 + 2

private theorem case_shift {t e : ℝ} {p : Pt} (h : oldCases t e p) :
    (1/2<p.1 ∧ 2/3+t<p.1+p.2 ∧ p.1+p.2<7/6+t ∧ shift p=1/2) ∨
    (1/2<p.1 ∧ p.2<1/2 ∧ 7/6+t+e<p.1+p.2 ∧ shift p=1/2) ∨
    (p.1<1/2 ∧ 1/2<p.2 ∧ 7/6+t+e<p.1+p.2 ∧
      3/2+e<2*p.1+p.2 ∧ shift p=0) := by
  rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c,d⟩
  · exact Or.inl ⟨a,b,c,if_neg (not_lt.mpr a.le)⟩
  · exact Or.inr (Or.inl ⟨a,b,c,if_neg (not_lt.mpr a.le)⟩)
  · exact Or.inr (Or.inr ⟨a,b,c,d,if_pos a⟩)

private def rowResidual (x y z : Pt) (k : ℝ) : ℝ :=
  2*k*y.1 + k^2/2 - 2*shift x*x.1 - 2*shift z*z.1 + 4*shift y*y.1 +
  (shift x)^2+(shift z)^2-2*(shift y)^2

set_option maxHeartbeats 10000000 in
/-- The four alternatives pay via a nonzero total carry, a separated pair
of levels in either orientation, or a sufficient folded-coordinate gain.
For each polygon triple (in lower, upper-right, upper-left order) and each
pair of carries (in -1,0,1 order), the listed hypotheses are a small exact
linear infeasibility or lower-bound certificate checked by the kernel. -/
private theorem geometry {t e : ℝ} (tl : -(1:ℝ)/24 ≤ t) (tu : t ≤ 0) (ep : 0 < e) (eu : e < 1/48) {x y z : Pt} {k j : ℤ} (px : P t e x) (py : P t e y) (pz : P t e z)
    (rx : x.1+z.1=2*y.1+k) (ry : x.2+z.2=2*y.2+j) :
    2*level y ≤ level x+level z ∧
    (1 ≤ level x+level z-2*level y ∨ e ≤ level x-level z ∨
     e ≤ level z-level x ∨ 0 ≤ rowResidual x y z k) := by
  rcases px with ⟨⟨x0,x1,x2,x3⟩,x4,xs⟩
  rcases py with ⟨⟨y0,y1,y2,y3⟩,y4,ys⟩
  rcases pz with ⟨⟨z0,z1,z2,z3⟩,z4,zs⟩
  have ks := int_carry ⟨x0,x1⟩ ⟨y0,y1⟩ ⟨z0,z1⟩ rx
  have js := int_carry ⟨x2,x3⟩ ⟨y2,y3⟩ ⟨z2,z3⟩ ry
  unfold level rowResidual
  rcases case_shift xs with ⟨x5,x6,x7,fx⟩ | ⟨x5,x6,x7,fx⟩ | ⟨x5,x6,x7,x8,fx⟩ <;>
    rcases case_shift ys with ⟨y5,y6,y7,fy⟩ | ⟨y5,y6,y7,fy⟩ | ⟨y5,y6,y7,y8,fy⟩ <;>
    rcases case_shift zs with ⟨z5,z6,z7,fz⟩ | ⟨z5,z6,z7,fz⟩ | ⟨z5,z6,z7,z8,fz⟩ <;>
    rcases ks with rfl | rfl | rfl <;> rcases js with rfl | rfl | rfl <;>
    simp only [fx,fy,fz,Int.cast_neg,Int.cast_one,Int.cast_zero] at *
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x6, y7, z6]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; right; linarith only [tl, tu, ep, eu, rx]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y6, z7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x6, y7, z7]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; left; linarith only [tl, tu, ep, eu, x7, z7]
  · constructor
    · linarith only [tl, tu, ep, eu, ry, x5, y1, z5]
    · left; linarith only [tl, tu, ep, eu, rx, ry]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x6, y7, z0, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x6, y7, z7]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; left; linarith only [tl, tu, ep, eu, x7, z7]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x2, y5, y7, z6]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; left; linarith only [tl, tu, ep, eu, x7, z7]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · left; linarith only [tl, tu, ep, eu, rx, ry]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x2, y6, z2]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z1, z3]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x2, y6, z2]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; left; linarith only [tl, tu, ep, eu, rx, ry, x7, y7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z1, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x2, y6, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x6, y4, z7]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; left; linarith only [tl, tu, ep, eu, rx, ry, x7, y7]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x2, y6, z6]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; left; linarith only [tl, tu, ep, eu, rx, ry, x7, y7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z3, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z1, z3]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x3, y6, z3]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; left; linarith only [tl, tu, ep, eu, rx, ry, x7, y7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z1, z6]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x3, y6, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z0]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z0]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z0]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x6, y4, z7]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; left; linarith only [tl, tu, ep, eu, rx, ry, x7, y7]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x3, y6, z3]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y3, y8, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z3, z5]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x3, y6, z3]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z2, z5]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; left; linarith only [tl, tu, ep, eu, rx, ry, x7, y7]
  · constructor
    · linarith only [tl, tu, ep, eu, ry, x5, y1, z5]
    · left; linarith only [tl, tu, ep, eu, rx, ry]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z2, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z7]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y2, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z0, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z0, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z7]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x1, x7, y5, y7, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z7]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · left; linarith only [tl, tu, ep, eu, rx, ry]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x2, y6, z2]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; left; linarith only [tl, tu, ep, eu, rx, ry, y7, z7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x4, y7, z1, z3]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y1, z5]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x2, y6, z2]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; right; linarith only [tl, tu, ep, eu, rx]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y2, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x2, y6, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y4, z0, z6]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; left; linarith only [tl, tu, ep, eu, rx, x6, y1, z8]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x2, y6, z6]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; right; linarith only [tl, tu, ep, eu, x1, y6, y7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x4, y7, z3, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; left; linarith only [tl, tu, ep, eu, rx, ry, y7, z7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x4, y7, z1, z3]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y6, z3]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; right; linarith only [tl, tu, ep, eu, rx]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y6, z6]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y6, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z0]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z0]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z0]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y4, z0, z6]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; left; linarith only [tl, tu, ep, eu, rx, x6, y5, z8]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y6, z3]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x1, y3, y8, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x4, y7, z3, z5]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y6, z3]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z2, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z2, z5]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; left; linarith only [tl, tu, ep, eu, rx, ry, x7, y7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z2, z5]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; left; linarith only [tl, tu, ep, eu, rx, ry, x7, y7]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · left; linarith only [tl, tu, ep, eu, rx, ry]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z2, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z2, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x8, y1, y7, z6, z7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z2, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z7]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · left; linarith only [tl, tu, ep, eu, rx, ry]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y3, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z0, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y7, z7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y6, z2]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y4, z2, z5]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; left; linarith only [tl, tu, ep, eu, rx, ry, y7, z7]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y6, z2]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; left; linarith only [tl, tu, ep, eu, rx, ry, y7, z7]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x4, y7, z1, z3]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y6, z2]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y4, z2, z5]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; left; linarith only [tl, tu, ep, eu, rx, x8, y1, z6]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y6, z2]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; right; linarith only [tl, tu, ep, eu, y6, y7, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x4, y7, z1, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z1]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y6, z6]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y6, z6]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; right; linarith only [ep, eu]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x0, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x0, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x0, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y4, z2, z5]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; left; linarith only [tl, tu, ep, eu, x7, z7]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x3, y6, z3]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y3, y8, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x4, y7, z1, z3]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x3, y6, z3]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x0, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x0, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x0, y5, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x7, y4, z2, z5]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; left; linarith only [tl, tu, ep, eu, rx, x8, y5, z6]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x3, y6, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y3, y8, z1]
  · exfalso; linarith only [tl, tu, ep, eu, rx, ry, x4, y7, z1, z6]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x3, y6, z6]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x0, y5, z0]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x0, y5, z0]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x0, y5, z0]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x6, y3, z6]
  · constructor
    · linarith only [tl, tu, ep, eu, rx, ry]
    · right; right; right; linarith only [ep, eu]
  · exfalso; linarith only [tl, tu, ep, eu, ry, x3, y6, z3]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y0, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y0, z5]
  · exfalso; linarith only [tl, tu, ep, eu, rx, x5, y0, z5]
private theorem fold_bounds {t e : ℝ} {p : Pt} (h : P t e p) : 0 ≤ folded p ∧ folded p ≤ 1/2 := by
  obtain ⟨⟨lo,hi,_,_⟩,_,_⟩ := h
  unfold folded shift
  split <;> constructor <;> linarith

private theorem level_nonneg {t e : ℝ} {p : Pt} (h : P t e p) : 0 ≤ level p := by
  unfold level; linarith [h.1.1,h.1.2.2.1]

theorem old_bounds {t e : ℝ} (p : Pt) (h : P t e p) :
    0 ≤ oldHeight e p ∧ oldHeight e p ≤ M e := by
  have l := level_nonneg h
  have u : level p ≤ 2 := by unfold level; linarith [h.1.2.1, h.1.2.2.2]
  have ⟨s,t⟩ := fold_bounds h
  have l2 : (level p)^2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ 2+level p by linarith)]
  have f2 : (folded p)^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ 1/2+folded p by linarith)]
  have hp := mul_le_mul_of_nonneg_left l2 (show (0:ℝ) ≤ 24/e^2 by positivity)
  unfold oldHeight M
  constructor
  · positivity
  · rw [show (96:ℝ)/e^2=(24/e^2)*4 by ring]
    linarith

/-- The published old height pays the ordinary squared chord on every physical
integer-carry midpoint row of the retained EHPS polygons. -/
theorem old_gain {t e : ℝ} (tl : -(1:ℝ)/24 ≤ t) (tu : t ≤ 0) (ep : 0 < e) (eu : e < 1/48) {x y z : Pt} (px : P t e x) (py : P t e y) (pz : P t e z) (r : ModRow x y z) :
    chord x z ≤ oldHeight e x+oldHeight e z-2*oldHeight e y := by
  obtain ⟨k,j,rx,ry⟩ := r
  obtain ⟨avg,cases⟩ := geometry tl tu ep eu px py pz rx ry
  have e1 : e<1 := by linarith
  have e2 : e^2 ≤ 1 := by nlinarith [mul_nonneg ep.le (sub_nonneg.mpr e1.le)]
  have lev : level x-level z = (x.1-z.1)+(x.2-z.2) := by unfold level; ring
  have ns := level_nonneg py
  have mean : level y ≤ (level x+level z)/2 := by linarith
  have lx := (px.1)
  have lz := (pz.1)
  obtain ⟨xl,xu,xbl,xbu⟩ := lx
  obtain ⟨zl,zu,zbl,zbu⟩ := lz
  have diam : (x.1-z.1)^2+(x.2-z.2)^2 ≤ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-(x.1-z.1) by linarith) (show 0 ≤ 1+(x.1-z.1) by linarith),
      mul_nonneg (show 0 ≤ 1-(x.2-z.2) by linarith) (show 0 ≤ 1+(x.2-z.2) by linarith)]
  obtain ⟨fl,fu⟩ := fold_bounds py
  have gy : (folded y)^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr fu) (show 0 ≤ 1/2+folded y by linarith)]
  have main := AnisotropicMidpoint.primary_gain _ _ _ ns mean
  have casesEHPS : e^2/2 ≤ (level x)^2+(level z)^2-2*(level y)^2 ∨
      (x.1-z.1)^2/2 ≤ (folded x)^2+(folded z)^2-2*(folded y)^2 := by
    rcases cases with large|sep|sep|secondary
    · left
      have h : 1 ≤ level x+level z+2*level y := by linarith
      have pay := mul_le_mul large h (by norm_num : (0:ℝ) ≤ 1)
        (show 0 ≤ level x+level z-2*level y by linarith)
      nlinarith [sq_nonneg (level x-level z)]
    · left
      nlinarith [mul_nonneg (show 0 ≤ level x-level z-e by linarith)
        (show 0 ≤ level x-level z+e by linarith)]
    · left
      nlinarith [mul_nonneg (show 0 ≤ level z-level x-e by linarith)
        (show 0 ≤ level z-level x+e by linarith)]
    · exact Or.inr (square_chord rx secondary)
  have paid := AnisotropicMidpoint.ehps_row e (level x) (level y) (level z)
    (x.1-z.1) (x.2-z.2) ((folded x)^2) ((folded y)^2) ((folded z)^2)
    ep e1 lev ns mean diam (sq_nonneg _) (sq_nonneg _) gy casesEHPS
  have extra : 0 ≤ (6/e^2)*((x.1-z.1)+(x.2-z.2))^2 := by positivity
  unfold AnisotropicMidpoint.height at paid
  unfold chord oldHeight
  linarith only [paid,extra]

theorem measurable_oldHeight (e : ℝ) : Measurable (oldHeight e) := by
  have hs : Measurable shift := by
    apply Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_const measurable_const
  have hf : Measurable folded := measurable_fst.sub hs
  have hl : Measurable level := measurable_fst.add measurable_snd
  unfold oldHeight
  exact (measurable_const.mul (hl.pow_const 2)).add (measurable_const.mul (hf.pow_const 2))

#print axioms old_gain
#print axioms old_bounds
#print axioms measurable_oldHeight
end
end UniformShiftedOldHeight
