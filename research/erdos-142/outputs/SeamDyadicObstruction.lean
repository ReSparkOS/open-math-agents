import DyadicHeightBarrier
import HorizonSeamMass
import HorizonGateCommon

namespace SeamDyadicObstruction
open RefinedRowGeometry (Pt ModRow lift)
open RefinedTileHeight (chord)
open DyadicHeightBarrier (blend)
abbrev Base := HorizonGateFrame.Base
noncomputable section

private theorem convex_base {x y : Pt} (hx : Base x) (hy : Base y) : Base (blend x y (1/2)) := by
  rcases hx with ⟨a,b,c,d⟩
  rcases hy with ⟨A,B,C,D⟩
  dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,blend,HorizonSeamFrame.t] at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,c,d,A,B,C,D]

/-- Two physical mixed rows and a dyadic chord force one of the two old
anchors to have greater height than the right-hand 00 point. -/
theorem reversal {S : Pt → Prop} {H : Pt → ℝ} {L R Z p q : Pt} (n k : ℕ) (hk : k≤2^n)
    (left : Base L) (right : Base R) (interp : Z=blend L R ((k:ℝ)/(2:ℝ)^n))
    (sheet : ∀ w, Base w → S (lift w 0 0)) (hi : S (lift R 1 1)) (extra : S (lift Z 0 1))
    (op : S p) (oq : S q)
    (first : ModRow p (lift R 0 0) (lift Z 0 1))
    (second : ModRow q (lift L 0 0) (lift R 1 1))
    (cost : 0<chord p (lift Z 0 1))
    (gain : ∀ {a m b}, S a → S m → S b → ModRow a m b → chord a b≤H a+H b-2*H m) :
    H (lift R 0 0)<max (H p) (H q) := by
  by_contra! cap
  have pc := (le_max_left (H p) (H q)).trans cap
  have qc := (le_max_right (H p) (H q)).trans cap
  have hR := sheet R right
  have hL := sheet L left
  have tiedR := gain hR hi hR (show ModRow (lift R 0 0) (lift R 1 1) (lift R 0 0) from
    ⟨-1,-1,by norm_num [lift]; ring,by norm_num [lift]; ring⟩)
  have zero (w : Pt) : chord w w=0 := by simp [chord]
  have nonneg (a b : Pt) : 0≤chord a b := by unfold chord; positivity
  have g2 := gain oq hL hi second
  have lower : H (lift L 0 0)≤H (lift R 0 0) := by
    rw [zero] at tiedR
    linarith only [qc,g2,tiedR,nonneg q (lift R 1 1)]
  let P := fun w : Pt => Base w ∧ H (lift w 0 0)≤H (lift R 0 0)
  have closed (x y : Pt) (hx : P x) (hy : P y) : P (blend x y (1/2)) := by
    have mid := convex_base hx.1 hy.1
    have row : ModRow (lift x 0 0) (lift (blend x y (1/2)) 0 0) (lift y 0 0) :=
      ⟨0,0,by norm_num [lift,blend]; ring,by norm_num [lift,blend]; ring⟩
    have g := gain (sheet x hx.1) (sheet _ mid) (sheet y hy.1) row
    exact ⟨mid,by linarith only [g,hx.2,hy.2,nonneg (lift x 0 0) (lift y 0 0)]⟩
  have hz : P Z := by
    rw [interp]
    exact DyadicHeightBarrier.dyadic closed ⟨left,lower⟩ ⟨right,le_rfl⟩ n k hk
  have hZ := sheet Z hz.1
  have tiedZ := gain hZ extra hZ (show ModRow (lift Z 0 0) (lift Z 0 1) (lift Z 0 0) from
    ⟨0,-1,by norm_num [lift]; ring,by norm_num [lift]; ring⟩)
  rw [zero] at tiedZ
  linarith only [gain op hR extra first,pc,cost,tiedZ,hz.2]

#print axioms reversal

def candidate : Pt := (3/5,3/80)
def rightSite : Pt := (8001/10000,283/5000)
def leftSite : Pt := (215979/430000,6057/215000)
def anchorP : Pt := (5001/10000,10757/20000)
def anchorQ : Pt := (103583/172000,42989/86000)

theorem retained : anchorP∈HorizonSeamMass.oldWitness ∧ anchorQ∈HorizonSeamMass.oldWitness := by
  constructor
  · refine ⟨Or.inl (Or.inl ?_),?_⟩
    · apply RationalTrapezoidMass.mem_window_iff.mpr
      refine ⟨⟨1/2,1099981/1900000,-2,2199981/1900000,-1,41/38⟩,?_,?_⟩
      · simp [HorizonCornerBase.cells]
      · norm_num [RationalTrapezoidMass.Cell.contains,anchorP]
    · norm_num [anchorP]
  · refine ⟨Or.inl (Or.inl ?_),?_⟩
    · apply RationalTrapezoidMass.mem_window_iff.mpr
      refine ⟨⟨11000000000057/19000000000000,6750000000019/9500000000000,-1,
        20500000000019/19000000000000,0,249999999999/500000000000⟩,?_,?_⟩
      · simp [HorizonCornerBase.cells]
      · norm_num [RationalTrapezoidMass.Cell.contains,anchorQ]
    · norm_num [anchorQ]

theorem at_candidate {S : Pt → Prop} {H : Pt → ℝ}
    (old : ∀ p∈HorizonSeamMass.oldWitness, S p)
    (sheet : ∀ w, Base w → S (lift w 0 0)) (hi : S (lift rightSite 1 1))
    (extra : S (lift candidate 0 1))
    (gain : ∀ {a m b}, S a → S m → S b → ModRow a m b → chord a b≤H a+H b-2*H m) :
    H (lift rightSite 0 0)<max (H anchorP) (H anchorQ) := by
  apply reversal 6 21 (by decide) (L:=leftSite) (Z:=candidate) (by
    norm_num [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,leftSite,
      HorizonSeamFrame.b,HorizonSeamFrame.t,HorizonSeamFrame.c]) (by
    norm_num [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,rightSite,
      HorizonSeamFrame.b,HorizonSeamFrame.t,HorizonSeamFrame.c]) (by
    ext <;> norm_num [candidate,leftSite,rightSite,blend]) sheet hi extra
    (old _ retained.1) (old _ retained.2) _ _ _ gain
  · exact ⟨0,1,by norm_num [anchorP,rightSite,candidate,lift],by norm_num [anchorP,rightSite,candidate,lift]⟩
  · exact ⟨1,1,by norm_num [anchorQ,rightSite,leftSite,lift],by norm_num [anchorQ,rightSite,leftSite,lift]⟩
  · norm_num [chord,anchorP,candidate,lift]

#print axioms retained
#print axioms at_candidate
end
end SeamDyadicObstruction
