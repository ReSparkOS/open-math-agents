import RidgeConvexBarrierGeometry

namespace RidgeConvexBarrier
open RefinedRowGeometry (Pt lift ModRow)
open HorizonRidgeParameters
noncomputable section
local notation "L" => (11/19:ℝ)
local notation "H" => (7/19:ℝ)

def oddAnchor (e : ℝ) : Pt := (1-L/2,1/2-3*e)
def zeroAnchor (e t : ℝ) : Pt :=
  (1/2+e/2,1/2-(L-t-(H-2*e))+(L-(2*t+e)-level e (theta e t))/2)

theorem odd_anchor_P {e : ℝ} (ep : 0<e) (es : e≤1/100000000) :
    (frame e ep es).P (oddAnchor e) := by
  unfold Data.P RefinedRowGeometry.unitOpen
  dsimp [frame,oddAnchor]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,Or.inr (Or.inl ⟨?_,?_,?_⟩)⟩ <;> linarith only [ep,es]

theorem odd_anchor_row (e s : ℝ) :
    ModRow (oddAnchor e) (lift (line e s 1) 1 0) (lift (top e s) 1 0) := by
  refine ⟨0,0,?_,?_⟩ <;> dsimp [oddAnchor,lift,top,line,site,horizontal,level] <;>
    push_cast <;> ring

theorem zero_anchor_box {e t : ℝ} (ep : 0<e) (es : e≤1/100000000)
    (tl : 7/50≤t) (tu : t≤3/20) :
    2/5 < (zeroAnchor e t).2 ∧ (zeroAnchor e t).2 < 1/2 := by
  let u := theta e t
  let s := t+32*e
  obtain ⟨ul,uu,hx⟩ := theta_range ep es tl tu
  have bz : L-(2*t+e)-level e u = (1-u/2)*(L-s-(H-2*e))+3*e*u := by
    dsimp [level]
    change s+u*(L-s)/2=2*t+e at hx
    linear_combination hx
  have bl : 0≤L-s-(H-2*e) := by dsimp [s]; linarith only [tu,es]
  have bh : L-s-(H-2*e)≤2/25 := by dsimp [s]; linarith only [tl,ep]
  have prodL := mul_nonneg (show 0≤1-u/2 by linarith only [uu]) bl
  have prodU := mul_nonneg (show 0≤u/2 by linarith only [ul]) bl
  have low : 0≤L-(2*t+e)-level e u := by
    nlinarith only [bz,prodL,mul_nonneg ep.le ul]
  have high : L-(2*t+e)-level e u ≤ 2/25+3*e := by
    nlinarith only [bz,prodU,bh,mul_nonneg ep.le (sub_nonneg.mpr uu)]
  dsimp [zeroAnchor]
  change 2/5 < 1/2-(L-t-(H-2*e))+(L-(2*t+e)-level e u)/2 ∧ _
  constructor <;> linarith only [low,high,tl,tu,ep,es]

theorem zero_anchor_P {e t : ℝ} (ep : 0<e) (es : e≤1/100000000)
    (tl : 7/50≤t) (tu : t≤3/20) : (frame e ep es).P (zeroAnchor e t) := by
  obtain ⟨lo,hi⟩ := zero_anchor_box ep es tl tu
  unfold Data.P RefinedRowGeometry.unitOpen
  dsimp only [frame]
  have x : (zeroAnchor e t).1=1/2+e/2 := rfl
  refine ⟨⟨?_,?_,?_,?_⟩,?_,Or.inl ⟨?_,?_,?_,?_⟩⟩ <;> linarith only [lo,hi,x,ep,es]

theorem zero_anchor_row {e t : ℝ} (ep : 0<e) (es : e≤1/100000000)
    (tl : 7/50≤t) (tu : t≤3/20) :
    ModRow (zeroAnchor e t) (lift (top e t) 1 0) (lift (line e (t+32*e) (theta e t)) 0 0) := by
  have hx := (theta_range ep es tl tu).2.2
  refine ⟨-1,0,?_,?_⟩ <;> dsimp [zeroAnchor,lift,top,site,line] <;>
    push_cast <;> rw [hx] <;> ring

#print axioms odd_anchor_row
#print axioms zero_anchor_row
#print axioms zero_anchor_P
end
end RidgeConvexBarrier
