import FlatZeroThreeCycle

/-! An explicit open region of zero-tag additions excluded by three cyclic
rows. The obstruction is independent of the choice or ordering of heights. -/
namespace FlatZeroCycleRegion
open FlatCornerGeometry
open FlatCornerTile (tile scorePatch)
open FlatZeroThreeCycle (cycle_excludes)
open OrderedHeightRows (pays)
open RefinedTileHeight (chord)
noncomputable section

def base (a n : ℝ) : Pt := (1-a,5/12+a+n)
def hor (p : Pt) (d : ℝ) : Pt := (p.1+d,p.2)

theorem horizontal_rows (p : Pt) :
    ModRow (hor p (1/3)) p (hor p (2/3)) ∧
    ModRow p (hor p (1/3)) (hor p (2/3)) ∧
    ModRow p (hor p (2/3)) (hor p (1/3)) ∧
    chord (hor p (1/3)) (hor p (2/3)) + chord p (hor p (2/3)) +
      chord p (hor p (1/3)) = 2/3 := by
  refine ⟨⟨1,0,?_,?_⟩,⟨0,0,?_,?_⟩,⟨-1,0,?_,?_⟩,?_⟩ <;> simp [hor,chord] <;> ring

theorem physical_partners {x y : ℝ} (yl : ε<y) (yu : y<1/24)
    (xl : 1/2+2*ε-δ+y<x) (xu : x<1/2) :
    strip (base x y) ∧ P (hor (lift (base x y) 0 0) (1/3)) ∧
    Q scorePatch (base (x-1/3) (y+1/3)) 1 0 ∧
    hor (lift (base x y) 0 0) (2/3)=lift (base (x-1/3) (y+1/3)) 1 0 := by
  dsimp [ε,δ] at yl xl
  constructor
  · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;>
      dsimp [unitOpen,RefinedRowGeometry.unitOpen,base,n,a,RefinedRowGeometry.a,ε] <;>
      repeat' first | apply And.intro | linarith
  constructor
  · refine ⟨?_,?_,Or.inl ⟨?_,?_,?_,?_⟩⟩ <;>
      dsimp [unitOpen,RefinedRowGeometry.unitOpen,hor,base,lift,RefinedRowGeometry.lift,δ] <;>
      norm_num <;> repeat' first | apply And.intro | linarith
  constructor
  · refine ⟨⟨?_,?_,?_,?_,Or.inr ?_⟩,Or.inl ⟨rfl,rfl⟩⟩ <;>
      dsimp [unitOpen,RefinedRowGeometry.unitOpen,base,n,a,RefinedRowGeometry.a,ε,ξ,δ] <;>
      repeat' first | apply And.intro | linarith
  · ext <;> simp [hor,base,lift,RefinedRowGeometry.lift] <;> ring

theorem no_height {x y : ℝ} (yl : ε<y) (yu : y<1/24)
    (xl : 1/2+2*ε-δ+y<x) (xu : x<1/2)
    {S : Set Pt} (kept : {p | tile scorePatch p}⊆S) (inserted : lift (base x y) 0 0 ∈ S) :
    ¬∃ H, pays S H := by
  obtain ⟨_,po,qh,link⟩ := physical_partners yl yu xl xu
  have p₁ := kept (show hor (lift (base x y) 0 0) (1/3) ∈ {p | tile scorePatch p} from Or.inl po)
  have p₂ := kept (show hor (lift (base x y) 0 0) (2/3) ∈ {p | tile scorePatch p} from
    Or.inr ⟨_,1,0,qh,link⟩)
  obtain ⟨r,s,t,dist⟩ := horizontal_rows (lift (base x y) 0 0)
  exact cycle_excludes inserted p₁ p₂ r s t (by linarith only [dist])

#print axioms physical_partners
#print axioms no_height
end
end FlatZeroCycleRegion

