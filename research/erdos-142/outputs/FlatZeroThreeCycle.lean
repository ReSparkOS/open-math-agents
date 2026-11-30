import FlatCornerFootprint
import OrderedHeightRows

/-! One deep zero-sheet insertion is forbidden for every real-valued height.
A cyclic triple of modular rows has cancelling height gains. -/
namespace FlatZeroThreeCycle
open FlatCornerGeometry
open FlatCornerTile (scorePatch tile)
open OrderedHeightRows (pays)
open RefinedTileHeight (chord)
noncomputable section

theorem cycle_excludes {S : Set Pt} {x y z : Pt}
    (hx : x∈S) (hy : y∈S) (hz : z∈S)
    (rx : ModRow y x z) (ry : ModRow x y z) (rz : ModRow x z y)
    (positive : 0 < chord y z+chord x z+chord x y) :
    ¬∃ H, pays S H := by
  rintro ⟨H,h⟩
  linarith only [h _ hy _ hx _ hz rx,h _ hx _ hy _ hz ry,h _ hx _ hz _ hy rz,positive]

def q : Pt := (8/31,14/31)
def old : Pt := (8/31+1/3,14/31)
def high : Pt := (8/31+2/3,14/31)
def zeroBase : Pt := (2*q.1,2*q.2)
def oddBase : Pt := (2*high.1-1,2*high.2)

theorem geometric_certificate :
    strip zeroBase ∧ ¬ scorePatch zeroBase ∧ q=lift zeroBase 0 0 ∧
    P old ∧ Q scorePatch oddBase 1 0 ∧ high=lift oddBase 1 0 := by
  norm_num [q,old,high,zeroBase,oddBase,strip,unitOpen,RefinedRowGeometry.unitOpen,
    scorePatch,FlatCornerTile.roof,FlatCornerTile.shoulder,n,a,RefinedRowGeometry.a,
    ε,ξ,δ,C,P,Q,lift,RefinedRowGeometry.lift,min_def,max_def]

theorem explicit_cycle :
    ModRow old q high ∧ ModRow q old high ∧ ModRow q high old ∧
    chord old high + chord q high + chord q old = 2/3 := by
  refine ⟨⟨1,0,?_,?_⟩,⟨0,0,?_,?_⟩,⟨-1,0,?_,?_⟩,?_⟩ <;> norm_num [q,old,high,chord]

theorem no_height_after_insertion {S : Set Pt}
    (kept : {p | tile scorePatch p} ⊆ S) (inserted : q∈S) :
    ¬∃ H, pays S H := by
  obtain ⟨_,_,_,lo,hi,hl⟩ := geometric_certificate
  have s₁ : old∈S := kept (Or.inl lo)
  have s₂ : high∈S := kept (Or.inr ⟨oddBase,1,0,hi,hl⟩)
  obtain ⟨rx,ry,rz,eqn⟩ := explicit_cycle
  exact cycle_excludes inserted s₁ s₂ rx ry rz (by linarith only [eqn])

#print axioms cycle_excludes
#print axioms geometric_certificate
#print axioms explicit_cycle
#print axioms no_height_after_insertion
end
end FlatZeroThreeCycle

