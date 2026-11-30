"""Lean containment proofs for the physical cells in phase27_flat_witness."""
from fractions import Fraction as Q


def inclusion(parts,roof):
    proof="""import FlatCornerWindow
import FlatCornerFootprint

/-! Every open trapezoid of the rational window belongs to the same flat-wall tile. -/
namespace FlatCornerInner
open RationalTrapezoidMass FlatCornerGeometry FlatCornerTile
noncomputable section

abbrev trim := FlatCornerGeometry.ε
abbrev finiteTile := FlatCornerTile.tile FlatCornerTile.scorePatch
"""
    zeros=list(dict.fromkeys(role for role,_ in parts if role[0]=='zero'))
    for k in sorted({role[2] for role in zeros}):
        l,r,m,b=roof[k]
        proof+=f"""
private theorem roof{k} {{x : ℝ}} (_hl : {2*l} ≤ x) (_hr : x ≤ {2*r}) :
    roof (x/2) ≤ ({b})+({Q(m,2)})*x := by
  unfold roof
"""
        if k==2:
            proof+='  exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)\n'
        else:
            proof+='  apply ((min_le_right _ _).trans (min_le_right _ _)).trans\n'
            proof+='  simp only [shoulder,max_le_iff,ξ,ε,δ]; constructor <;> linarith\n'
    for i,(_,_,k,c,s,center) in enumerate(zeros):
        l,r,_,_=roof[k]
        proof+=f"""
private theorem score{i} {{x y : ℝ}} (hx : x<1/2)
    (lo : {2*l}≤x) (hi : x≤{2*r}) (lower : ({c})+({s})*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof{k} lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-({center}))]
"""
    proof+="""
set_option maxHeartbeats 50000000 in
theorem witness_subset : FlatCornerWindow.witness ⊆ {p : Pt | finiteTile p} := by
  intro p hp
  change finiteTile p
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [FlatCornerWindow.cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with """+'|'.join(['rfl']*len(parts))+"""
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
"""
    simp_old='(try dsimp [unitOpen,RefinedRowGeometry.unitOpen,δ,ε,ξ]) <;> repeat\' first | apply And.intro | linarith'
    simp_strip='dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε]'
    for role,_ in parts:
        if role[0]=='old':
            br=['Or.inl ?_','Or.inr (Or.inl ?_)','Or.inr (Or.inr ?_)'][role[1]]
            proof+=f'  · left; refine ⟨?_,?_,{br}⟩ <;> {simp_old}\n'
            continue
        zero=role[0]=='zero'
        i,j=(0,0) if zero else (role[1],1-role[1])
        w=f'(2*p.1-{i},2*p.2-{j})'
        tag=('Or.inr (Or.inr ⟨rfl,rfl,?_⟩)' if zero else
             'Or.inl ⟨rfl,rfl⟩' if i else 'Or.inr (Or.inl ⟨rfl,rfl⟩)')
        shoulder=role[1]!=0 if zero else role[2]
        proof+=f'  · right; refine ⟨{w},{i},{j},⟨?_,{tag}⟩,?_⟩\n'
        branch='Or.inr ?_' if shoulder else 'Or.inl ?_'
        proof+=f"    · refine ⟨?_,?_,?_,?_,{branch}⟩ <;> {simp_strip} <;> repeat' first | apply And.intro | linarith\n"
        if zero:
            proof+=f'    · apply score{zeros.index(role)} <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith\n'
        proof+='    · ext <;> simp [lift,RefinedRowGeometry.lift]\n'
    return proof+'\n#print axioms witness_subset\nend\nend FlatCornerInner\n'
