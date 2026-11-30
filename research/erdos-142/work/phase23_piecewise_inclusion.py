"""Generate the physical inclusion certificate for the three-support inner tile."""
from phase23_piecewise_witness import *

def source(model=None):
    import phase23_piecewise_witness as standard
    geometry = standard if model is None else model
    corner = model is not None
    profile, shapes, guarded_support = geometry.profile, geometry.shapes, geometry.guarded_support
    parts=[(role,row) for role,p in shapes() for row in axis_strips(p)]
    roof=profile.roof_intervals()
    lean=f"""import ThreeSupportWindow
import ThreeSupportTile

/-! Every rational trapezoid lies inside the positive-trim three-support tile. -/
namespace ThreeSupportInner
open RationalTrapezoidMass ThreeSupportGeometry
noncomputable section
def trim : ℝ := {e}
abbrev roof := ThreeSupportTile.roof
abbrev patch := ThreeSupportTile.scorePatch trim trim
abbrev finiteTile := ThreeSupportTile.tile trim trim patch
"""
    centers=[(h-D)/2-Q(2,1000),Q(83,1000),Q(91,1000),Q(98,1000),Q(103,1000)]
    for k,center in enumerate(centers):
        tall=k>0
        supports=[guarded_support(center,tall,i) for i in range(3 if tall else 1)]
        conds=' '.join(f'(line{i} : a w<({r})+({m})*n w)' for i,(r,m) in enumerate(supports))
        extra=f'(hz : {h}<{D}+2*n w)' if tall else ''
        lean+=f"""
private theorem guard{k} {{w : Pt}} (hn : 0<n w) {extra}
    {conds} : lowGuard w := by
  have z : 0<{D}+2*n w := by linarith
"""
        if not tall:
            lean+=f"""  right; left
  have p := mul_pos (sub_pos.mpr line0) z
  nlinarith only [p,sq_nonneg (n w-({center}))]
"""
        else:
            lean+='  right; right; refine ⟨hz,?_⟩\n'
            for i,(bi,gi) in enumerate(profile.slants):
                lean+=f"""  have g{i} : n w*({C0}-(({bi})+({gi})*({D}+2*n w-{h}))) <
      ({C0}-a w)*({D}+2*n w) := by
    have p := mul_pos (sub_pos.mpr line{i}) z
    nlinarith only [p,sq_nonneg (n w-({center}))]
"""
            if corner:
                lean+='  simp only [left,BaseGeometry.left,CornerTradeGeometry.u,min_def]; split_ifs <;> linarith only [g0,g1,g2]\n'
            else:
                lean+='  simp only [left,min_def]; split_ifs <;> assumption\n'
    for k,(l,r,m,b) in enumerate(roof):
        lean+=f"""
private theorem roof{k} {{a : ℝ}} (lo : {2*l}≤a) (hi : a≤{2*r}) :
    roof (a/2)≤({b})+({m/2})*a := by
  unfold roof ThreeSupportTile.roof
"""
        if m==-1:
            lean+='  exact (min_le_left _ _).trans (by linarith)\n'
        elif m==0 and b==H:
            lean+='  exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)\n'
        else:
            lean+='  apply ((min_le_right _ _).trans (min_le_right _ _)).trans\n'
            lean+='  simp only [ThreeSupportTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]\n'
    all_roles=list(dict.fromkeys(role for role,_ in parts if role[0]=='zero'))
    numbers={role:i for i,role in enumerate(all_roles)}
    for role in all_roles:
        _,_,k,center,b,m,_=role
        lo,hi,s,r=roof[k]
        lean+=f"""
private theorem score{numbers[role]} {{a n : ℝ}} (ha : a<1/2)
    (lo : {2*lo}≤a) (hi : a≤{2*hi}) (line : ({b})+({m})*a<n) :
    (1+trim)*roof (a/2)*({C0}+trim-a)<n*({C0}+trim-a/2) := by
  have den : 0<{C0}+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤{C0}+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof{k} lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-({center}))]
"""
    lean+="""
set_option maxHeartbeats 50000000 in
theorem witness_subset : ThreeSupportWindow.witness ⊆ {p : Pt | finiteTile p} := by
  intro p hp
  change finiteTile p
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [ThreeSupportWindow.cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with """+'|'.join(['rfl']*len(parts))+"""
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
"""
    init='dsimp [a,RefinedRowGeometry.a,n]'
    nt='dsimp [n]'
    for role,rect in parts:
        if role[0]=='old':
            branch=role[1]
            old=['Or.inl ?_','Or.inr (Or.inl ?_)','Or.inr (Or.inr ?_)'][branch]
            start=len(lean)
            lean+=f'  · left; refine ⟨?_,?_,{old}⟩\n'
            lean+='    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat\' first | apply And.intro | linarith\n'
            lean+='    · linarith\n'
            if branch==1:
                tau=['tau₁','tau₂','tau₃'][role[2]]
                lean+=f'    · have t := ThreeSupportOld.{tau} (p.1+p.2)\n'
                lean+='      dsimp [trim]; repeat\' first | apply And.intro | linarith\n'
            elif branch==2:
                lean+='    · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)\n'
            else:
                lean+='    · repeat\' first | apply And.intro | linarith\n'
            if corner:
                block=lean[start:].splitlines()
                nested=block[0].replace('  · left; refine','    · refine')+'\n'
                nested+=''.join('  '+line+'\n' for line in block[1:])
                lean=lean[:start]+'  · left; constructor\n'+nested
                if branch==0 and role[2]==0:
                    lean+='    · left; dsimp [CornerTradeGeometry.u]; linarith\n'
                else:
                    lean+='    · right; linarith\n'
            continue
        zero=role[0]=='zero'
        i,j=(0,0) if zero else (role[1],1-role[1])
        w=f'(2*p.1-{i},2*p.2-{j})'
        tag='Or.inr (Or.inr ⟨rfl,rfl,?_⟩)' if zero else 'Or.inl ⟨rfl,rfl⟩' if i else 'Or.inr (Or.inl ⟨rfl,rfl⟩)'
        lean+=f'  · right; refine ⟨{w},{i},{j},⟨?_,{tag}⟩,?_⟩\n'
        lean+='    · refine ⟨?_,?_,?_,?_,?_,?_⟩\n'
        lean+='      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat\' first | apply And.intro | linarith\n'
        lean+='      · dsimp [trim,n]; linarith\n      · dsimp [n]; linarith\n      · dsimp [a,RefinedRowGeometry.a]; linarith\n'
        shoulder=role[0]=='odd_high' or (zero and role[1]!=0)
        if shoulder:
            idx=role[6] if zero else role[2]
            # Match the three branches with an explicit sequence of constructors.
            branch=['left','right; left','right; right'][idx]
            if corner:
                lean+=f'      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [BaseGeometry.left,min_lt_iff]; {branch}; dsimp [CornerTradeGeometry.u]; {init}; linarith\n'
            else:
                lean+=f'      · right; simp only [left,min_lt_iff]; {branch}; {init}; linarith\n'
        else: lean+=f'      · left; {nt}; linarith\n'
        if role[0]=='odd_low':
            lean+=f'      · apply guard{role[2]} <;> {init} <;> linarith\n'
        else: lean+=f'      · left; {nt}; linarith\n'
        if zero:
            lean+=f'    · apply score{numbers[role]} <;> {init} <;> linarith\n'
        lean+='    · ext <;> simp [lift,RefinedRowGeometry.lift]\n'
    lean+="""
#print axioms witness_subset
end
end ThreeSupportInner
"""
    if corner:
        for component in ("Inner","Window","Tile","Geometry"):
            lean=lean.replace("ThreeSupport"+component,"CornerTrade"+component)
        lean=lean.replace("BaseGeometry","ThreeSupportGeometry")
        lean=lean.replace("positive-trim three-support tile","positive-trim lower-corner tile")
    return lean

if __name__=='__main__':
    (OUT/'ThreeSupportInner.lean').write_text(source(),encoding='utf8')
