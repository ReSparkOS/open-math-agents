"""Generate the seven affine base polygons and finitely many reciprocal zero-tag sectors."""
from pathlib import Path
from fractions import Fraction as Q
from phase34_ridge_mass import L, DELTA, E, model
from phase19_shifted_area import axis_strips
from phase27_flat_witness import window
from phase30_ridge_area import footprint
from phase9_three_lift_certificate import area

out=Path(__file__).resolve().parents[1]/"outputs"
base, top, C, polys = model(L,DELTA,E)
roles=[('old',i) for i in range(3)]+[('odd',i,x) for i in (1,0) for x in (False,True)]
parts=[(role,cell) for role,poly in zip(roles,polys) for cell in axis_strips(poly)]
mass =sum(area(p) for p in polys)
assert mass==base
basecode=window(parts,mass).replace('FlatCornerWindow','RetunedRidgeBase')
basecode=basecode.replace('import RationalTrapezoidMass','import RationalTrapezoidMass\nimport RidgeParameters')
basecode=basecode.replace('noncomputable section','''noncomputable section

def params : RidgeParameters.Data where
  L := 371/639
  δ := 18/391
  e := 1/1000000000000
  Llo := by norm_num
  Lhi := by norm_num
  epos := by norm_num
  ehi := by norm_num
  δlo := by norm_num
  δhi := by norm_num
''',1)
src=footprint(parts,[])
src=src[src.index('set_option maxHeartbeats'):]
src=src[:src.index('#print axioms')]
src=src.replace('RidgeAreaWindow','RetunedRidgeBase').replace('RidgeParameters.improved','params').replace('finiteTile p','params.tile params.scorePatch p')
src=src.replace('p : Pt','p : RefinedRowGeometry.Pt')
# The older generator can leave simp arguments for proof branches absent from this small list.
src=src.replace('RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,','RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,')
src=src.replace('ε,','').replace(',ε]',']')
half_proof='''
theorem base_half (p : ℝ × ℝ) (hp : p ∈ witness) : 1/2 < p.1 ∨ 1/2 < p.2 := by
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with '''+'|'.join(['rfl']*len(parts))+'''
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
            first | left; linarith | right; linarith
'''
basecode=basecode.replace('#print axioms volume_witness','open RefinedRowGeometry RidgeParameters\n'+src+'\n'+half_proof+'\n#print axioms witness_subset\n#print axioms volume_witness')
(out/'RetunedRidgeBase.lean').write_text(basecode,encoding='utf8')
print(len(parts),'exact affine base strips')

def num(v): return f"({v} : ℝ)"
def real(v): return f"({v})"
def row(args): return '⟨'+', '.join(map(real, args))+'⟩'
def outphys(z):
    l,r,top_ix,floor_ix=z
    _,_,w,t=top[top_ix]
    _,_,s0,v=top[floor_ix]; m=s0/2
    u,bhi=-(1+w),(2-L+w+t)/2
    slo,blo=-(1+2*(1+E)*m),(2-L+E+(1+E)*(2*m+2*v+2*C*m))/2
    g,p=(1+E)*C*(v+2*C*m)/2,C-Q(1,2)
    return (l,r,u,bhi,slo,blo,g,p)

knots=sorted({z for l,r,_,_ in top for a in (l,r) for z in (a,2*a) if 0 <= z <= Q(1,2)})
gap=Q(1,10**15)
sections=[]
for l,r in zip(knots,knots[1:]):
    mid=(l+r)/2
    t=next(i for i,(a,b,_,_) in enumerate(top) if a<mid<b)
    f=next(i for i,(a,b,_,_) in enumerate(top) if a<mid/2<b)
    sections.append(((1-r)/2+gap,(1-l)/2-gap,t,f))
sections.reverse()

header='''import ReciprocalStripArea
import RetunedRidgeBase

/-! Seven exact reciprocal sectors in the zero-tag quadrant. -/
namespace RetunedRidgeCurves
open Set MeasureTheory ReciprocalStripArea RetunedRidgeBase RefinedRowGeometry
noncomputable section

'''
source=header+'set_option linter.unusedSimpArgs false\n'
scores=[]
for i,z in enumerate(sections):
    l,r,ti,fi=z
    pars=outphys(z)
    l,r,u,v,m,b,g,p=pars
    _,_,fm,fb=top[fi]; fm/=2
    ratio=(r-l)/(r+l+2*p)
    depth=8
    partial=2*sum(ratio**(2*j+1)/(2*j+1) for j in range(depth))
    score=(u-m)*(r*r-l*l)/2+(v-b)*(r-l)+g*partial
    score=Q((score*10**17).__floor__(),10**17)
    # Negative signed integrals can be replaced by zero when using ofReal.
    scores.append(max(0,score))
    source+=f'''
def c{i} : Cell := {row(pars)}

theorem mass{i} : ENNReal.ofReal {num(max(0,score))} ≤ volume c{i}.region := by
'''
    if score<=0: source+='  simp\n'
    else:
        source+=f'''  apply le_trans _ (c{i}.rationalBound {real(ratio)} {depth} (by norm_num [c{i}])
    (by norm_num [c{i}]) (by norm_num [c{i}]) (by norm_num) (by norm_num) (by norm_num [c{i}]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c{i},series,Finset.sum_range_succ]
'''
    source+=f'''
theorem include{i} (x y : ℝ) (inside : (x,y) ∈ c{i}.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change {real(l)} < x at xl
  change x ≤ {real(r)} at xr
  change {real(m)}*x+{real(b)}-{real(g)}/(x+{real(p)})<y at low
  change y<{real(u)}*x+{real(v)} at high
  have den : 0<x+{real(p)} := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-{real(L)})
  have root : (1+{real(E)})*({real(fm)}*a+{real(fb)})*({real(C)}-a) <
      (n-{real(E)})*({real(C)}-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<{real(C)}-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤{real(C)}-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤{real(fm)}*a+{real(fb)} := by dsimp [a]; linarith only [xl,xr]
  have nn : {real(E)}<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+{real(E)} by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤{real(fm)}*a+{real(fb)} := by
'''
    if fi==2:source+='    apply ((min_le_right _ _).trans (min_le_left _ _)).trans\n'
    elif fi==3:source+='    apply (min_le_left _ _).trans\n'
    else:source+='    apply ((min_le_right _ _).trans (min_le_right _ _)).trans\n'
    simpdefs='RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params'
    source+=f'''    simp only [{simpdefs},max_le_iff]
    dsimp [a]
    {'constructor <;> linarith only [xl,xr]' if fi <= 1 else 'linarith only [xl,xr]'}
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+{real(E)} by norm_num)) apos
  have hroot : (1+{real(E)})*params.roof (a/2)*({real(C)}-a) < n*({real(C)}-a/2) := by
    have ee := mul_nonneg (show 0≤{num(E)} by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,{'Or.inl ?_' if ti==0 else 'Or.inr ?_'}⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,
        {simpdefs}]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+{real(E)})*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [RidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]
'''
source+='''
end
end RetunedRidgeCurves
'''
(out/'RetunedRidgeCurves.lean').write_text(source,encoding='utf8')
print('number of curved sectors',len(sections),'sum certified physical area',float(base+sum(scores)),flush=True)

floor = Q('0.2971349053952')
bound=Q('2.646363543977')
new_x=(4*floor-1)/(4*floor+1)
new_x=Q((new_x*10**17).__floor__(),10**17)
coef=(out/'RidgeFineCoefficient.lean').read_text(encoding='utf8')
coef=coef.replace('RidgeFineCoefficient','RetunedRidgeCoefficient')
coef=coef.replace('297134891171/1000000000000',str(floor))
coef=coef.replace('2.646363597','2.646363543977')
coef=coef.replace('0.0861485749339070',str(new_x))
(out/'RetunedRidgeCoefficient.lean').write_text(coef,encoding='utf8')

n=len(sections)
cs=','.join(f'c{i}' for i in range(n))
defs=','.join(f'c{i}' for i in range(n))
bounds=','.join(map(real,scores))

src=f'''import RetunedRidgeCurves
import RetunedRidgeCoefficient
import RidgeTile

/-! An integer Roth bound from 17 affine trapezoids and seven reciprocal sectors. -/
namespace RetunedRidgeHeadline
open Set MeasureTheory Real Filter ReciprocalStripArea RetunedRidgeCurves RetunedRidgeBase
open RetunedRidgeCoefficient
noncomputable section
set_option linter.unusedSimpArgs false

def sector : Fin {n} → Cell := ![{cs}]
def lower : Fin {n} → ℝ := ![{bounds}]
def curves : Set (ℝ × ℝ) := ⋃ i, (sector i).region

private theorem lower_le (i : Fin {n}) :
    ENNReal.ofReal (lower i) ≤ volume (sector i).region := by
  fin_cases i <;> first | '''+' | '.join(f'exact mass{i}' for i in range(n))+f'''

private theorem locations (i : Fin {n}) (p : ℝ × ℝ) (hp : p ∈ (sector i).region) :
    params.tile params.scorePatch p ∧ p.1<1/2 ∧ p.2<1/2 := by
  rcases p with ⟨x,y⟩
  fin_cases i <;> first | '''+' | '.join(f'exact include{i} x y hp' for i in range(n))+f'''

private theorem order (i j : Fin {n}) (hij : i<j) : (sector i).r ≤ (sector j).l := by
  fin_cases i <;> fin_cases j <;> norm_num [sector,{defs},Matrix.cons_val_succ] at *

private theorem separate : Pairwise fun i j => Disjoint (sector i).region (sector j).region := by
  have aux (i j : Fin {n}) (hij : i<j) : Disjoint (sector i).region (sector j).region := by
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ h g
    exact (not_lt.mpr (h.1.2.trans (order i j hij))) g.1.1
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (aux i j) (fun h => (aux j i h).symm)

private theorem base_disjoint : Disjoint witness curves := by
  apply Set.disjoint_left.mpr
  intro p hp hc
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  have both := (locations i p hi).2
  exact (base_half p hp).elim (not_lt_of_ge both.1.le) (not_lt_of_ge both.2.le)

theorem total_mass : areaFloor ≤ volume.real {{p | params.tile params.scorePatch p}} := by
  let T : Set (ℝ × ℝ) := {{p | params.tile params.scorePatch p}}
  have mcurves : MeasurableSet curves := MeasurableSet.iUnion fun i => (sector i).meas
  have inclusion : witness ∪ curves ⊆ T := by
    intro p h
    rcases h with h|h
    · exact witness_subset h
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact (locations i p hi).1
  have union_mass : volume (witness ∪ curves) =
      ENNReal.ofReal area + ∑ i, volume (sector i).region := by
    rw [measure_union base_disjoint mcurves,volume_witness,curves,
      measure_iUnion separate (fun i => (sector i).meas),tsum_fintype]
  have bound : ENNReal.ofReal areaFloor ≤ volume T := by
    refine le_trans ?_ (measure_mono inclusion)
    rw [union_mass]
    refine le_trans ?_ (add_le_add_left (Finset.sum_le_sum fun i _ => lower_le i) _)
    norm_num [areaFloor,area,Fin.sum_univ_succ,lower,Matrix.cons_val_succ,← ENNReal.ofReal_add]
  have unit : T ⊆ Icc ((0:ℝ),(0:ℝ)) (1,1) := by
    intro p h
    obtain ⟨x,X,y,Y⟩ := RidgeParameters.Data.tile_unit p h
    exact ⟨⟨x.le,y.le⟩,⟨X.le,Y.le⟩⟩
  have finite : volume T ≠ ⊤ := ((measure_mono unit).trans_lt isCompact_Icc.measure_lt_top).ne
  have out := ENNReal.toReal_mono finite bound
  simpa [measureReal_def,T,ENNReal.toReal_ofReal (show 0≤areaFloor by norm_num [areaFloor])] using out

theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N : ℝ)*(2 : ℝ)^(-2.646363543977*sqrt (logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  let c := SevenCoefficient.coefficient areaFloor
  have h := params.transfer (θ:=areaFloor) (by norm_num [areaFloor]) (by norm_num [areaFloor])
    total_mass (bound-c) (sub_pos.mpr coefficient_lt)
  change ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(c+(bound-c))*sqrt (logb 2 N)) ≤ (rothNumberNat N : ℝ) at h
  rw [show c+(bound-c)=bound by ring] at h
  exact h

#print axioms total_mass
#print axioms explicit_integer_lower_bound
end
end RetunedRidgeHeadline

'''
# Lean's add_le_add_right puts the constant to the left.
src=src.replace('add_le_add_left (Finset.sum_le_sum','add_le_add_right (Finset.sum_le_sum')
(out/'RetunedRidgeHeadline.lean').write_text(src,encoding='utf8')
