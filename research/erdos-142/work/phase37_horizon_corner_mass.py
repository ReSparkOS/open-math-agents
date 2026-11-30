"""Generate the seven affine base polygons and finitely many reciprocal zero-tag sectors."""
from pathlib import Path
from fractions import Fraction as Q
from phase36_joint_ridge import E, ETA, area as polyarea, cut, data_model as model
L, DELTA, NOTCH, D = Q(11,19), Q(149981,1900000), Q(7481,190000), Q(21,380)
from phase19_shifted_area import axis_strips
from phase27_flat_witness import window
from phase30_ridge_area import footprint
from phase9_three_lift_certificate import area

out=Path(__file__).resolve().parents[1]/"outputs"
base, top, C, polys = model(L,DELTA,E)
min5=min(2*x+y for x,y in polys[5])
polys[5]=cut(polys[5],[(2,1,min5+NOTCH)])
base-=NOTCH**2/2
roles=[('old',i) for i in range(3)]+[('odd',i,x) for i in (1,0) for x in (False,True)]
parts=[(role,cell) for role,poly in zip(roles,polys) for cell in axis_strips(poly)]
mass =sum(area(p) for p in polys)
assert mass==base
basecode=window(parts,mass).replace('FlatCornerWindow','HorizonCornerBase')
basecode=basecode.replace('import RationalTrapezoidMass','import RationalTrapezoidMass\nimport HorizonRidgeParameters')
basecode=basecode.replace('noncomputable section','''noncomputable section

def params : HorizonRidgeParameters.Data where
  L := 11/19
  δ := 149981/1900000
  e := 1/1000000000000
  Llo := by norm_num
  Lhi := by norm_num
  epos := by norm_num
  ehi := by norm_num
  δlo := by norm_num
  δhi := by norm_num
''',1)
src=footprint(parts,[]).replace('RidgeParameters','HorizonRidgeParameters')
src=src[src.index('set_option maxHeartbeats'):]
src=src[:src.index('#print axioms')]
src=src.replace('RidgeAreaWindow','HorizonCornerBase').replace('HorizonRidgeParameters.improved','params').replace('finiteTile p','params.tile params.scorePatch p')
src=src.replace('p : Pt','p : RefinedRowGeometry.Pt')
# The older generator can leave simp arguments for proof branches absent from this small list.
src=src.replace('HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,','HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,')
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
notchproof=half_proof.replace('base_half','base_notched').replace('1/2 < p.1 ∨ 1/2 < p.2 := by',
    f'1/2 < p.1 ∨ p.1+p.2 ≤ {(3-L)/2} ∨ {min5+NOTCH} ≤ 2*p.1+p.2 := by').replace(
    'first | left; linarith | right; linarith','first | left; linarith | right; left; linarith | right; right; linarith')
half_proof+=notchproof
basecode=basecode.replace('#print axioms volume_witness','open RefinedRowGeometry HorizonRidgeParameters\n'+src+'\n'+half_proof+'\n#print axioms witness_subset\n#print axioms volume_witness')
(out/'HorizonCornerBase.lean').write_text(basecode,encoding='utf8')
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
sections=[(max(l,L/2+D),r,ti,fi) for l,r,ti,fi in sections if max(l,L/2+D)<r]
assert len(sections)==6

header='''import ReciprocalStripArea
import HorizonCornerBase

/-! Six exact cropped reciprocal sectors in the zero-tag quadrant. -/
namespace HorizonCornerCurves
open Set MeasureTheory ReciprocalStripArea HorizonCornerBase RefinedRowGeometry
noncomputable section

'''
source=header+'set_option linter.unusedSimpArgs false\n'
scores=[]
for i,z in enumerate(sections,1):
    l,r,ti,fi=z
    pars=outphys(z)
    l,r,u,v,m,b,g,p=pars
    _,_,fm,fb=top[fi]; fm/=2
    ratio=(r-l)/(r+l+2*p)
    depth=10
    partial=2*sum(ratio**(2*j+1)/(2*j+1) for j in range(depth))
    score=(u-m)*(r*r-l*l)/2+(v-b)*(r-l)+g*partial
    score=Q((score*10**20).__floor__(),10**20)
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
    simpdefs='HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params'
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
      (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,
        {simpdefs}]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+{real(E)})*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [HorizonRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]
'''
source+='''
end
end HorizonCornerCurves
'''
(out/'HorizonCornerCurves.lean').write_text(source,encoding='utf8')
print('number of curved sectors',len(sections),'sum certified physical area',float(base+sum(scores)),flush=True)

# Assemble the sector union and all three new tags from the earlier capped proof.
import re
from phase36_joint_ridge import data
_,_,_,A,cap,corner,_=data(L,DELTA,NOTCH,D)
X=L/2
c=(3-L)/2
threshold=min5+NOTCH
floor=Q('0.2962808230370959')
new=3*area(corner)/4
assert base+sum(scores)+new>floor
s=(out/'CappedCornerMass.lean').read_text(encoding='utf-8-sig')
s=s.replace('CappedCornerMass','HorizonCornerMass').replace('RetunedRidgeBase','HorizonCornerBase').replace('RetunedRidgeCurves','HorizonCornerCurves')
i=s.index('def crop :'); j=s.index('def sector :',i); s=s[:i]+s[j:]
s=s.replace('![crop,c2','![c1,c2').replace('sector,crop,c1','sector,c1')
s=s.replace('exact crop_mass','exact mass1').replace('include1 x y (crop_sub h)','include1 x y h')
s=s[:s.index('def lower :')]+('def lower : Fin 6 → ℝ := !['+', '.join(real(v) for v in scores)+']\n')+s[s.index('def curves :'):]
s=s.replace('505/639',str(A)).replace('371/1278',str(X)).replace('1/220',str(D)).replace('2869/500000',str(cap))
s=s.replace('742845587820259/2500000000000000',str(floor)).replace('54595441140363/9680000000000000000',str(new))
beg=s.index('theorem old_mem'); end=s.index('private theorem ord',beg)
s=s[:beg]+f'''theorem old_mem {{p : Pt}} (hp : p ∈ oldWitness) : params.tile params.scorePatch p ∧
    (1/2<p.1 ∨ 1/2<p.2 ∨ {X}+{D}<p.1) ∧
    (1/2<p.1 ∨ p.1+p.2≤{c} ∨ {threshold}≤2*p.1+p.2) := by
  rcases hp with hb|hc
  · exact ⟨witness_subset hb,(base_half p hb).elim Or.inl (fun y => Or.inr (Or.inl y)),base_notched p hb⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    have hl := loc i p hi
    have hs := (curve_coords i p hi).2
    exact ⟨hl.1,Or.inr (Or.inr (curve_coords i p hi).1),Or.inr (Or.inl (by linarith only [hs]))⟩

''' +s[end:]
old_floor=Q(((base+sum(scores))*10**16).__floor__(),10**16)
insert=s.index('theorem total_mass :')
s=s[:insert]+f'''theorem old_mass : ENNReal.ofReal ({old_floor} : ℝ) ≤ volume oldWitness := by
  rw [oldWitness,measure_union base_curves (MeasurableSet.iUnion fun i => (sector i).meas),
    volume_witness,curves,measure_iUnion apart (fun i => (sector i).meas),tsum_fintype]
  refine le_trans ?_ (add_le_add_right (Finset.sum_le_sum fun i _ => lower_le i) _)
  norm_num [area,Fin.sum_univ_succ,lower,Matrix.cons_val_succ,← ENNReal.ofReal_add]

''' +s[insert:]
s=s.replace('#print axioms old_mem','#print axioms old_mass\n#print axioms old_mem')
s='import HorizonRidgeTile\n'+s
s=s.replace('#print axioms old_mass','theorem witness_unit {p : Pt} (hp : p ∈ witness) : unitOpen p := by\n  rcases hp with h|h\n  · exact params.tile_unit p (old_mem h).1\n  · obtain ⟨w,i,j,hu,_,_,_,_,tag,rfl⟩ := new_mem h\n    rcases hu with ⟨x,X,y,Y⟩\n    rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>\n      norm_num [unitOpen,lift] <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩\n\n#print axioms witness_unit\n'+'#print axioms old_mass')
(out/'HorizonCornerMass.lean').write_text(s,encoding='utf-8')
print('three-tag contribution',new,'areaFloor',floor,'old mass floor',old_floor)
