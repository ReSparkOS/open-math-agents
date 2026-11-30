"""Write the rational underfill of the larger perspective gate and its integer application."""
from pathlib import Path
from decimal import Decimal, localcontext
from fractions import Fraction as F
from phase37_horizon_gate import b,c,t,s,l,k,pole,rho,theta0,roi,cells,result
from phase19_shifted_area import axis_strips
from torus_polygons import scale,area
out=Path(__file__).resolve().parent.parent/'outputs'
def read(stem):return (out/(stem+'.lean')).read_text('utf8')
def write(stem,data):(out/(stem+'.lean')).write_text(data,encoding='utf8')
def fmt(f):
    with localcontext() as ctx:
        ctx.prec=100
        return format(Decimal(f.numerator)/Decimal(f.denominator),'.16f')
floor,bound=result(16)
tags=[(0,0,roi,None),(1,1,roi,None)]+[(0,1,q,rate) for q,rate,_ in cells(16)]
extra=sum(area(q) for _,_,q,_ in tags)/4
rows=[(i,j,rate,z) for i,j,q,rate in tags for z in axis_strips(scale(q,F(1,2),(F(i,2),F(j,2))))]
def cell(row):return '  RationalTrapezoidMass.Cell.mk '+' '.join('('+str(x)+')' for x in row)
src=read('HorizonSeamMass')
src=src[src.index('def cells :'):]
src='''import HorizonSeamMass
import HorizonGateCommon

/-! Rational vertical sections give an area floor for the curved third-tag guard. -/
namespace HorizonGateMass
open Set MeasureTheory RefinedRowGeometry
open HorizonGateFrame
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

abbrev oldWitness := HorizonSeamMass.oldWitness
theorem old_mem {p : Pt} (hp : p∈oldWitness) := HorizonSeamMass.old_mem hp
theorem measurable_old : MeasurableSet oldWitness := HorizonSeamMass.measurable_old

'''+src
src=src.replace('theorem old_mem {p : Pt} (hp : p∈oldWitness) :=','theorem old_mem {p : Pt} (hp : p∈oldWitness) : p∈HorizonCornerMass.witness ∧ (13/50)*(p.1-191/300)<p.2 :=')
src=src.replace('end HorizonSeamMass','end HorizonGateMass')
src=src.replace('add_le_add_left old_mass','add_le_add_left HorizonSeamMass.old_mass').replace('#print axioms old_mass','#print axioms old_mem')
src=src[:src.index('def cells :')]+'def cells : List RationalTrapezoidMass.Cell := [\n'+',\n'.join(cell(z) for _,_,_,z in rows)+']\n\n'+src[src.index('def newWitness'):]
src=src.replace('298854860472607/1000000000000000',str(floor)).replace('5802296989257764873023130868656027/294003309600000000000000000000000000',str(extra))
part='''private theorem gate_slab {w : Pt} {q : ℝ}
    (hg : s-w.1<w.2) (hl : 0≤2*b-1-w.1) (hd : 0<(1+w.1)/2-17/100)
    (ratio : rho*(w.1-17/100)≤q*((1+w.1)/2-17/100))
    (level : q*(2*b-1-w.1)<w.2) : Gate w := by
  refine ⟨hg,?_⟩
  have a := mul_le_mul_of_nonneg_left ratio hl
  have z := mul_lt_mul_of_pos_right level hd
  nlinarith only [a,z]

private theorem gate_far {w : Pt} (hg : s-w.1<w.2) (hl : 2*b-1≤w.1)
    (hx : 1/2<w.1) (hy : 0<w.2) : Gate w := by
  refine ⟨hg,?_⟩
  have top := mul_nonpos_of_nonneg_of_nonpos (show 0≤rho by norm_num [rho]) (sub_nonpos.mpr hl)
  have left := mul_nonpos_of_nonpos_of_nonneg top (show 0≤w.1-17/100 by linarith)
  exact lt_of_le_of_lt left (mul_pos hy (by linarith))

theorem new_mem {p : Pt} (hp : p∈newWitness) : HorizonGateFrame.Patch p := by
  obtain ⟨cell,hcell,hp⟩ := RationalTrapezoidMass.mem_window_iff.mp hp
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hcell
  rcases hcell with '''+'|'.join('rfl' for _ in rows)+'''
  all_goals rcases hp with ⟨⟨xl,xr⟩,lo,hi⟩
            norm_num at xl xr lo hi
'''
for i,j,rate,_ in rows:
    x='2*p.1'+('-1' if i else '')
    y='2*p.2'+('-1' if j else '')
    part+=f'  · refine ⟨({x},{y}),{i},{j},?_,?_,?_⟩\n'
    part+='    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat\' constructor) <;> linarith only [xl,xr,lo,hi]\n'
    if (i,j)==(0,1):
        part+='    · right; right; refine ⟨rfl,rfl,?_⟩\n'
        part+=('      apply gate_far' if rate is None else f'      apply gate_slab (q:=({rate}))')+' <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]\n'
    else:
        part+=('    · exact Or.inl ⟨rfl,rfl⟩\n' if (i,j)==(0,0) else '    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)\n')
    part+='    · ext <;> simp [lift]\n'
src=src[:src.index('theorem new_mem')]+part+'\n'+src[src.index('theorem total_mass'):]
write('HorizonGateMass',src)
coef=read('HorizonSeamCoefficient').replace('HorizonSeam','HorizonGate')
base=F('0.298854860472607')
coef=coef.replace(str(base),str(floor)).replace(str((4*base-1)/(4*base+1)),str((4*floor-1)/(4*floor+1)))
coef=coef.replace('2.6400629450354889',fmt(bound)).replace('2.6400629450354888',fmt(bound-F(1,10**16)))
write('HorizonGateCoefficient',coef)
thm=read('HorizonSeamHeadline').replace('HorizonSeam','HorizonGate')
thm=thm.replace('import HorizonGateOldSum\n','').replace('HorizonGateOldSum.no_old_sum','HorizonGateFrame.no_old_sum')
thm=thm.replace('2.6400629450354889',fmt(bound))
write('HorizonGateHeadline',thm)
print('rational trapezoids',len(rows),'floor',fmt(floor),'coefficient upper',fmt(bound))

