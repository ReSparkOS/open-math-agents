"""Generate the improved tilted-seam witness from the initial certified area proof."""
from fractions import Fraction as F
from pathlib import Path
from phase37_tilted_retune import A, R, ETA, geometry, test, mass, bracket
from phase19_shifted_area import axis_strips
from torus_polygons import scale

out=Path(__file__).resolve().parents[1]/'outputs'
b,c,t=A+R/2,F(293,457),F(5,37)
assert test(b,c,t,slanted=True)==('pass',)
base,forms=geometry(b,c,t,slanted=True)
oldfloor=F('0.2971430496001119')
_,extra,_=mass(b,c,t,slanted=True)
u=t+F(1,10**17)
lost=u*(1-c)**2/2
floor,coef=bracket(oldfloor+extra-lost)
assert floor==F('0.2978391559961351')
tags=[(0,0),(1,1),(0,1)]
rows=[(i,j,z) for (i,j),p in zip(tags,forms)
      for z in axis_strips(scale(p,F(1,2),(F(i,2),F(j,2))))]
def cell(z):
    return 'RationalTrapezoidMass.Cell.mk '+' '.join(f'({v})' for v in z)

s=(out/'TiltedSeamMass.lean').read_text(encoding='utf-8-sig')
s=s.replace('TiltedSeamMass','RisingSeamMass')
s=s.replace('different horizontal supports','a sloping boundary for the third tag')
s=s.replace('(p.1-129/200)/25',f'({t})*(p.1-{c})')
s=s.replace('129/200 < p.1',f'{c} < p.1')
i=s.index('private def cutCell :=')
j=s.index('private def cutCover',i)
s=s[:i]+'private def cutCell := '+cell((c,F(1),F(0),F(0),u,-u*c))+'\n'+s[j:]
s=s.replace('20164000000000005041/8000000000000000000000',str(lost))
s=s.replace('7656714628000051/2720000000000000000',str(extra))
s=s.replace('92949224441671/312500000000000',str(floor))
i=s.index('def cells :')
j=s.index('def newWitness',i)
s=s[:i]+'def cells : List RationalTrapezoidMass.Cell := [\n'+',\n'.join(
    '  '+cell(row) for _,_,row in rows)+']\n\n'+s[j:]
mem_start=s.index('theorem new_mem');mem_end=s.index('theorem total_mass',mem_start)
part=f"""theorem new_mem {{p : Pt}} (hp : p ∈ newWitness) : ∃ (w : Pt) (i j : ℤ),
    (1/2<w.1 ∧ 2*w.1+w.2<2*({b}) ∧ (1/100000000:ℝ)<w.2 ∧ w.2<({t})*(1+w.1-2*({c}))) ∧
    ((i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ (i=0 ∧ j=1 ∧ 4*({b})-2<2*w.1+w.2)) ∧ p=lift w i j := by
  obtain ⟨cell,hcell,hp⟩ := RationalTrapezoidMass.mem_window_iff.mp hp
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hcell
  rcases hcell with {'|'.join(['rfl']*len(rows))}
  all_goals rcases hp with ⟨⟨xl,xr⟩,lo,hi⟩
            norm_num at xl xr lo hi
"""
for i,j,_ in rows:
    x='2*p.1'+('-1' if i else '')
    y='2*p.2'+('-1' if j else '')
    tag='by simp' if (i,j)!=(0,1) else 'by right; right; refine ⟨rfl,rfl,?_⟩; dsimp; linarith'
    part+=f"""  · refine ⟨({x},{y}),{i},{j},?_,{tag},?_⟩
    · dsimp; (repeat' constructor) <;> linarith
    · ext <;> simp [lift]
"""
s=s[:mem_start]+part+'\n'+s[mem_end:]
(out/'RisingSeamMass.lean').write_text(s,encoding='utf-8')
print('slope',t,'c',c,'b',b,'height cutoff',ETA,'trapezoids',len(rows))
print('new',extra,'crop upper',lost,'floor',floor,'explicit coefficient',coef)
