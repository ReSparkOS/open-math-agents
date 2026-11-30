"""Build finite, strictly trimmed inner polygons for the variable-cut integer theorem."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from math import ceil, log, log2, sqrt
import re
from phase9_three_lift_certificate import polygon, area, interiors_overlap
from phase19_shifted_area import axis_strips

OUT = Path(__file__).resolve().parents[1] / "outputs"
L, h, T, D, H = F(49,80), F(173,560), F(11,112), F(107,560), F(453,1120)
A, B, c = F(67,112), F(123,112), F(191,160)
split, g0, g1 = F(33,560), F(5693,10000), -F(5,4)
eps = F(1,10**8)
C = L+eps


def upper_tangent(mid, k0, k1):
    ratio = (C-mid)/(C-mid/2)
    slope = (1+eps)*(k1*ratio-(k0+k1*mid)*C/(2*(C-mid/2)**2))
    intercept = (1+eps)*(k0+k1*mid)*ratio-slope*mid
    scale = 10**8
    s, r = F(int(slope*scale//1)+1,scale), F(int(intercept*scale//1)+2,scale)
    q2 = (1+eps)*k1-s/2
    q1 = s*C-r/2-(1+eps)*(k1*C-k0)
    q0 = C*(r-(1+eps)*k0)
    assert q2>0 and 4*q2*q0>q1*q1
    return r,s,-q1/(2*q2)


def shapes(mesh=64):
    old=[(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1),(-1,-1,-c)]
    cases=[[(1,0,F(1,2)),(1,1,A),(-1,-1,-B)],
           [(1,0,F(1,2)),(0,-1,-F(1,2)),(1,1,B+eps)],
           [(-1,0,-F(1,2)),(0,1,F(1,2)),(1,1,B+eps),(2,1,F(3,2)+eps)]]
    polys=[(('old',i),polygon(old+extra)) for i,extra in enumerate(cases)]
    band=[(1,0,0),(-1,0,-F(1,2)),(0,1,eps),(0,-1,-H),(-1,-1,-L)]
    def add(role,i,j,extra):
        shape=polygon(band+extra)
        if shape:
            physical=[((1-a+i)/2,(1-L+a+n+j)/2) for a,n in reversed(shape)]
            polys.append((role,physical))
            return True
        return False

    for i,j in [(1,0),(0,1)]:
        add(('odd',i,False,False),i,j,[(0,-1,-split),(-1,g1,-g0)])
        add(('odd',i,False,True),i,j,[(0,1,split),(0,-1,-h)])
        add(('odd',i,True,True),i,j,[(0,1,h),(1,-1,T-h)])

    cuts=sorted({F(j,mesh) for j in range(mesh//2+1)}|{T,2*T,2*(T+H-h),F(1,2)})
    tangent_data=[]
    for left,right in zip(cuts,cuts[1:]):
        idx=len(tangent_data)
        branch=0 if right<=2*T else 1 if right<=2*(T+H-h) else 2
        k0,k1=[(h,0),(h-T,F(1,2)),(H,0)][branch]
        r,s,w=upper_tangent((left+right)/2,k0,k1)
        slope_roof=left>=T
        roof=(1,-1,T-h) if slope_roof else (0,-1,-h)
        if add(('zero',idx,slope_roof,branch),0,0,[(1,0,left),(-1,0,-right),
                   (-s,1,r),roof,(0,1,split)]):
            tangent_data.append((r,s,w,branch))
    assert all(not interiors_overlap(p,q) for (_,p),(_,q) in combinations(polys,2))
    return polys,tangent_data


def source(mesh=64):
    polys,tangents=shapes(mesh)
    mass=sum(area(p) for _,p in polys)
    parts=[(role,row) for role,p in polys for row in axis_strips(p)]
    template=(OUT/'ThirdsCutArea.lean').read_text(encoding='utf8').replace('ThirdsCut','VariableCut')
    header=template.split('private def strips')[0].replace('thirds-cut construction','variable-cut construction')
    header+='private def strips : List Strip := [\n'
    header+=',\n'.join('  Strip.mk '+' '.join(f'({v})' for v in row) for _,row in parts)+']\n'
    body=template[template.index('\ndef witness'):template.index('\nprivate theorem tangent0')]
    body=re.sub(r'rcases ht with (rfl\|)+rfl','rcases ht with '+'|'.join(['rfl']*len(parts)),body)
    body=re.sub(r'ENNReal.ofReal \(\d+/\d+\)',f'ENNReal.ofReal ({mass})',body)
    proof= r"""
private theorem easyGuard {w : Pt} (hn : 0<n w) (ha : a w<1/2)
    (hg : 33/560<n w ∨ a w<5693/10000-5*(n w)/4) : lowGuard w := by
  rcases hg with hi|lo
  · right; right
    constructor
    · linarith
    · have z : 0<107/560+2*n w := by linarith
      have p := mul_pos (sub_pos.mpr ha) z
      nlinarith only [p,sq_nonneg (n w-57/560)]
  · right; left
    have z : 0<107/560+2*n w := by linarith
    have p := mul_pos (sub_pos.mpr lo) z
    nlinarith only [p,sq_nonneg (n w-80433/1400000)]

private theorem makeStrip {w : Pt} (hw : unitOpen w) (hn : trim<n w)
    (hN : n w<453/1120) (ha : a w<1/2)
    (roof : n w<173/560 ∨ n w<173/560+a w-11/112)
    (guard : 33/560<n w ∨ a w<5693/10000-5*(n w)/4) : strip trim w :=
  ⟨hw,hn,hN,ha,roof,easyGuard (lt_trans (by norm_num [trim]) hn) ha guard⟩
"""
    factors=['(173/560)','(173/560-11/112+a/2)','(453/1120)']
    for i,(r,m,w,branch) in enumerate(tangents):
        proof+=f"""
private theorem tangent{i} {{a n : ℝ}} (ha : a<1/2) (line : ({r})+({m})*a<n) :
    (1+trim)*{factors[branch]}*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-({w}))]
"""
    proof+=r"""
private theorem compare {a : ℝ} (ha : a<1/2) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a) ≤
    (1+trim)*(173/560)*(49/80+trim-a) ↔ a≤11/56 := by
  have p : 0<1+trim := by norm_num [trim]
  have q : 0<49/80+trim-a := by dsimp [trim]; linarith
  rw [mul_le_mul_iff_left₀ q,mul_le_mul_iff_right₀ p]
  constructor <;> intro h <;> linarith

private theorem compareRev {a : ℝ} (ha : a<1/2) :
    (1+trim)*(173/560)*(49/80+trim-a) ≤
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a) ↔ 11/56≤a := by
  have p : 0<1+trim := by norm_num [trim]
  have q : 0<49/80+trim-a := by dsimp [trim]; linarith
  rw [mul_le_mul_iff_left₀ q,mul_le_mul_iff_right₀ p]
  constructor <;> intro h <;> linarith

set_option maxHeartbeats 30000000 in
theorem witness_subset : witness ⊆ {p : Pt | finiteTile p} := by
  intro p h
  change finiteTile p
  simp only [witness,strips,covered,mem_union,notMem_empty,or_false] at h
  rcases h with """+'|'.join(['h']*len(parts))+r"""
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
"""
    for role,_ in parts:
        if role[0]=='old':
            branch=['Or.inl ?_','Or.inr (Or.inl ?_)','Or.inr (Or.inr ?_)'][role[1]]
            proof+=f"""  · left; refine ⟨?_,?_,{branch}⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
"""
            continue
        zero=role[0]=='zero'
        i,j=(0,0) if zero else (role[1],1-role[1])
        w=f'(2*p.1-{i},2*p.2-{j})'
        tag='Or.inr (Or.inr ⟨rfl,rfl,?_⟩)' if zero else 'Or.inl ⟨rfl,rfl⟩' if i==1 else 'Or.inr (Or.inl ⟨rfl,rfl⟩)'
        roof='Or.inr' if role[2] else 'Or.inl'
        guard='Or.inl' if zero or role[3] else 'Or.inr'
        proof+=f"""  · right; refine ⟨{w},{i},{j},⟨?_,{tag}⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact {roof} (by linarith)
      · exact {guard} (by linarith)
"""
        if zero:
            proof+=f"""    · have ha : a {w}<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent{role[1]} (n:=n {w}) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
"""
            if role[3]==0:
                proof+=f'      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩\n'
            elif role[3]==1:
                proof+=f'      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩\n'
            else:
                proof+='      exact Or.inl ht\n'
        proof+='    · ext <;> simp [lift,RefinedRowGeometry.lift]\n'
    tail=template[template.index('\ndef area :'):]
    tail=re.sub(r'def area : ℝ := \d+/\d+',f'def area : ℝ := {mass}',tail)
    return mass,parts,header+body+proof+tail


def round_down(x,places):
    return f'{int(x*(10**places))/(10**places):.{places}f}'


def headline(mass):
    base=(OUT/'ThirdsCutHeadline.lean').read_text(encoding='utf8').replace('ThirdsCut','VariableCut').replace('thirds-cut witness','variable-cut witness')
    # These decimals are hints. Lean verifies the inequalities by rational arithmetic.
    coef=f'{ceil(10**7*2*sqrt(log2(1/float(mass))))/10**7:.7f}'
    small=(4*mass-1)/(4*mass+1)
    base=base.replace('2.649759',coef).replace('0.29621',round_down(mass,7))
    base=base.replace('0.08460230',round_down(small,11)).replace('0.1696100',round_down(log(4*float(mass))-1e-10,10))
    return coef,base


if __name__=='__main__':
    mass,parts,src=source()
    coef,head=headline(mass)
    (OUT/'VariableCutArea.lean').write_text(src,encoding='utf8')
    (OUT/'VariableCutHeadline.lean').write_text(head,encoding='utf8')
    print('Trapezoids',len(parts),'area',mass,'decimal',float(mass),'target coefficient',coef)

