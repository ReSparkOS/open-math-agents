from fractions import Fraction as F
from pathlib import Path
import json,re
root=Path(__file__).resolve().parents[1]
d=json.loads((root/'work'/'phase37_notch_cycle.json').read_text())
a,b=map(int,d['moduli']);V=d['sites'];rows=d['rows']
s='''import JointCornerMass

/-! Direct all-height obstruction on a positive-area region of the discarded notch. -/
namespace JointCornerNotchCycle
open RefinedRowGeometry (Pt ModRow lift)
open JointCornerBase (params)
open private leftCell from JointCornerMass
noncomputable section
set_option maxHeartbeats 2000000

def zone (p : Pt) : Prop :=
  2311886/1581255<2*p.1+p.2 ∧ 128400000000053/106000000000000<p.1+p.2 ∧
  p.1<46313067500023086323/184690584000000000000 ∧ p.2<6249999999987/6500000000000

theorem restored_notch {p : Pt} (h : zone p) : ∃ w, params.strip w ∧ p=lift w 0 1 ∧
    2*p.1+p.2<11328900000003869/7738000000000000 := by
  rcases h with ⟨a,b,c,d⟩
  refine ⟨(2*p.1,2*p.2-1),?_,?_,?_⟩
  · dsimp [JointRidgeParameters.Data.strip,RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.n,
      JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,
      JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.a,
      RefinedRowGeometry.a,params]
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,Or.inl ?_⟩ <;> linarith only [a,b,c,d]
  · ext <;> simp [lift]
  · linarith only [a,b,c,d]

private def v : Fin 15 → Pt → Pt
'''
for n,(i,j,k,u,v) in enumerate(V):
    s+=f'  | {n},p => (p.1+({F(i,a)-u}),p.2+({F(j,b)-v}))\n'
s+='''
private theorem member {p : Pt} (h : zone p) (i : Fin 15) : v i p∈({p} ∪ JointCornerMass.witness) := by
  obtain ⟨a,b,c,d⟩ := h
  fin_cases i
  · exact Or.inl (by simp [v])
'''
raw=(root/'outputs'/'JointCornerBase.lean').read_text(encoding='utf-8-sig')
cs=[list(map(F,re.findall(r'-?\d+(?:/\d+)?',row))) for row in re.findall(r'Cell\.mk (.+?),?$',raw,re.M)]
for n,(i,j,k,u,v) in enumerate(V[1:],1):
    if k<18:
        lit=','.join(f'({t})' for t in cs[k])
        s+=f'''  · apply Or.inr ∘ Or.inl ∘ Or.inl
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨{lit}⟩,by simp [JointCornerBase.cells],?_⟩
'''
    else:
        assert k==22
        s+='''  · apply Or.inr ∘ Or.inr
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨leftCell 1 0,by simp [JointCornerMass.triangles],?_⟩
'''
    s+='''    norm_num [RationalTrapezoidMass.Cell.contains,leftCell,v]
    exact ⟨⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩,
      by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
'''
s+='''
/-- No height, including an unbounded or nonmeasurable one, can increase strictly on all proper rows. -/
theorem no_strict_height {p : Pt} (hp : zone p) :
    ¬∃ h : Pt→ℝ, ∀ x∈({p} ∪ JointCornerMass.witness), ∀ y∈({p} ∪ JointCornerMass.witness),
      ∀ z∈({p} ∪ JointCornerMass.witness), ModRow x y z → x≠z → 2*h y<h x+h z := by
  rintro ⟨h,g⟩
'''
for i,(q,m,r) in enumerate(rows):
    lo,mi,hi=[(F(V[t][0],a)-V[t][3],F(V[t][1],b)-V[t][4]) for t in (q,m,r)]
    k,l=[lo[j]-2*mi[j]+hi[j] for j in (0,1)]
    assert k.denominator==l.denominator==1
    co='fst' if lo[0]!=hi[0] else 'snd'
    s+=f'''  have r{i} : 2*h (v {m} p)<h (v {q} p)+h (v {r} p) := by
    apply g _ (member hp _) _ (member hp _) _ (member hp _)
    · refine ⟨{k},{l},?_,?_⟩ <;> norm_num [v] <;> ring
    · intro he
      have e := congrArg Prod.{co} he
      norm_num [v] at e
'''
s+='  linarith only ['+','.join('r'+str(i) for i in range(15))+']\n'
P=[tuple(map(F,v)) for v in d['validity_polygon']]
D1=F(2311886,1581255);D2=F(128400000000053,106000000000000);y=max(v for u,v in P)
xl=min(x for x,_ in P);xm=D1-D2;xr=max(x for x,_ in P)
s+=f'''
private def strips : List RationalTrapezoidMass.Cell :=
  [⟨{xl},{xm},-2,{D1},0,{y}⟩,
   ⟨{xm},{xr},-1,{D2},0,{y}⟩]

theorem zone_area :
    ENNReal.ofReal ({d['area']} : ℝ) ≤ MeasureTheory.volume {{p | zone p}} := by
  have valid : strips.all (fun c => decide c.valid)=true := by decide +kernel
  have apart : strips.Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have size : RationalTrapezoidMass.mass strips={d['area']} := by decide +kernel
  have subset : RationalTrapezoidMass.window strips ⊆ {{p | zone p}} := by
    intro p h
    obtain ⟨c,hc,hh⟩ := RationalTrapezoidMass.mem_window_iff.mp h
    simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    all_goals
      rcases hh with ⟨⟨l,r⟩,lo,hi⟩
      norm_num at l r lo hi
      change zone p
      unfold zone
      exact ⟨by linarith only [l,r,lo,hi],by linarith only [l,r,lo,hi],
        by linarith only [l,r,lo,hi],by linarith only [l,r,lo,hi]⟩
  have volume := RationalTrapezoidMass.volume_window strips
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp valid c hc)) apart
  have le := MeasureTheory.measure_mono (μ:=MeasureTheory.volume) subset
  rw [volume,size] at le
  norm_num at le ⊢
  exact le

#print axioms restored_notch
#print axioms no_strict_height
#print axioms zone_area
end
end JointCornerNotchCycle
'''
(root/'outputs'/'JointCornerNotchCycle.lean').write_text(s,encoding='utf-8')
