"""Exact thirds-cut inner polygons and their standalone Lean area proof.

Run from the checkout with python work/phase22_thirds_area.py. Uses the existing
rational half-plane clipping and vertical trapezoid decomposition helpers.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from phase9_three_lift_certificate import polygon, area, interiors_overlap
from phase19_shifted_area import axis_strips

OUT = Path(__file__).resolve().parents[1] / "outputs"
TRIM, L, H = F(1,10**8), F(3,5), F(3,10)
C = L+TRIM


def tangent(mid, k0, k1):
    ratio = (C-mid)/(C-mid/2)
    slope = (1+TRIM)*(k1*ratio-(k0+k1*mid)*C/(2*(C-mid/2)**2))
    intercept = (1+TRIM)*(k0+k1*mid)*ratio-slope*mid
    scale = 10**8
    s = F((slope*scale)//1+1, scale)
    r = F((intercept*scale)//1+2, scale)
    quadratic = (1+TRIM)*k1-s/2
    linear = s*C-r/2-(1+TRIM)*(k1*C-k0)
    constant = C*(r-(1+TRIM)*k0)
    assert quadratic>0 and 4*quadratic*constant > linear**2
    return r,s,-linear/(2*quadratic)


def shapes():
    old = [(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1),(-1,-1,-F(6,5))]
    cases = [[(1,0,F(1,2)),(1,1,F(3,5)),(-1,-1,-F(11,10))],
             [(1,0,F(1,2)),(0,-1,-F(1,2)),(1,1,F(11,10)+TRIM)],
             [(-1,0,-F(1,2)),(0,1,F(1,2)),(1,1,F(11,10)+TRIM),(2,1,F(3,2)+TRIM)]]
    polys = [(f"old{i}",polygon(old+extra)) for i,extra in enumerate(cases)]
    def add(name,i,j,extra):
        band=[(1,0,0),(-1,0,-F(1,2)),(0,1,TRIM),(0,-1,-F(2,5)),(-1,-1,-L)]
        shape=polygon(band+extra)
        assert shape,name
        polys.append((name,[((1-a+i)/2,(1-L+a+n+j)/2) for a,n in reversed(shape)]))
    for i,j in ((1,0),(0,1)):
        add(f"odd{i}mid",i,j,[(0,-1,-H)])
        add(f"odd{i}high",i,j,[(0,1,H),(1,-1,-F(1,5))])
    tangents=[]
    for idx in range(20):
        left,right = F(idx,50),F(idx+1,50)
        k0,k1 = (H,0) if right<=F(1,5) else (F(1,5),F(1,2))
        r,s,vertex=tangent((left+right)/2,k0,k1)
        roof=(0,-1,-H) if right<=F(1,10) else (1,-1,-F(1,5))
        add(f"z{idx}",0,0,[(1,0,left),(-1,0,-right),(-s,1,r),roof])
        tangents.append((r,s,vertex))
    assert all(not interiors_overlap(p,q) for (_,p),(_,q) in combinations(polys,2))
    return polys,tangents


def source():
    polys,tangents=shapes()
    mass=sum(area(p) for _,p in polys)
    parts=[(role,v) for role,p in polys for v in axis_strips(p)]
    assert mass>F("0.29620")
    template=(OUT/"OptimizedCornerArea.lean").read_text(encoding="utf8")
    s=template.split("private def strips")[0].replace("OptimizedCorner","ThirdsCut").replace("optimized-corner construction","thirds-cut construction")
    s+="private def strips : List Strip := [\n"
    s+=",\n".join("  Strip.mk "+" ".join(f"({v})" for v in row) for _,row in parts)+"]\n"
    body=template[template.index("\ndef witness"):template.index("\nprivate def above")]
    import re
    body=re.sub(r"rcases ht with (rfl\|)+rfl","rcases ht with "+"|".join(["rfl"]*len(parts)),body)
    body=re.sub(r"ENNReal.ofReal \(\d+/\d+\)",f"ENNReal.ofReal ({mass})",body)
    s+=body
    for idx,(r,m,vertex) in enumerate(tangents):
        factor="(3/10)" if idx<10 else "(1/5+a/2)"
        s+=f"""
private theorem tangent{idx} {{a n : ℝ}} (ha : a<1/2) (h : ({r})+({m})*a<n) :
    (1+trim)*{factor}*(3/5+trim-a)<n*(3/5+trim-a/2) := by
  have den : 0<3/5+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-({vertex}))]
"""
    s+="""
private theorem compare_factors {a : ℝ} (ha : a<1/2) :
    ((1+trim)*(1/5+a/2)*(3/5+trim-a) ≤ (1+trim)*(3/10)*(3/5+trim-a) ↔ a≤1/5) := by
  have h₁ : 0<1+trim := by norm_num [trim]
  have h₂ : 0<3/5+trim-a := by dsimp [trim]; linarith
  rw [mul_le_mul_iff_left₀ h₂,mul_le_mul_iff_right₀ h₁]
  constructor <;> intro h <;> linarith

private theorem compare_reverse {a : ℝ} (ha : a<1/2) :
    ((1+trim)*(3/10)*(3/5+trim-a) ≤ (1+trim)*(1/5+a/2)*(3/5+trim-a) ↔ 1/5≤a) := by
  have h₁ : 0<1+trim := by norm_num [trim]
  have h₂ : 0<3/5+trim-a := by dsimp [trim]; linarith
  rw [mul_le_mul_iff_left₀ h₂,mul_le_mul_iff_right₀ h₁]
  constructor <;> intro h <;> linarith

private theorem from_zero {p : Pt} (hw : unitOpen (2*p.1,2*p.2))
    (lo : trim<2*p.1+2*p.2-7/5) (hi : 2*p.1+2*p.2-7/5<2/5) (leftSlab : 1-2*p.1<1/2)
    (roof : 2*p.1+2*p.2-7/5<3/10 ∨ 2*p.1+2*p.2-7/5<3/10+(1-2*p.1)-1/10)
    (patch : scorePatch trim trim (2*p.1,2*p.2)) : finiteTile p := by
  right
  refine ⟨(2*p.1,2*p.2),0,0,⟨⟨hw,lo,hi,leftSlab,roof⟩,Or.inr (Or.inr ⟨rfl,rfl,patch⟩)⟩,?_⟩
  ext <;> simp [lift,RefinedRowGeometry.lift]

set_option maxHeartbeats 20000000 in
theorem witness_subset : witness ⊆ {p : Pt | finiteTile p} := by
  intro p h
  change finiteTile p
  simp only [witness,strips,covered,mem_union,notMem_empty,or_false] at h
  rcases h with """+"|".join(["h"]*len(parts))+"""
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
"""
    for role,_ in parts:
        if role.startswith("old"):
            branch=["Or.inl ?_","Or.inr (Or.inl ?_)","Or.inr (Or.inr ?_)"][int(role[3])]
            s+=f"""  · left; refine ⟨?_,?_,{branch}⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
"""
        elif role.startswith("odd"):
            w,tag=("(2*p.1-1,2*p.2),1,0","Or.inl ⟨rfl,rfl⟩") if role[3]=="1" else ("(2*p.1,2*p.2-1),0,1","Or.inr (Or.inl ⟨rfl,rfl⟩)")
            roof="Or.inr" if role.endswith("high") else "Or.inl"
            s+=f"""  · right; refine ⟨{w},⟨?_,{tag}⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,?_,{roof} ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
"""
        else:
            idx=int(role[1:])
            roof="left" if idx<5 else "right"
            s+=f"""  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · dsimp [trim]; linarith
    · linarith
    · linarith
    · {roof}; linarith
    · have hA : 1-2*p.1<1/2 := by linarith
      have ht := tangent{idx} (a:=1-2*p.1) (n:=2*p.1+2*p.2-7/5) hA (by linarith)
"""
            if idx<10:
                s+="      exact ⟨ht,((compare_factors hA).2 (by linarith)).trans_lt ht⟩\n"
            else:
                s+="      exact ⟨((compare_reverse hA).2 (by linarith)).trans_lt ht,ht⟩\n"
    tail=template[template.index("\ndef area :"):]
    tail=re.sub(r"def area : ℝ := \d+/\d+",f"def area : ℝ := {mass}",tail).replace("OptimizedCornerArea","ThirdsCutArea")
    tail=tail.replace("(by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])\n  apply PlanarTileIntegerBound","(by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])\n  apply PlanarTileIntegerBound")
    return mass,len(parts),s+tail


if __name__=="__main__":
    mass,count,lean=source()
    (OUT/"ThirdsCutArea.lean").write_text(lean,encoding="utf8")
    print(count,"rational trapezoids with area",mass,"=",float(mass))
