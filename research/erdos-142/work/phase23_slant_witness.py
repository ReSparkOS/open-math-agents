"""Generate the finite rational paired-slant tile and its Lean area certificate."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import re

from phase9_three_lift_certificate import area, interiors_overlap, polygon
from phase19_shifted_area import axis_strips

OUT = Path(__file__).resolve().parents[1] / "outputs"
L, h, D, H, K = map(F, ("49/80", "173/560", "107/560", "453/1120", "239/2240"))
A, B, c = map(F, ("67/112", "123/112", "191/160"))
C0, beta, g = map(F, ("779/1280", "16581/163840", "1015/1024"))
eps = F(1, 10**9)
C = C0 + eps
small = (h-D)/2
FACTORS = ["(173/560)", "(173/560+(a/2-16581/163840)/(1015/1024))",
           "(453/1120)", "(49/80-a/2)"]
ROOTS = [(h, F(0)), (h-beta/g, 1/(2*g)), (H, F(0)), (L, F(-1,2))]


def upper_tangent(mid, intercept, slope):
    """Rational tangent above (1+eps)(r+sa)(C-a)/(C-a/2), rounded upward."""
    ratio = (C-mid)/(C-mid/2)
    m = (1+eps)*(slope*ratio-(intercept+slope*mid)*C/(2*(C-mid/2)**2))
    r = (1+eps)*(intercept+slope*mid)*ratio-m*mid
    unit = 10**9
    m, r = F((m*unit).__ceil__(), unit), F((r*unit).__ceil__()+1, unit)
    q2 = (1+eps)*slope-m/2
    q1 = m*C-r/2-(1+eps)*(slope*C-intercept)
    q0 = C*(r-(1+eps)*intercept)
    assert q2>0 and 4*q2*q0>q1*q1
    return r,m,-q1/(2*q2)


def guard_tangent(n, tall):
    """Lower support for the exact maximum horizontal extent of the guard."""
    E = C0-beta+g*h if tall else C0
    slope = (g if tall else 0)-D*E/(D+2*n)**2
    intercept = C0+(g*n if tall else 0)-n*E/(D+2*n)-slope*n
    return intercept,slope,n,tall


def shapes(mesh=80):
    shear = F(9,1024)
    tau0 = F(11,5120)+shear*c
    square = [(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1),(-1,-1,-c)]
    old = [
        [(1,0,F(1,2)),(1,1,A),(-1,-1,-B)],
        [(1,0,F(1,2)),(shear,shear-1,tau0-F(1,2)),(1,1,B+eps)],
        [(-1,0,-F(1,2)),(0,1,F(1,2)),(1,1,B+eps),(2-shear,1-shear,F(3,2)+eps-tau0)]]
    polys = [(("old",i),polygon(square+walls)) for i,walls in enumerate(old)]
    band = [(1,0,0),(-1,0,F(-1,2)),(0,1,eps),(0,-1,-H),(-1,-1,-L)]
    def add(role,i,j,extra):
        p = polygon(band+extra)
        if p:
            polys.append((role,[((1-a+i)/2,(1-L+a+n+j)/2) for a,n in reversed(p)]))
        return bool(p)

    guards = [guard_tangent(F(57,1000),False),guard_tangent(F(95,1000),True),
              guard_tangent(F(104,1000),True)]
    r1,m1,_,_ = guards[1]
    r2,m2,_,_ = guards[2]
    switch = (r1-r2)/(m2-m1)
    limits = [eps,small,switch,K]
    assert limits==sorted(limits)
    for i,j in ((1,0),(0,1)):
        for k,(lower,upper) in enumerate(zip(limits,limits[1:])):
            r,m,_,_ = guards[k]
            add(("odd",i,False,k),i,j,[(0,1,lower),(0,-1,-upper),(-1,m,-r)])
        add(("odd",i,False,-1),i,j,[(0,1,K),(0,-1,-h)])
        add(("odd",i,True,-1),i,j,[(0,1,h),(1,-g,beta-g*h)])
    cuts=sorted({F(j,mesh) for j in range(mesh//2+1)} |
                {beta,2*beta,2*(beta+g*(H-h)),2*(L-H),F(1,2)})
    tangents=[]
    for l,r in zip(cuts,cuts[1:]):
        branch = next(k for k,limit in enumerate((2*beta,2*(beta+g*(H-h)),2*(L-H),F(1,2))) if r<=limit)
        q,m,w = upper_tangent((l+r)/2,*ROOTS[branch])
        roof = l>=beta
        facet = (1,-g,beta-g*h) if roof else (0,-1,-h)
        if add(("zero",len(tangents),roof,branch),0,0,
               [(1,0,l),(-1,0,-r),(-m,1,q),facet,(0,1,K)]):
            tangents.append((q,m,w,branch))
    assert all(not interiors_overlap(p,q) for (_,p),(_,q) in combinations(polys,2))
    return polys,tangents,guards


def source(mesh=80):
    polys,tangents,guards=shapes(mesh)
    mass=sum(area(p) for _,p in polys)
    parts=[(role,row) for role,p in polys for row in axis_strips(p)]
    template=(OUT/"VariableCutArea.lean").read_text(encoding="utf8").replace("VariableCut","SlantCut")
    before,rest=template.split("private def strips",1)
    before=before.replace("variable-cut construction","paired-slant construction").replace(
        "1/100000000","1/1000000000")
    before+="private def strips : List Strip := [\n"
    before+=",\n".join("  Strip.mk "+" ".join(f"({v})" for v in row) for _,row in parts)+"]\n"
    body=rest[rest.index("\ndef witness"):rest.index("\nprivate theorem easyGuard")]
    body=re.sub(r'rcases ht with (rfl\|)+rfl','rcases ht with '+'|'.join(['rfl']*len(parts)),body)
    body=re.sub(r'ENNReal.ofReal \(\d+/\d+\)',f'ENNReal.ofReal ({mass})',body)
    proofs=""
    for k,(r,m,center,tall) in enumerate(guards):
        higher=" (hz : 173/560<107/560+2*n w)" if tall else ""
        side="right; right; refine ⟨hz,?_⟩" if tall else "right; left"
        proofs+=f"""
private theorem guard{k} {{w : Pt}} (hn : 0<n w){higher}
    (line : a w < ({r})+({m})*n w) : lowGuard w := by
  {side}
  have z : 0<107/560+2*n w := by linarith
  have p := mul_pos (sub_pos.mpr line) z
  nlinarith only [p,sq_nonneg (n w-({center}))]
"""
    for i,(r,m,w,k) in enumerate(tangents):
        proofs+=f"""
private theorem tangent{i} {{a n : ℝ}} (ha : a<1/2) (line : ({r})+({m})*a<n) :
    (1+trim)*{FACTORS[k]}*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-({w}))]
"""
    tests=template[template.index("\nprivate theorem compare "):template.index("\nset_option maxHeartbeats 30000000")]
    tests=tests.replace("173/560-11/112+a/2","173/560+(a/2-16581/163840)/(1015/1024)").replace(
        "49/80+trim","779/1280+trim").replace("11/56",str(2*beta))
    proofs+=tests+"""
set_option maxHeartbeats 40000000 in
theorem witness_subset : witness ⊆ {p : Pt | finiteTile p} := by
  intro p h
  change finiteTile p
  simp only [witness,strips,covered,mem_union,notMem_empty,or_false] at h
  rcases h with """+"|".join(["h"]*len(parts))+"""
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
"""
    for role,_ in parts:
        if role[0]=="old":
            old=["Or.inl ?_","Or.inr (Or.inl ?_)","Or.inr (Or.inr ?_)"][role[1]]
            proofs+=f"""  · left; refine ⟨?_,?_,{old}⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen,SlantCutOld.tau]) <;>
      repeat' first | apply And.intro | linarith
"""
            continue
        zero=role[0]=="zero"
        i,j=(0,0) if zero else (role[1],1-role[1])
        w=f"(2*p.1-{i},2*p.2-{j})"
        tag="Or.inr (Or.inr ⟨rfl,rfl,?_⟩)" if zero else "Or.inl ⟨rfl,rfl⟩" if i==1 else "Or.inr (Or.inl ⟨rfl,rfl⟩)"
        roof="Or.inr" if role[2] else "Or.inl"
        if zero or role[3]==-1:
            guard="left; dsimp [n]; linarith"
        else:
            guard=f"apply guard{role[3]} <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith"
        proofs+=f"""  · right; refine ⟨{w},{i},{j},⟨?_,{tag}⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,{roof} ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · {guard}
"""
        if zero:
            proofs+=f"""    · have ha : a {w}<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent{role[1]} (n:=n {w}) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
"""
            if role[3]==0:
                proofs+="      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)\n"
            elif role[3]==1:
                proofs+="      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)\n"
            elif role[3]==2:
                proofs+="      exact Or.inr (Or.inl ht)\n"
            else:
                proofs+="      exact Or.inl ht\n"
        proofs+="    · ext <;> simp [lift,RefinedRowGeometry.lift]\n"
    tail=template[template.index("\ndef area :"):]
    tail=re.sub(r'def area : ℝ := \d+/\d+',f'def area : ℝ := {mass}',tail)
    tail=tail.replace("  apply PlanarTile", "    (by norm_num [trim])\n  apply PlanarTile")
    return mass,parts,before+body+proofs+tail


def headline(mass):
    from phase23_variable_area import headline as prior_headline
    coefficient,source=prior_headline(mass)
    return coefficient,source.replace("VariableCut","SlantCut").replace("variable-cut","paired-slant")


if __name__=="__main__":
    mass,parts,src=source()
    coefficient,head=headline(mass)
    (OUT/"SlantCutArea.lean").write_text(src,encoding="utf8")
    (OUT/"SlantCutHeadline.lean").write_text(head,encoding="utf8")
    print("Trapezoids",len(parts),"exact area",mass,"decimal",float(mass),"coefficient upper",coefficient)
