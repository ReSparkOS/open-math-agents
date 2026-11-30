"""Build a finite rational inner witness for the strip with its exposed shoulder."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from phase9_three_lift_certificate import polygon, area, interiors_overlap
from phase19_shifted_area import axis_strips
from phase21_mixed_write_finite import data as raised_data

OUT = Path(__file__).resolve().parents[1]/"outputs"
TRIM, L, H, TOP = F(1,10**8), F(11,24), F(25,96), F(13,48)
T, CORNER = F(29,192), F(1,64)


def shapes():
    polygons = [(name,p) for name,p in raised_data()[0] if name.startswith("old")]
    lines = []
    def add(name,i,j,facets):
        region = polygon([(1,0,0),(0,1,TRIM),(-1,-1,-L)]+facets)
        assert region, name
        polygons.append((name,[((1-a+i)/2,(1-L+a+n+j)/2) for a,n in reversed(region)]))
    lower = [(0,-1,-H)]
    shoulder = [(0,1,H),(0,-1,-TOP),(1,-1,T-H)]
    for i,j in ((1,0),(0,1)):
        add(f"odd{i}h",i,j,lower+[(0,1,CORNER)])
        add(f"odd{i}b",i,j,lower+[(0,-1,-CORNER),(-1,-2,-L)])
        add(f"odd{i}s",i,j,shoulder)
    # From each tangent to the concave score threshold, take a slightly
    # higher rational line whose validity is checkable by its discriminant.
    for start,end,roof,bins in ((F(0),2*T,H,5),(2*T,2*(L-H),TOP,2)):
        for z in range(bins):
            left = start+(end-start)*z/bins
            right = start+(end-start)*(z+1)/bins
            mid = (left+right)/2
            C = L+TRIM
            slope = (1+TRIM)*roof*C/(2*(C-mid/2)**2)
            intercept = (1+TRIM)*roof*(C-mid)/(C-mid/2)+slope*mid
            m = F((slope*10**6)//1,10**6)
            r = F((intercept*10**6)//1+2,10**6)
            assert 2*m*C*(r-(1+TRIM)*roof) > (r/2+m*C-(1+TRIM)*roof)**2
            add(f"z{len(lines)}",0,0,lower+[(1,0,left),(-1,0,-right),(m,1,r)])
            lines.append((r,m,roof))
    add("shoulder00",0,0,shoulder)
    assert all(not interiors_overlap(p,q) for (_,p),(_,q) in combinations(polygons,2))
    return polygons, lines


def witness_source():
    polys, lines = shapes()
    parts = [(role,v) for role,p in polys for v in axis_strips(p)]
    mass = sum(area(p) for _,p in polys)
    assert mass>F("0.29444")
    original = (OUT/"RaisedStripArea.lean").read_text(encoding="utf8")
    s = original.split("private def strips")[0].replace("RaisedStrip","Shoulder")
    s = s.replace("raised-strip construction","strip with an exposed shoulder")
    s += "private def strips : List Strip := [\n"
    s += ",\n".join("  Strip.mk "+" ".join(f"({v})" for v in row) for _,row in parts)+"]\n"
    chunk = original[original.index("\ndef witness"):original.index("\nprivate def above")]
    chunk = chunk.replace("143620201448116436889630353/487975792824000000000000000",str(mass))
    chunk = chunk.replace("|".join(["rfl"]*21),"|".join(["rfl"]*len(parts)))
    s += chunk
    for i,(r,m,roof) in enumerate(lines):
        val=(r/2+m*(L+TRIM)-(1+TRIM)*roof)/m
        s+=f"""
private theorem tangent{i} {{a n : ℝ}} (ha : a<11/24) (h : ({r})-({m})*a<n) :
    (1+trim)*({roof})*(11/24+trim-a)<n*(11/24+trim-a/2) := by
  have den : 0<11/24+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr h) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-({val}))]
"""
    s+="""
private theorem weaker {a n : ℝ} (ha : a<11/24)
    (h : (1+trim)*(13/48)*(11/24+trim-a)<n*(11/24+trim-a/2)) :
    (1+trim)*(25/96)*(11/24+trim-a)<n*(11/24+trim-a/2) := by
  dsimp [trim] at *
  linarith

private theorem from_zero {p : Pt} (hw : unitOpen (2*p.1,2*p.2))
    (lo : 1/64<2*p.1+2*p.2-37/24) (hi : 2*p.1+2*p.2-37/24<13/48)
    (roof : 2*p.1+2*p.2-37/24<25/96 ∨
      2*p.1+2*p.2-37/24<25/96+(1-2*p.1)-29/192)
    (patch : scorePatch trim trim (2*p.1,2*p.2)) : finiteTile p := by
  right
  refine ⟨(2*p.1,2*p.2),0,0,⟨⟨hw,?_,hi,Or.inl lo,roof⟩,Or.inr (Or.inr ⟨rfl,rfl,patch⟩)⟩,?_⟩
  · dsimp [n,trim]; linarith
  · ext <;> simp [lift,RefinedRowGeometry.lift]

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
            corner="Or.inr" if role.endswith("b") else "Or.inl"
            roof="Or.inr" if role.endswith("s") else "Or.inl"
            s+=f"""  · right; refine ⟨{w},⟨?_,{tag}⟩,?_⟩
    · dsimp [strip,a,RefinedRowGeometry.a,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,{corner} ?_,{roof} ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
"""
        else:
            shoulder = role=="shoulder00"
            idx = 0 if shoulder else int(role[1:])
            top_branch = "right" if shoulder else "left"
            s+=f"""  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · {top_branch}; linarith
    · change (1+trim)*(25/96)*(11/24+trim-(1-2*p.1)) < (2*p.1+2*p.2-37/24)*(11/24+trim-(1-2*p.1)/2) ∧ _
      have ht := tangent{idx} (a:=1-2*p.1) (n:=2*p.1+2*p.2-37/24) (by linarith) (by linarith)
"""
            if lines[idx][2]==H:
                s+="      exact ⟨ht,Or.inl (by dsimp [a,RefinedRowGeometry.a]; linarith)⟩\n"
            else:
                s+="      exact ⟨weaker (by linarith) ht,Or.inr ht⟩\n"
    s+=original[original.index("\ndef area :"):].replace("143620201448116436889630353/487975792824000000000000000",str(mass)).replace("RaisedStripArea","ShoulderArea")
    s=s.replace("theorem improves_shifted_cut", "theorem improves_shifted_cut")
    return mass,len(parts),s


if __name__=="__main__":
    mass,count,source=witness_source()
    (OUT/"ShoulderArea.lean").write_text(source,encoding="utf8")
    print(count,"physical trapezoids; certified rational sum",mass,float(mass))

