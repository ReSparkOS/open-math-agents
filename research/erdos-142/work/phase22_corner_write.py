"""Generate the stand-alone Lean finite-witness certificate; check all polygon data exactly."""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
from phase9_three_lift_certificate import polygon,area,interiors_overlap
from phase19_shifted_area import axis_strips


BINS = 32

def corner_line(i):
    D,delta,CB=F(19,80),F(1,80),F(73667,160000)
    r=delta*(2*i+1)/4
    den=(D+2*r)**2
    return CB*D/den-1,CB*2*r*r/den,r


def data():
    trim,delta=F(1,10**8),F(1,80)
    A,B,c=F(125,192),F(221,192),F(1219,960)
    L,h,d=F(221,480),F(21,80),F(19,96)
    C=L+trim
    sq=[(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1),(-1,-1,-c)]
    old=[[(1,0,F(1,2)),(1,1,A),(-1,-1,-B)],
         [(1,0,F(1,2)),(0,-1,-F(1,2)),(1,1,B+trim)],
         [(-1,0,-F(1,2)),(0,1,F(1,2)),(1,1,B+trim),(2,1,F(3,2)+trim)]]
    polys=[(f"old{i}",polygon(sq+p)) for i,p in enumerate(old)]
    band=[(1,0,0),(0,1,trim),(0,-1,-h),(-1,-1,-L)]
    def new(tag,facets):
        i,j=tag
        return [((1-a+i)/2,(1-L+a+n+j)/2) for a,n in reversed(polygon(band+facets))]
    for i,j in ((1,0),(0,1)):
        polys.append((f"odd{i}h",new((i,j),[(0,1,delta)])))
        for u in range(2):
            # A tangent to m*Cbar/(D+2m) at the center of each half bin
            # majorizes that concave function on the whole strip.
            a0,b0=delta*u/2,delta*(u+1)/2
            k,g0,_=corner_line(u)
            polys.append((f"odd{i}{u}",new((i,j),[(0,1,a0),(0,-1,-b0),(-1,-1-k,g0-L)])))
    lines=[]
    for i in range(BINS):
        left,right=2*d*i/BINS,2*d*(i+1)/BINS
        mid=(left+right)/2
        slope=(1+trim)*h*C/(2*(C-mid/2)**2)
        intercept=(1+trim)*h*(C-mid)/(C-mid/2)+slope*mid
        m=F((slope*10**8)//1,10**8)
        r=F(((intercept*10**8)//1)+2,10**8)
        assert 2*m*C*(r-(1+trim)*h)>(r/2+m*C-(1+trim)*h)**2
        lines.append((r,m))
        polys.append((f"z{i}",new((0,0),[(1,0,left),(-1,0,-right),(m,1,r)])))
    assert all(p for _,p in polys)
    assert all(not interiors_overlap(p,q) for (_,p),(_,q) in combinations(polys,2))
    return polys,lines


def write():
    root=Path(__file__).resolve().parents[1]
    baseline=(root/"outputs/ShiftedCutArea.lean").read_text(encoding="utf8")
    polys,lines=data()
    parts=[(name,v) for name,p in polys for v in axis_strips(p)]
    mass=sum(area(p) for _,p in polys)
    assert mass>F("0.2943438145591944")
    rat=lambda v:f"({v})"
    string=baseline.split("private def strips")[0]
    string=string.replace("import ShiftedCutTile","import OptimizedCornerTile\nimport PlanarTileIntegerBound\nimport ShiftedCutConstant")
    string=string.replace("ShiftedCut","OptimizedCorner").replace("import OptimizedCornerConstant","import ShiftedCutConstant")
    string=string.replace("at the shifted planar cut","for the optimized-corner construction")
    string=string.replace("1/1000000","1/100000000")
    string+="private def strips : List Strip := [\n"
    string+=",\n".join("  Strip.mk "+" ".join(map(rat,row)) for _,row in parts)+"]\n"
    middle=baseline[baseline.index("\ndef witness"):baseline.index("\nprivate def above")]
    rfl="|".join(["rfl"]*len(parts))
    middle=middle.replace("|".join(["rfl"]*15),rfl).replace("5295903606893/18000000000000",str(mass))
    middle=middle.replace("maxHeartbeats 3000000","maxHeartbeats 80000000")
    middle=middle.replace("simp [strips,List.pairwise_cons,forall_eq_or_imp]",
                          "simp (config := {maxSteps := 4000000}) [strips,List.pairwise_cons,forall_eq_or_imp]")
    string+=middle+"\nprivate def above (a n : ℝ) : Prop :=\n  "
    string+=" ∨ ".join(f"{rat(r)}-{rat(m)}*a<n" for r,m in lines)
    string+="""

private theorem score_of_above {a n : ℝ} (ha : a<221/480) (h : above a n) :
    (1+trim)*(21/80)*(221/480+trim-a)<n*(221/480+trim-a/2) := by
  have den : 0<221/480+trim-a/2 := by dsimp [trim]; linarith
  rcases h with """+"|".join(["h"]*len(lines))+"\n"
    for r,m in lines:
        v=(r/2+m*(F(221,480)+F(1,10**8))-(1+F(1,10**8))*F(21,80))/m
        string+=f"  · have prod := mul_pos (sub_pos.mpr h) den\n    dsimp [trim] at prod ⊢\n    nlinarith only [prod,sq_nonneg (a-{rat(v)})]\n"
    for i in range(2):
        k,g0,r=corner_line(i)
        string+=f"""
private theorem corner{i} {{m b : ℝ}} (hm : 0<m) (h : {rat(k)}*m+{rat(g0)}<b) :
    (73667/160000)*m<(19/80+2*m)*(m+b) := by
  have prod := mul_pos (sub_pos.mpr h) (show 0<19/80+2*m by linarith)
  nlinarith only [prod,sq_nonneg (m-{rat(r)})]
"""
    string+="""
private theorem from_zero {p : Pt} (hw : unitOpen (2*p.1,2*p.2))
    (lo : 1/80<2*p.1+2*p.2-739/480) (hi : 2*p.1+2*p.2-739/480<21/80)
    (ha : 1-2*p.1<221/480) (ht : above (1-2*p.1) (2*p.1+2*p.2-739/480)) : finiteTile p := by
  right
  refine ⟨(2*p.1,2*p.2),0,0,⟨⟨hw,?_,hi,Or.inl lo⟩,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
  · dsimp [n,trim]; linarith
  · exact score_of_above ha ht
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
            string+=f"  · left; refine ⟨?_,?_,{branch}⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>\n      repeat' first | apply And.intro | linarith\n"
        elif role.startswith("odd"):
            w,tag=("(2*p.1-1,2*p.2),1,0","Or.inl ⟨rfl,rfl⟩") if role[3]=="1" else ("(2*p.1,2*p.2-1),0,1","Or.inr (Or.inl ⟨rfl,rfl⟩)")
            choice="Or.inl" if role[4]=="h" else "Or.inr"
            string+=f"  · right; refine ⟨{w},⟨?_,{tag}⟩,?_⟩\n"
            if role[4]=="h":
                string+="    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]\n      refine ⟨?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith\n"
            else:
                num=int(role[4])
                string+=f"    · refine ⟨?_,?_,?_,Or.inr (corner{num} ?_ ?_)⟩ <;> dsimp [n,b,trim,unitOpen,RefinedRowGeometry.unitOpen] <;> repeat' first | apply And.intro | linarith\n"
            string+="    · ext <;> simp [lift,RefinedRowGeometry.lift]\n"
        else:
            idx=int(role[1:])
            choice="right; "*idx+("left; " if idx+1<len(lines) else "")+"linarith"
            string+=f"  · apply from_zero\n    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith\n    · linarith\n    · linarith\n    · linarith\n    · {choice}\n"
    string+=f"""
def area : ℝ := {mass}

theorem improves_shifted_cut : SevenCoefficient.coefficient area <
    SevenCoefficient.coefficient ShiftedCutConstant.theta := by
  apply SevenCoefficient.coefficient_lt_of_area_gt ShiftedCutConstant.theta_pos
    _ (by norm_num [area])
  have := ShiftedCutConstant.theta_bounds.2
  norm_num [area] at *
  linarith

theorem integer_lower_bound (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient area+ε)*
      Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨_,H,B,hH,hb,hg⟩ := admissible_scorePatch (ε:=trim) (η:=trim) (u:=trim) (t:=trim)
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
  apply PlanarTileIntegerBound.eventual_lower_bound (T:=fun p => p∈witness) (h:=H) (B:=B)
    measurable_witness (fun p hp => tile_unit _ (witness_subset hp)) hH
    (fun p hp => hb p (witness_subset hp))
    (fun x y z hx hy hz => hg x y z (witness_subset hx) (witness_subset hy) (witness_subset hz))
    (by norm_num [area]) (by norm_num [area]) ?_ ε hε
  change area ≤ volume.real witness
  rw [measureReal_def,volume_witness,ENNReal.toReal_ofReal (by norm_num)]
  rfl

#print axioms volume_witness
#print axioms improves_shifted_cut
#print axioms integer_lower_bound
end
end OptimizedCornerArea
"""
    (root/"outputs/OptimizedCornerArea.lean").write_text(string,encoding="utf8")
    print(len(parts),"physical trapezoids, certified area",str(mass),float(mass))


if __name__=="__main__":
    write()
