"""Generate a short rational certificate for an ordered family of seam scores."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import argparse

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--original-128",action="store_true",help="check the independent 0359 partition")
original=parser.parse_args().original_128

out=Path(__file__).resolve().parent.parent/"outputs"
b=F(62995820000019,76000000000000)
l=2*b-1
s=F(4043129980003591,6441000000000000)
rho=F(100001,100000)
eps=F(1,10**9)
roof=[(-2,2*b),(F(13,50),F(13,50)*(1-2*F(191,300)))]
floor=[(0,F(1,10**8))]
rows=[]
poles=[]
grid=10**16 if original else 10**12

def round_up(x):
    return F((x*grid).__ceil__(),grid)

def round_down(x):
    return -round_up(-x)

def add(tag,left,right,lower,cert=None):
    lines=lower+roof
    edges={left,right}
    for (m,h),(n,j) in combinations(lines,2):
        if m!=n and left<(x:=F(j-h,m-n))<right:
            edges.add(x)
    cuts=sorted(edges)
    for x,y in zip(cuts,cuts[1:]):
        mid=(x+y)/2
        val=lambda z:z[0]*mid+z[1]
        low=max(lower,key=val)
        high=min(roof,key=val)
        if val(low)>=val(high):
            continue
        i,j=tag
        a=round_up((x+i)/2)
        r=round_down((y+i)/2)
        m,h=round_up(low[0]),round_up((low[1]+j-i*low[0])/2)
        n,k=round_down(high[0]),round_down((high[1]+j-i*high[0])/2)
        if (n-m)*a+k-h<0:
            a+=F(1,10**13 if original else 10**10)
        if (n-m)*r+k-h<0:
            r-=F(1,10**13 if original else 10**10)
        if a<r:
            rows.append((tag,(a,r,m,h,n,k),cert))

for tag in [(0,0),(1,1)]:
    add(tag,F(1,2),b,floor)
left=F(57,100)
cuts=([F(1,2)+(l-F(1,2))*i/128 for i in range(129)] if original else
      [F(1,2),left]+[left+(l-left)*i/12 for i in range(1,13)])
for x,r in zip(cuts,cuts[1:]):
    center=(x+r)/2
    p=(1-(center if original else r))/2
    u=max(F(0),(b-p)/(F(1,2)-p)-2/rho)
    den=(1+center)/2-p
    height=rho*(l-center)*(center-p)/den
    slope=(rho*(l+p-2*center)-height/2)/den
    intercept=height-slope*center
    if original:
        rate=rho*(r-p)/((1+r)/2-p)
        slope,intercept=-rate,rate*l
    poles.append((p,u))
    add((0,1),x,r,floor+[(-1,s),(slope,intercept),(u,-u*p+eps)],
        (p,u,center,slope,intercept))
add((0,1),l,b,floor+[(-1,s)])
mass=sum((r-a)*((n-m)*(a+r)+2*(k-h))/2 for _,(a,r,m,h,n,k),_ in rows)
old=F("0.2962808230370959")-F(34322888888888890209,2000000000000000000000)
area_floor=F("0.2989424782" if original else "0.29894431539")
assert old+mass>area_floor
print("Poles:",len(poles),"cells:",len(rows),"certified total before rounding:",float(old+mass))

src="""import SeamPoleGeometry
import HorizonSeamMass
namespace SeamPoleMass
open Set MeasureTheory RefinedRowGeometry SeamPoleFamily
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
abbrev oldWitness := HorizonSeamMass.oldWitness
def poles : List Pole := [
"""
src+=",\n".join(f"  ({p},{u})" for p,u in poles)+"]\n"
src+="""theorem all_valid : ∀ p∈poles, Valid p := by decide +kernel
theorem ordered : poles.Pairwise (fun p q => q.1≤p.1) := by decide +kernel
def score := build poles all_valid ordered
def cells : List RationalTrapezoidMass.Cell := [
"""
src+=",\n".join("  .mk "+" ".join(f"({f})" for f in row) for _,row,_ in rows)+"]\n"
src+=f"""
def newWitness : Set Pt := RationalTrapezoidMass.window cells
def witness : Set Pt := oldWitness ∪ newWitness
def areaFloor : ℝ := {area_floor}
theorem measurable_new : MeasurableSet newWitness := RationalTrapezoidMass.measurable_window _

theorem new_mass : volume newWitness = ENNReal.ofReal ({mass} : ℝ) := by
  have hv : cells.all (fun c => decide c.valid) = true := by decide +kernel
  have sep : cells.Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have h : RationalTrapezoidMass.mass cells = {mass} := by decide +kernel
  rw [newWitness,RationalTrapezoidMass.volume_window _ (fun v h => of_decide_eq_true
    (List.all_eq_true.mp hv v h)) sep,h]
  norm_num
"""
src+="""
private theorem tangent {w : Pt} {t : Pole} {m k v : ℝ}
    (pos : 0<(1+w.1)/2-t.1) (above : m*w.1+k<w.2) (curve : 0≤m/2+rho)
    (identity : (m*w.1+k)*((1+w.1)/2-t.1)-rho*(2*b-1-w.1)*(w.1-t.1)
      =(m/2+rho)*(w.1-v)^2) : curved t w := by
  have h := mul_lt_mul_of_pos_right above pos
  unfold curved den
  linarith only [h,identity,mul_nonneg curve (sq_nonneg (w.1-v))]

theorem new_mem {p : Pt} (hp : p∈newWitness) : Patch poles p := by
  obtain ⟨cell,hcell,hp⟩ := RationalTrapezoidMass.mem_window_iff.mp hp
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hcell
  rcases hcell with """+"|".join("rfl" for _ in rows)+"""
  all_goals rcases hp with ⟨⟨xl,xr⟩,lo,hi⟩
            norm_num at xl xr lo hi
"""
for (i,j),_,cert in rows:
    x="2*p.1"+("-1" if i else "")
    y="2*p.2"+("-1" if j else "")
    src+=f"  · refine ⟨({x},{y}),{i},{j},?_,?_,?_⟩\n"
    src+="    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]\n"
    if i==j:
        src+=("    · exact Or.inl ⟨rfl,rfl⟩\n" if not i else "    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)\n")
    else:
        src+="    · right; right; refine ⟨rfl,rfl,?_,?_⟩\n      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]\n"
        if cert is None:
            src+="      · left; dsimp [b,HorizonGateFrame.b,HorizonSeamFrame.b]; linarith only [xl]\n"
        else:
            p,u,v,m,h=cert
            src+=f"      · right; refine ⟨(({p}),({u})),by decide +kernel,?_,?_⟩\n"
            src+=f"        · apply tangent (m:=({m})) (k:=({h})) (v:=({v}))\n"
            src+="          · norm_num; linarith only [xl]\n          · dsimp; linarith only [xl,xr,lo]\n          · norm_num [rho]\n          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring\n"
            src+="        · norm_num [den,eps]; linarith only [xl,xr,lo]\n"
    src+="    · ext <;> simp [lift]\n"
src+="""
theorem total_mass (sep : Disjoint oldWitness newWitness) :
    ENNReal.ofReal areaFloor ≤ volume witness := by
  rw [witness,measure_union sep measurable_new,new_mass]
  refine le_trans ?_ (add_le_add_left HorizonSeamMass.old_mass _)
  norm_num [areaFloor,← ENNReal.ofReal_add]
#print axioms new_mem
#print axioms total_mass
end
end SeamPoleMass
"""
if original:
    # On these slabs use the original right-end estimate of the normalized ratio.
    # Store one rational slope and pole per cell, and share the proof tactic.
    marker="theorem new_mem"
    start=src.index(marker)
    body=src.index("  · refine ⟨",start)
    tail=src.index("theorem total_mass",body)
    cases=src[body:tail].split("  · refine ⟨(")
    alternative=[]
    for case,(_,_,cert) in zip(cases[1:],rows,strict=True):
        if cert is not None:
            p,u,v,m,h=cert
            a=case.index("        · apply tangent")
            z=case.index("        · norm_num [den,eps]",a)
            case=case[:a]+f"        · certify_slab ({-m})\n"+case[z:]
        alternative.append("  · refine ⟨("+case)
    helper="""
private theorem slab {w : Pt} {p : Pole} {q : ℝ}
    (endLeft : 0≤2*b-1-w.1) (pos : 0≤(1+w.1)/2-p.1)
    (ratio : rho*(w.1-p.1)≤q*((1+w.1)/2-p.1))
    (height : q*(2*b-1-w.1)≤w.2) : curved p w := by
  have a := mul_le_mul_of_nonneg_right ratio endLeft
  have h := mul_le_mul_of_nonneg_right height pos
  unfold curved den
  linarith only [show rho*(2*b-1-w.1)*(w.1-p.1)≤
    q*(2*b-1-w.1)*((1+w.1)/2-p.1) by nlinarith only [a],h]

macro "certify_slab " q:term : tactic =>
  `(tactic| apply slab (q:=$q) <;> norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith)

"""
    src=src[:src.index("private theorem tangent")]+helper+src[start:body]+"".join(alternative)+src[tail:]
    src=src.replace("SeamPoleMass","SeamPoleMass128").replace("5000000\n","100000000\n")
name="SeamPoleMass128" if original else "SeamPoleMass"
(out/(name+".lean")).write_text(src,encoding="utf8")
