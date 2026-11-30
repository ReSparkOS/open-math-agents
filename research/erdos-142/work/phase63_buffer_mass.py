"""Build the rational trapezoids and their Lean membership and mass proofs."""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations

out = Path(__file__).resolve().parent.parent/"outputs"
b = F(62995820000019,76000000000000)
c,t = F(191,300),F(13,50)
s = F(4043129980003591,6441000000000000)
l,p,rho = 2*b-1,F(17,100),F(10009,10000)
rows=[]
grid=10**12
def floor(x):return F((x*grid).__floor__(),grid)
def ceil(x):return -floor(-x)
def pieces(tag,lo,hi,floors,roofs,cert=None):
    cuts={lo,hi}
    lines=floors+roofs
    for (m,h),(n,j) in combinations(lines,2):
        if m!=n and lo<(v:=F(j-h,m-n))<hi:cuts.add(v)
    edges=sorted(cuts)
    for a,bx in zip(edges,edges[1:]):
        mid=(a+bx)/2
        key=lambda line:line[0]*mid+line[1]
        bot=max(floors,key=key);top=min(roofs,key=key)
        if key(top)<=key(bot):continue
        i,j=tag
        ml,bl=bot; mt,bt=top
        cell=(ceil((a+i)/2),floor((bx+i)/2),ceil(ml),ceil((bl+j-ml*i)/2),
              floor(mt),floor((bt+j-mt*i)/2))
        # If rounding pinches an endpoint, trim that interval by a few ulps.
        a,bx,ml,bl,mt,bt=cell
        if (mt-ml)*a+bt-bl<0:a+=F(1,10**10)
        if (mt-ml)*bx+bt-bl<0:bx-=F(1,10**10)
        if a<bx:rows.append((tag,(a,bx,ml,bl,mt,bt),cert))
roofs=[(F(-2),2*b),(t,t*(1-2*c))]
floors=[(F(0),F(1,10**8))]
for tag in [(0,0),(1,1)]:pieces(tag,F(1,2),b,floors,roofs)
edges=[F(1,2)]+[F(i,100) for i in range(56,66)]+[l]
for a,r in zip(edges,edges[1:]):
    v=(a+r)/2
    d=(1+v)/2-p
    Y=rho*(l-v)*(v-p)/d
    m=(rho*(l+p-2*v)-Y/2)/d
    h=Y-m*v
    pieces((0,1),a,r,floors+[(-1,s),(m,h)],roofs,("tangent",v,m,h))
pieces((0,1),l,b,floors+[(-1,s)],roofs,("far",))
pieces((0,1),F(58,100),F(59,100),[(-F(58,100),F(51,1000)+F(58,100)**2)],
       [(-F(58,100),F(513,10000)+F(58,100)**2)],("band",))
area=sum((v-u)*((n-m)*(u+v)+2*(j-h))/2 for _,(u,v,m,h,n,j),_ in rows)
old=F("0.2962808230370959")-F(34322888888888890209,2000000000000000000000)
massfloor=F("0.29893118")
assert old+area>=massfloor,(float(old+area),float(massfloor))
print(len(rows),"cells; exact new mass",area,"total floor before decimal rounding",float(old+area))
txt="""import BufferedSeamGeometry
namespace BufferedSeamMass
open Set MeasureTheory RefinedRowGeometry BufferedSeam
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
abbrev oldWitness := HorizonSeamMass.oldWitness
def cells : List RationalTrapezoidMass.Cell := [
"""
txt+=",\n".join("  .mk "+" ".join(f"({f})" for f in z) for tag,z,cert in rows)+"]\n"
txt+="""
def newWitness : Set Pt := RationalTrapezoidMass.window cells
def witness : Set Pt := oldWitness ∪ newWitness
def areaFloor : ℝ := 0.29893118
theorem measurable_new : MeasurableSet newWitness := RationalTrapezoidMass.measurable_window _
"""
txt+=f"""
theorem new_mass : volume newWitness = ENNReal.ofReal ({area} : ℝ) := by
  have hv : cells.all (fun c => decide c.valid) = true := by decide +kernel
  have sep : cells.Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have h : RationalTrapezoidMass.mass cells = {area} := by decide +kernel
  rw [newWitness,RationalTrapezoidMass.volume_window _ (fun v h => of_decide_eq_true
    (List.all_eq_true.mp hv v h)) sep,h]
  norm_num
"""
txt+="""
private theorem tangent_guard {w : Pt} {m k v : ℝ}
    (pos : 0<(1+w.1)/2-17/100) (above : m*w.1+k<w.2) (curve : 0≤m/2+rho)
    (identity : (m*w.1+k)*((1+w.1)/2-17/100)-rho*(2*b-1-w.1)*(w.1-17/100)
      =(m/2+rho)*(w.1-v)^2) :
    rho*(2*b-1-w.1)*(w.1-17/100)<w.2*((1+w.1)/2-17/100) := by
  have h := mul_lt_mul_of_pos_right above pos
  linarith only [h,identity,mul_nonneg curve (sq_nonneg (w.1-v))]

theorem new_mem {p : Pt} (hp : p∈newWitness) : Patch p := by
  obtain ⟨cell,hcell,hp⟩ := RationalTrapezoidMass.mem_window_iff.mp hp
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hcell
  rcases hcell with """+"|".join("rfl" for _ in rows)+"""
  all_goals rcases hp with ⟨⟨xl,xr⟩,lo,hi⟩
            norm_num at xl xr lo hi
"""
for (i,j),z,cert in rows:
    x="2*p.1"+("-1" if i else "")
    y="2*p.2"+("-1" if j else "")
    txt+=f"  · refine ⟨({x},{y}),{i},{j},?_,?_,?_⟩\n"
    txt+="    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]\n"
    if i==j:txt+=("    · exact Or.inl ⟨rfl,rfl⟩\n" if not i else "    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)\n")
    elif cert[0]=="band":
        txt+="    · right; right; refine ⟨rfl,rfl,Or.inr ?_⟩\n      dsimp [Band]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]\n"
    else:
        txt+="    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩\n      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]\n"
        if cert[0]=="far":
            txt+="      · apply lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num [HorizonGateFrame.rho]) (by dsimp [HorizonGateFrame.b,HorizonSeamFrame.b]; linarith only [xl])) (by dsimp; linarith only [xl])) (mul_pos (by dsimp; linarith only [xl,xr,lo]) (by dsimp; linarith only [xl]))\n"
        else:
            _,v,m,h=cert
            txt+=f"      · apply tangent_guard (w:=({x},{y})) (m:=({m})) (k:=({h})) (v:=({v}))\n"
            txt+="        · dsimp; linarith only [xl]\n        · dsimp; linarith only [xl,xr,lo]\n        · norm_num [rho,HorizonGateFrame.rho]\n        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring\n"
    txt+="    · ext <;> simp [lift]\n"
txt+="""
theorem total_mass (sep : Disjoint oldWitness newWitness) :
    ENNReal.ofReal areaFloor ≤ volume witness := by
  rw [witness,measure_union sep measurable_new,new_mass]
  refine le_trans ?_ (add_le_add_left HorizonSeamMass.old_mass _)
  norm_num [areaFloor,← ENNReal.ofReal_add]

#print axioms new_mem
#print axioms total_mass
end
end BufferedSeamMass
"""
(out/"BufferedSeamMass.lean").write_text(txt,encoding="utf8")
