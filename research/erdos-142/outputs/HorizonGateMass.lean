import HorizonSeamMass
import HorizonGateCommon

/-! Rational vertical sections give an area floor for the curved third-tag guard. -/
namespace HorizonGateMass
open Set MeasureTheory RefinedRowGeometry
open HorizonGateFrame
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

abbrev oldWitness := HorizonSeamMass.oldWitness
theorem old_mem {p : Pt} (hp : p∈oldWitness) : p∈HorizonCornerMass.witness ∧ (13/50)*(p.1-191/300)<p.2 := HorizonSeamMass.old_mem hp
theorem measurable_old : MeasurableSet oldWitness := HorizonSeamMass.measurable_old

def cells : List RationalTrapezoidMass.Cell := [
  RationalTrapezoidMass.Cell.mk (1/4) (197089060000057/515280000000000) (0) (1/200000000) (13/50) (-533/15000),
  RationalTrapezoidMass.Cell.mk (197089060000057/515280000000000) (62995819620019/152000000000000) (0) (1/200000000) (-2) (62995820000019/76000000000000),
  RationalTrapezoidMass.Cell.mk (3/4) (454729060000057/515280000000000) (0) (100000001/200000000) (13/50) (5017/15000),
  RationalTrapezoidMass.Cell.mk (454729060000057/515280000000000) (138995819620019/152000000000000) (0) (100000001/200000000) (-2) (176995820000019/76000000000000),
  RationalTrapezoidMass.Cell.mk (4500870380003591/16231320000000000) (169987460000057/608000000000000) (-1) (10484129980003591/12882000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (169987460000057/608000000000000) (345970740000133/1216000000000000) (-1) (10484129980003591/12882000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (345970740000133/1216000000000000) (1171236880064960613043100297398589/4115572730759228014356000000000000) (-1) (10484129980003591/12882000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (1171236880064960613043100297398589/4115572730759228014356000000000000) (43995820000019/152000000000000) (-311037882380190171/470779100000095000) (25664252721165924799850443613249/35779211600007220000000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (43995820000019/152000000000000) (357962380000171/1216000000000000) (-2548315221421711539/3796211900000855000) (207953280777998153709973992519241/288512104400064980000000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (357962380000171/1216000000000000) (36395820000019/121600000000000) (-260832738380190171/382619100000095000) (21059253978666890902114443613249/29079051600007220000000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (36395820000019/121600000000000) (369954020000209/1216000000000000) (-2668339546182091881/3856170100001045000) (213231798795339664332314879745739/293068927600079420000000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (369954020000209/1216000000000000) (93987460000057/304000000000000) (-682087927140570513/971537300000285000) (53967764451002604910871330839747/73836834800021660000000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (93987460000057/304000000000000) (381945660000247/1216000000000000) (-2788363870942472223/3916128300001235000) (218510316812681174954655766972237/297625750800093860000000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (381945660000247/1216000000000000) (193970740000133/608000000000000) (-1424188016661331197/1973053700000665000) (110574787910675965132913105292743/149952081200050540000000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (193970740000133/608000000000000) (78787460000057/243200000000000) (-581677639140570513/795217300000285000) (44757766966004537115399330839747/60436514800021660000000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (78787460000057/243200000000000) (4637349969770672055474343613249/14099901700894452996000000000000) (-185525022380190171/250379100000095000) (1286523260447121823228222146659/1729891963637020000000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (4637349969770672055474343613249/14099901700894452996000000000000) (24995820000019/76000000000000) (0) (100000001/200000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (24995820000019/76000000000000) (197089060000057/515280000000000) (0) (100000001/200000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (197089060000057/515280000000000) (62995819620019/152000000000000) (0) (100000001/200000000) (-2) (100995820000019/76000000000000)]

def newWitness : Set Pt := RationalTrapezoidMass.window cells
def witness : Set Pt := oldWitness ∪ newWitness
def areaFloor : ℝ := 2989257505675837/10000000000000000

theorem measurable_new : MeasurableSet newWitness := RationalTrapezoidMass.measurable_window _
theorem measurable_witness : MeasurableSet witness := measurable_old.union measurable_new

theorem new_mass : volume newWitness = ENNReal.ofReal (1347825911384126351239489865572720147598524418684224721315036556637654421836981888078825356181622948916181603909410961138951059741355600404903474475641371212212329672173868283459551634246979457623/68050116048006465472347919805147332802433036539991752938393763174836868419932043541822803025341501083244594681078402455029339303173092278560168102073598017280422605358669376000000000000000000000000 : ℝ) := by
  have hv : cells.all (fun v => decide v.valid) = true := by decide +kernel
  have sep : cells.Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have eq : RationalTrapezoidMass.mass cells = 1347825911384126351239489865572720147598524418684224721315036556637654421836981888078825356181622948916181603909410961138951059741355600404903474475641371212212329672173868283459551634246979457623/68050116048006465472347919805147332802433036539991752938393763174836868419932043541822803025341501083244594681078402455029339303173092278560168102073598017280422605358669376000000000000000000000000 := by decide +kernel
  rw [newWitness,RationalTrapezoidMass.volume_window _ (fun v h =>
    of_decide_eq_true (List.all_eq_true.mp hv v h)) sep,eq]
  norm_num

private theorem gate_slab {w : Pt} {q : ℝ}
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
  rcases hcell with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hp with ⟨⟨xl,xr⟩,lo,hi⟩
            norm_num at xl xr lo hi
  · refine ⟨(2*p.1,2*p.2),0,0,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · exact Or.inl ⟨rfl,rfl⟩
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2),0,0,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · exact Or.inl ⟨rfl,rfl⟩
    · ext <;> simp [lift]
  · refine ⟨(2*p.1-1,2*p.2-1),1,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · ext <;> simp [lift]
  · refine ⟨(2*p.1-1,2*p.2-1),1,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(1184139367140570513/1853137300000285000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(2428290896661331197/3736253700000665000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(311037882380190171/470779100000095000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(311037882380190171/470779100000095000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(2548315221421711539/3796211900000855000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(260832738380190171/382619100000095000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(2668339546182091881/3856170100001045000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(682087927140570513/971537300000285000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(2788363870942472223/3916128300001235000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(1424188016661331197/1973053700000665000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(581677639140570513/795217300000285000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(185525022380190171/250379100000095000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_slab (q:=(185525022380190171/250379100000095000)) <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_far <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_⟩
      apply gate_far <;> dsimp [s,rho,HorizonGateFrame.b,HorizonSeamFrame.b] <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]

theorem total_mass (sep : Disjoint oldWitness newWitness) :
    ENNReal.ofReal areaFloor ≤ volume witness := by
  rw [witness,measure_union sep measurable_new,new_mass]
  refine le_trans ?_ (add_le_add_left HorizonSeamMass.old_mass _)
  norm_num [areaFloor,← ENNReal.ofReal_add]

#print axioms old_mem
#print axioms new_mem
#print axioms new_mass
#print axioms total_mass
end
end HorizonGateMass
