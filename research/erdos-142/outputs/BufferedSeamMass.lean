import BufferedSeamGeometry
namespace BufferedSeamMass
open Set MeasureTheory RefinedRowGeometry BufferedSeam
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
abbrev oldWitness := HorizonSeamMass.oldWitness
def cells : List RationalTrapezoidMass.Cell := [
  .mk (1/4) (382489248563/1000000000000) (0) (1/200000000) (13/50) (-17766666667/500000000000),
  .mk (95622312141/250000000000) (41444618171/100000000000) (0) (1/200000000) (-2) (828892368421/1000000000000),
  .mk (3/4) (882489248563/1000000000000) (0) (100000001/200000000) (13/50) (167233333333/500000000000),
  .mk (220622312141/250000000000) (91444618171/100000000000) (0) (100000001/200000000) (-2) (2328892368421/1000000000000),
  .mk (138647700299/500000000000) (7/25) (-1) (406929435647/500000000000) (13/50) (232233333333/500000000000),
  .mk (7/25) (57/200) (-1) (406929435647/500000000000) (13/50) (232233333333/500000000000),
  .mk (57/200) (11424966107/40000000000) (-1) (406929435647/500000000000) (13/50) (232233333333/500000000000),
  .mk (71406038169/250000000000) (29/100) (-283139855249/500000000000) (689977881107/1000000000000) (13/50) (232233333333/500000000000),
  .mk (29/100) (59/200) (-589247664679/1000000000000) (10884974317/15625000000) (13/50) (232233333333/500000000000),
  .mk (59/200) (3/10) (-152917193607/250000000000) (703252359453/1000000000000) (13/50) (232233333333/500000000000),
  .mk (3/10) (61/200) (-31678013137/50000000000) (709819588769/1000000000000) (13/50) (232233333333/500000000000),
  .mk (61/200) (31/100) (-327469339929/500000000000) (179084948893/250000000000) (13/50) (232233333333/500000000000),
  .mk (31/100) (313858866293/1000000000000) (-4223874591/6250000000) (722812780611/1000000000000) (13/50) (232233333333/500000000000),
  .mk (156929433147/500000000000) (63/200) (-4223874591/6250000000) (722812780611/1000000000000) (13/50) (232233333333/500000000000),
  .mk (63/200) (8/25) (-696219323769/1000000000000) (45577399409/62500000000) (13/50) (232233333333/500000000000),
  .mk (8/25) (13/40) (-179037890143/250000000000) (147123302933/200000000000) (13/50) (232233333333/500000000000),
  .mk (13/40) (328892368421/1000000000000) (-366747550253/500000000000) (741248231663/1000000000000) (13/50) (232233333333/500000000000),
  .mk (164446184211/500000000000) (382489248563/1000000000000) (0) (100000001/200000000) (13/50) (232233333333/500000000000),
  .mk (95622312141/250000000000) (41444618171/100000000000) (0) (100000001/200000000) (-2) (1328892368421/1000000000000),
  .mk (29/100) (59/200) (-29/50) (6937/10000) (-29/50) (13877/20000)]

def newWitness : Set Pt := RationalTrapezoidMass.window cells
def witness : Set Pt := oldWitness ∪ newWitness
def areaFloor : ℝ := 0.29893118
theorem measurable_new : MeasurableSet newWitness := RationalTrapezoidMass.measurable_window _

theorem new_mass : volume newWitness = ENNReal.ofReal (19811925909717853942260493421443589/1000000000000000000000000000000000000 : ℝ) := by
  have hv : cells.all (fun c => decide c.valid) = true := by decide +kernel
  have sep : cells.Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have h : RationalTrapezoidMass.mass cells = 19811925909717853942260493421443589/1000000000000000000000000000000000000 := by decide +kernel
  rw [newWitness,RationalTrapezoidMass.volume_window _ (fun v h => of_decide_eq_true
    (List.all_eq_true.mp hv v h)) sep,h]
  norm_num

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
  rcases hcell with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hp with ⟨⟨xl,xr⟩,lo,hi⟩
            norm_num at xl xr lo hi
  · refine ⟨(2*p.1,2*p.2),0,0,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · exact Or.inl ⟨rfl,rfl⟩
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2),0,0,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · exact Or.inl ⟨rfl,rfl⟩
    · ext <;> simp [lift]
  · refine ⟨(2*p.1-1,2*p.2-1),1,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · ext <;> simp [lift]
  · refine ⟨(2*p.1-1,2*p.2-1),1,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-12259893382444215807/26905900000000000000)) (k:=(171596979813255626067/538118000000000000000)) (v:=(53/100))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-15474734137444215807/28511875000000000000)) (k:=(4180326556280973532087/11404750000000000000000)) (v:=(113/200))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-16410375457444215807/28979275000000000000)) (k:=(4404337008402634386807/11591710000000000000000)) (v:=(23/40))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-16410375457444215807/28979275000000000000)) (k:=(4404337008402634386807/11591710000000000000000)) (v:=(23/40))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-209079802619809829/354825000000000000)) (k:=(3721184254380190171/9462000000000000000)) (v:=(117/200))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-18304478617444215807/29925475000000000000)) (k:=(4865938721183080660351/11970190000000000000000)) (v:=(119/200))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-1751176405222201437/2764025000000000000)) (k:=(1687117349369211927/4020400000000000000)) (v:=(121/200))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-20229009137444215807/30886875000000000000)) (k:=(593960908742188113263/1372750000000000000000)) (v:=(123/200))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-21202684657444215807/31373275000000000000)) (k:=(5592293311696561480927/12549310000000000000000)) (v:=(5/8))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-21202684657444215807/31373275000000000000)) (k:=(5592293311696561480927/12549310000000000000000)) (v:=(5/8))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-22183967017444215807/31863475000000000000)) (k:=(1168693076178494292771/2549078000000000000000)) (v:=(127/200))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-23172856217444215807/32357475000000000000)) (k:=(2033054795422474322717/4314330000000000000000)) (v:=(129/200))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply tangent_guard (w:=(2*p.1,2*p.2-1)) (m:=(-36569075940768038988930443613249/49855923939380972605800001805000)) (k:=(914101665110500720879941745379584757608651731/1894525109696476959020400068590000000000000000)) (v:=(49695820000019/76000000000000))
        · dsimp; linarith only [xl]
        · dsimp; linarith only [xl,xr,lo]
        · norm_num [rho,HorizonGateFrame.rho]
        · dsimp [rho,b,HorizonGateFrame.rho,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num [HorizonGateFrame.rho]) (by dsimp [HorizonGateFrame.b,HorizonSeamFrame.b]; linarith only [xl])) (by dsimp; linarith only [xl])) (mul_pos (by dsimp; linarith only [xl,xr,lo]) (by dsimp; linarith only [xl]))
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inl ⟨?_,?_⟩⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo,hi]
      · apply lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num [HorizonGateFrame.rho]) (by dsimp [HorizonGateFrame.b,HorizonSeamFrame.b]; linarith only [xl])) (by dsimp; linarith only [xl])) (mul_pos (by dsimp; linarith only [xl,xr,lo]) (by dsimp; linarith only [xl]))
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,Or.inr ?_⟩
      dsimp [Band]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · ext <;> simp [lift]

theorem total_mass (sep : Disjoint oldWitness newWitness) :
    ENNReal.ofReal areaFloor ≤ volume witness := by
  rw [witness,measure_union sep measurable_new,new_mass]
  refine le_trans ?_ (add_le_add_left HorizonSeamMass.old_mass _)
  norm_num [areaFloor,← ENNReal.ofReal_add]

#print axioms new_mem
#print axioms total_mass
end
end BufferedSeamMass
