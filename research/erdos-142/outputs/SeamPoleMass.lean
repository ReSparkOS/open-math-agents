import SeamPoleGeometry
import HorizonSeamMass
namespace SeamPoleMass
open Set MeasureTheory RefinedRowGeometry SeamPoleFamily
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
abbrev oldWitness := HorizonSeamMass.oldWitness
def poles : List Pole := [
  (43/200,333628655821900019/2166021660000000000),
  (192744179999981/912000000000000,333633200516445477/2393258659620172729),
  (94704179999981/456000000000000,1668193270749500133/13329715295821900019),
  (62024179999981/304000000000000,1000935959105700095/8997671975821900019),
  (45684179999981/228000000000000,667307303283800076/6831650315821900019),
  (35880179999981/182400000000000,2335650548953300323/27660186599109500095),
  (29344179999981/152000000000000,333678647461900057/4665628655821900019),
  (172729259999867/912000000000000,1668493220589500361/28327357270753300133),
  (21174179999981/114000000000000,333728639101900095/7165235651643800038),
  (55352539999943/304000000000000,333778630741900133/9664842647465700057),
  (16272179999981/91200000000000,333878614021900209/14664056639109500095),
  (159385979999791/912000000000000,334178563861900437/29661698614040900209),
  (13004179999981/76000000000000,2/100001)]
theorem all_valid : ∀ p∈poles, Valid p := by decide +kernel
theorem ordered : poles.Pairwise (fun p q => q.1≤p.1) := by decide +kernel
def score := build poles all_valid ordered
def cells : List RationalTrapezoidMass.Cell := [
  .mk (1/4) (382489248563/1000000000000) (0) (1/200000000) (13/50) (-17766666667/500000000000),
  .mk (95622312141/250000000000) (41444618171/100000000000) (0) (1/200000000) (-2) (828892368421/1000000000000),
  .mk (3/4) (882489248563/1000000000000) (0) (100000001/200000000) (13/50) (167233333333/500000000000),
  .mk (220622312141/250000000000) (91444618171/100000000000) (0) (100000001/200000000) (-2) (2328892368421/1000000000000),
  .mk (138647700299/500000000000) (57/200) (-1) (406929435647/500000000000) (13/50) (232233333333/500000000000),
  .mk (57/200) (359990023/1250000000) (-1) (406929435647/500000000000) (13/50) (232233333333/500000000000),
  .mk (287992018401/1000000000000) (11535490297/40000000000) (-264709745909/500000000000) (678335440923/1000000000000) (13/50) (232233333333/500000000000),
  .mk (144193628713/500000000000) (36082212171/125000000000) (-264709745909/500000000000) (678335440923/1000000000000) (13/50) (232233333333/500000000000),
  .mk (288657697369/1000000000000) (145249532689/500000000000) (-34432713427/62500000000) (684635268433/1000000000000) (13/50) (232233333333/500000000000),
  .mk (290499065379/1000000000000) (18269712171/62500000000) (-34432713427/62500000000) (684635268433/1000000000000) (13/50) (232233333333/500000000000),
  .mk (292315394737/1000000000000) (292651549047/1000000000000) (-571742799693/1000000000000) (690801714209/1000000000000) (13/50) (232233333333/500000000000),
  .mk (36581443631/125000000000) (59194618421/200000000000) (-571742799693/1000000000000) (690801714209/1000000000000) (13/50) (232233333333/500000000000),
  .mk (147986546053/500000000000) (299630789473/1000000000000) (-591908285453/1000000000000) (348419836447/500000000000) (13/50) (232233333333/500000000000),
  .mk (149815394737/500000000000) (151644243421/500000000000) (-611448766073/1000000000000) (87844225317/125000000000) (13/50) (232233333333/500000000000),
  .mk (303288486843/1000000000000) (30694618421/100000000000) (-315195755109/500000000000) (88568567339/125000000000) (13/50) (232233333333/500000000000),
  .mk (306946184211/1000000000000) (310603881579/1000000000000) (-324381135733/500000000000) (714228107657/1000000000000) (13/50) (232233333333/500000000000),
  .mk (15530194079/50000000000) (313858866293/1000000000000) (-2603849179/3906250000) (719796538467/1000000000000) (13/50) (232233333333/500000000000),
  .mk (156929433147/500000000000) (314261578947/1000000000000) (-2603849179/3906250000) (719796538467/1000000000000) (13/50) (232233333333/500000000000),
  .mk (78565394737/250000000000) (63583855263/200000000000) (-683883885317/1000000000000) (362628837231/500000000000) (13/50) (232233333333/500000000000),
  .mk (79479819079/250000000000) (80394243421/250000000000) (-700679544353/1000000000000) (182653795943/250000000000) (13/50) (232233333333/500000000000),
  .mk (64315394737/200000000000) (81308667763/250000000000) (-716992999509/1000000000000) (183968142301/250000000000) (13/50) (232233333333/500000000000),
  .mk (325234671053/1000000000000) (328892368421/1000000000000) (-7328438033/10000000000) (741033177457/1000000000000) (13/50) (232233333333/500000000000),
  .mk (164446184211/500000000000) (382489248563/1000000000000) (0) (100000001/200000000) (13/50) (232233333333/500000000000),
  .mk (95622312141/250000000000) (41444618171/100000000000) (0) (100000001/200000000) (-2) (1328892368421/1000000000000)]

def newWitness : Set Pt := RationalTrapezoidMass.window cells
def witness : Set Pt := oldWitness ∪ newWitness
def areaFloor : ℝ := 29894431539/100000000000
theorem measurable_new : MeasurableSet newWitness := RationalTrapezoidMass.measurable_window _

theorem new_mass : volume newWitness = ENNReal.ofReal (9912468402131435015953679215900063/500000000000000000000000000000000000 : ℝ) := by
  have hv : cells.all (fun c => decide c.valid) = true := by decide +kernel
  have sep : cells.Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have h : RationalTrapezoidMass.mass cells = 9912468402131435015953679215900063/500000000000000000000000000000000000 := by decide +kernel
  rw [newWitness,RationalTrapezoidMass.volume_window _ (fun v h => of_decide_eq_true
    (List.all_eq_true.mp hv v h)) sep,h]
  norm_num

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
  rcases hcell with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((43/200),(333628655821900019/2166021660000000000)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-195484580825961697017/463989500000000000000)) (k:=(5503250389952571089911/18559580000000000000000)) (v:=(107/200))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((192744179999981/912000000000000),(333633200516445477/2393258659620172729)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-29166878271577272130178179666293863/55092188184068563218522000162450000)) (k:=(17920598760260216175427244647173174165063254729939/50244075623870529655292064148154400000000000000000)) (v:=(523175820000019/912000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((192744179999981/912000000000000),(333633200516445477/2393258659620172729)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-29166878271577272130178179666293863/55092188184068563218522000162450000)) (k:=(17920598760260216175427244647173174165063254729939/50244075623870529655292064148154400000000000000000)) (v:=(523175820000019/912000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((192744179999981/912000000000000),(333633200516445477/2393258659620172729)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-29166878271577272130178179666293863/55092188184068563218522000162450000)) (k:=(17920598760260216175427244647173174165063254729939/50244075623870529655292064148154400000000000000000)) (v:=(523175820000019/912000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((94704179999981/456000000000000),(1668193270749500133/13329715295821900019)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-31128119264314711375678271627297473/56501717709261518308842000884450000)) (k:=(3171391784101325063600950280315976946195762916221/8588261091807750782943984134436400000000000000000)) (v:=(176615820000019/304000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((94704179999981/456000000000000),(1668193270749500133/13329715295821900019)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-31128119264314711375678271627297473/56501717709261518308842000884450000)) (k:=(3171391784101325063600950280315976946195762916221/8588261091807750782943984134436400000000000000000)) (v:=(176615820000019/304000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((62024179999981/304000000000000),(1000935959105700095/8997671975821900019)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-4731502587832955369025096725587313/8275578792367216602431143169150000)) (k:=(960028728747973985784019902342213953795893896733/2515775952879633847139067523421600000000000000000)) (v:=(107303820000019/182400000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((62024179999981/304000000000000),(1000935959105700095/8997671975821900019)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-4731502587832955369025096725587313/8275578792367216602431143169150000)) (k:=(960028728747973985784019902342213953795893896733/2515775952879633847139067523421600000000000000000)) (v:=(107303820000019/182400000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((45684179999981/228000000000000),(667307303283800076/6831650315821900019)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-3194915893011381886606399638339547/5397653608726868813004545823750000)) (k:=(484487401055006153545555065474878669802971352199/1230665022789726089365036447815000000000000000000)) (v:=(543190740000133/912000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((35880179999981/182400000000000),(2335650548953300323/27660186599109500095)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-37198789389198250884162428455168951/60837132157536640486938006516050000)) (k:=(7499655607202648722075581969623320083558460752677/18494488175891138708029153980879200000000000000000)) (v:=(183287460000057/304000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((29344179999981/152000000000000),(333678647461900057/4665628655821900019)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-39284661813049837977651774379412993/62317878931193766848682009548450000)) (k:=(3950875986355337425522069410826997102732933646639/9472317597541452560999665451364400000000000000000)) (v:=(556534020000209/912000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((172729259999867/912000000000000),(1668493220589500361/28327357270753300133)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-41401692094679962033138433794467143/63816430016966936028282013158450000)) (k:=(24936402024854050537722463981020321817147300126781/58200584175473845657793196000506400000000000000000)) (v:=(563205660000247/912000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((21174179999981/114000000000000),(333728639101900095/7165235651643800038)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-43549880234088623050622406700331401/65332785414856148025738017346050000)) (k:=(272838481569120507718728311342651782308066445453/620661461441133406244511164787475000000000000000)) (v:=(37991820000019/60800000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((21174179999981/114000000000000),(333728639101900095/7165235651643800038)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-43549880234088623050622406700331401/65332785414856148025738017346050000)) (k:=(272838481569120507718728311342651782308066445453/620661461441133406244511164787475000000000000000)) (v:=(37991820000019/60800000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((55352539999943/304000000000000),(333778630741900133/9664842647465700057)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-45729226231275821030103693097005767/66866945124861402841050022111250000)) (k:=(9157873874779374594653269206811441239442913184857/20327551317957866463679206721820000000000000000000)) (v:=(576548940000323/912000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((16272179999981/91200000000000),(333878614021900209/14664056639109500095)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-6848532869463079424511756140641463/9774129878140385782031146779150000)) (k:=(2055705235344518591972083043392083779718591733189/4457003224432015916606202931292400000000000000000)) (v:=(30695820000019/48000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((159385979999791/912000000000000),(334178563861900437/29661698614040900209)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-50181391798985827875058206362784823/69988677481220040925242033374450000)) (k:=(10037112776984174290982337427302903981139638219443/21276557954290892441273578145832800000000000000000)) (v:=(196630740000133/304000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · right; refine ⟨((13004179999981/76000000000000),(2/100001)),by decide +kernel,?_,?_⟩
        · apply tangent (m:=(-52454211369508636740531433231889513/71576250127573424194122039872450000)) (k:=(2622342151798954680081198839628544504087877708353/5439795009695580238753275030306200000000000000000)) (v:=(596563860000437/912000000000000))
          · norm_num; linarith only [xl]
          · dsimp; linarith only [xl,xr,lo]
          · norm_num [rho]
          · norm_num [rho,b,HorizonGateFrame.b,HorizonSeamFrame.b]; ring
        · norm_num [den,eps]; linarith only [xl,xr,lo]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · left; dsimp [b,HorizonGateFrame.b,HorizonSeamFrame.b]; linarith only [xl]
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_⟩
    · dsimp [Base,HorizonGateFrame.Base,HorizonSeamFrame.Base,HorizonSeamFrame.b,HorizonSeamFrame.c,HorizonSeamFrame.t]; (repeat' constructor) <;> linarith only [xl,xr,lo,hi]
    · right; right; refine ⟨rfl,rfl,?_,?_⟩
      · dsimp [HorizonGateFrame.s]; linarith only [xl,xr,lo]
      · left; dsimp [b,HorizonGateFrame.b,HorizonSeamFrame.b]; linarith only [xl]
    · ext <;> simp [lift]

theorem total_mass (sep : Disjoint oldWitness newWitness) :
    ENNReal.ofReal areaFloor ≤ volume witness := by
  rw [witness,measure_union sep measurable_new,new_mass]
  refine le_trans ?_ (add_le_add_left HorizonSeamMass.old_mass _)
  norm_num [areaFloor,← ENNReal.ofReal_add]
#print axioms new_mem
#print axioms total_mass
end
end SeamPoleMass
