import OptimizedCornerTile
import PlanarTileIntegerBound
import ShiftedCutConstant
import RefinedTileArea

/-! A finite positively trimmed polygon witness for the optimized-corner construction. -/
namespace OptimizedCornerArea
open Set MeasureTheory OptimizedCornerGeometry OptimizedCornerTile
open private Strip Strip.mk Strip.region Strip.area Strip.valid covered covered_measurable total inner_volume from RefinedTileArea
noncomputable section

def trim : ℝ := 1/100000000
def finiteTile (p : Pt) : Prop := tile trim trim (scorePatch trim trim) p

private def strips : List Strip := [
  Strip.mk (1/2) (125/192) (-1) (125/192) (-1) (221/192),
  Strip.mk (125/192) (1) (0) (0) (-1) (221/192),
  Strip.mk (195312503/300000000) (739/960) (-1) (345312503/300000000) (0) (1/2),
  Strip.mk (739/960) (1) (-1) (345312503/300000000) (-1) (1219/960),
  Strip.mk (50000001/200000000) (259/960) (-2) (150000001/100000000) (0) (1),
  Strip.mk (259/960) (67/192) (-2) (150000001/100000000) (-1) (1219/960),
  Strip.mk (67/192) (1/2) (-1) (345312503/300000000) (-1) (1219/960),
  Strip.mk (149/192) (173/192) (-1) (245/192) (0) (1/2),
  Strip.mk (173/192) (1) (-1) (245/192) (-1) (269/192),
  Strip.mk (117096824368423/152100000000000) (755018359/973440000) (-1) (761875003/600000000) (-639173/1399673) (4576546547/5374744320),
  Strip.mk (755018359/973440000) (1) (-1) (761875003/600000000) (-1) (611/480),
  Strip.mk (500660617/645504000) (2520099161/3227520000) (-1) (611/480) (-559173/1399673) (1446099513/1791581440),
  Strip.mk (2520099161/3227520000) (1) (-1) (611/480) (-1) (245/192),
  Strip.mk (53/192) (77/192) (-1) (245/192) (0) (1),
  Strip.mk (77/192) (1/2) (-1) (245/192) (-1) (269/192),
  Strip.mk (41046824368423/152100000000000) (268298359/973440000) (-1) (761875003/600000000) (-639173/1399673) (163154231/145263360),
  Strip.mk (268298359/973440000) (1/2) (-1) (761875003/600000000) (-1) (611/480),
  Strip.mk (177908617/645504000) (906339161/3227520000) (-1) (611/480) (-559173/1399673) (53622149/48421120),
  Strip.mk (906339161/3227520000) (1/2) (-1) (611/480) (-1) (245/192),
  Strip.mk (1517/3072) (7223104/14446809) (-35553191/50000000) (56743469/75000000) (-1) (173/192),
  Strip.mk (749/1536) (1517/3072) (-70308717/100000000) (22579223/30000000) (-1) (173/192),
  Strip.mk (493/1024) (749/1536) (-34738779/50000000) (449152777/600000000) (-1) (173/192),
  Strip.mk (365/768) (493/1024) (-13722201/20000000) (4466497/6000000) (-1) (173/192),
  Strip.mk (1441/3072) (365/768) (-33853509/50000000) (222036023/300000000) (-1) (173/192),
  Strip.mk (237/512) (1441/3072) (-66763409/100000000) (110354107/150000000) (-1) (173/192),
  Strip.mk (1403/3072) (237/512) (-65777829/100000000) (438679267/600000000) (-1) (173/192),
  Strip.mk (173/384) (1403/3072) (-64747751/100000000) (435856753/600000000) (-1) (173/192),
  Strip.mk (455/1024) (173/384) (-63670457/100000000) (216472421/300000000) (-1) (173/192),
  Strip.mk (673/1536) (455/1024) (-31271507/50000000) (429939223/600000000) (-1) (173/192),
  Strip.mk (1327/3072) (673/1536) (-30681131/50000000) (213417653/300000000) (-1) (173/192),
  Strip.mk (109/256) (1327/3072) (-30062393/50000000) (423628201/600000000) (-1) (173/192),
  Strip.mk (1289/3072) (109/256) (-29413447/50000000) (84062537/120000000) (-1) (173/192),
  Strip.mk (635/1536) (1289/3072) (-57464587/100000000) (16675327/24000000) (-1) (173/192),
  Strip.mk (417/1024) (635/1536) (-56033533/100000000) (41333371/60000000) (-1) (173/192),
  Strip.mk (77/192) (417/1024) (-2181161/4000000) (409657891/600000000) (-1) (173/192),
  Strip.mk (1213/3072) (77/192) (-1058919/2000000) (405848869/600000000) (0) (1/2),
  Strip.mk (199/512) (1213/3072) (-2563937/5000000) (80379857/120000000) (0) (1/2),
  Strip.mk (1175/3072) (199/512) (-24760663/50000000) (99450307/150000000) (0) (1/2),
  Strip.mk (289/768) (1175/3072) (-47667081/100000000) (39354619/60000000) (0) (1/2),
  Strip.mk (379/1024) (289/768) (-45708759/100000000) (3113/4800) (0) (1/2),
  Strip.mk (559/1536) (379/1024) (-43638423/100000000) (192263879/300000000) (0) (1/2),
  Strip.mk (1099/3072) (559/1536) (-41447363/100000000) (4746797/7500000) (0) (1/2),
  Strip.mk (45/128) (1099/3072) (-39126009/100000000) (374761429/600000000) (0) (1/2),
  Strip.mk (1061/3072) (45/128) (-36663821/100000000) (92392051/150000000) (0) (1/2),
  Strip.mk (521/1536) (1061/3072) (-34049171/100000000) (364150447/600000000) (0) (1/2),
  Strip.mk (341/1024) (521/1536) (-3908651/12500000) (8962333/15000000) (0) (1/2),
  Strip.mk (251/768) (341/1024) (-442339/1562500) (22036291/37500000) (0) (1/2),
  Strip.mk (985/3072) (251/768) (-25154833/100000000) (346394797/600000000) (0) (1/2),
  Strip.mk (161/512) (985/3072) (-136169/625000) (339916429/600000000) (0) (1/2),
  Strip.mk (947/3072) (161/512) (-4546679/25000000) (333124381/600000000) (0) (1/2),
  Strip.mk (213077/704850) (947/3072) (-286639/2000000) (162997697/300000000) (0) (1/2)]

def witness : Set Pt := covered false strips

private theorem valid : ∀ t ∈ strips, Strip.valid t := by
  intro t ht
  simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨by norm_num,by rintro x ⟨h₁,h₂⟩; dsimp at *; linarith⟩

set_option maxHeartbeats 80000000 in
private theorem disjoint : strips.Pairwise (fun t u => Disjoint (Strip.region t false) (Strip.region u false)) := by
  simp (config := {maxSteps := 4000000}) [strips,List.pairwise_cons,forall_eq_or_imp]
  repeat' apply And.intro
  all_goals apply disjoint_left.mpr
            rintro p ⟨⟨h₁,h₂⟩,h₃,h₄⟩ ⟨⟨g₁,g₂⟩,g₃,g₄⟩
            dsimp at *; linarith

theorem measurable_witness : MeasurableSet witness := covered_measurable .. 

theorem volume_witness : volume witness = ENNReal.ofReal (109060340218101369990355473501035693/370513931025438720000000000000000000) := by
  rw [witness,inner_volume strips valid disjoint]
  norm_num [strips,total,Strip.area,← ENNReal.ofReal_add]

private def above (a n : ℝ) : Prop :=
  (13125601/50000000)-(14446809/50000000)*a<n ∨ (26261103/100000000)-(29691283/100000000)*a<n ∨ (26281701/100000000)-(15261221/50000000)*a<n ∨ (5262779/20000000)-(6277799/20000000)*a<n ∨ (3294833/12500000)-(16146491/50000000)*a<n ∨ (26417067/100000000)-(33236591/100000000)*a<n ∨ (1324513/5000000)-(34222171/100000000)*a<n ∨ (53159/200000)-(35252249/100000000)*a<n ∨ (26686157/100000000)-(36329543/100000000)*a<n ∨ (26811727/100000000)-(18728493/50000000)*a<n ∨ (336973/1250000)-(19318869/50000000)*a<n ∨ (27126281/100000000)-(19937607/50000000)*a<n ∨ (27319001/100000000)-(20586553/50000000)*a<n ∨ (13769069/50000000)-(42535413/100000000)*a<n ∨ (27786037/100000000)-(43966467/100000000)*a<n ∨ (3508159/12500000)-(1818839/4000000)*a<n ∨ (28378673/100000000)-(941081/2000000)*a<n ∨ (5745871/20000000)-(2436063/5000000)*a<n ∨ (116483/400000)-(25239337/50000000)*a<n ∨ (29556649/100000000)-(52332919/100000000)*a<n ∨ (30041241/100000000)-(54291241/100000000)*a<n ∨ (30579163/100000000)-(56361577/100000000)*a<n ∨ (31175557/100000000)-(58552637/100000000)*a<n ∨ (15918067/50000000)-(60873991/100000000)*a<n ∨ (32567247/100000000)-(63336179/100000000)*a<n ∨ (16687989/50000000)-(65950829/100000000)*a<n ∨ (4283779/12500000)-(8591349/12500000)*a<n ∨ (4407357/12500000)-(1120161/1562500)*a<n ∨ (18175883/50000000)-(74845167/100000000)*a<n ∨ (37560103/100000000)-(488831/625000)*a<n ∨ (38896411/100000000)-(20453321/25000000)*a<n ∨ (630857/1562500)-(1713361/2000000)*a<n

private theorem score_of_above {a n : ℝ} (ha : a<221/480) (h : above a n) :
    (1+trim)*(21/80)*(221/480+trim-a)<n*(221/480+trim-a/2) := by
  have den : 0<221/480+trim-a/2 := by dsimp [trim]; linarith
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(8935215696809/1444680900000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(165273924698849/8907384900000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(141583732033663/4578366300000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(81537839958397/1883339700000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(269633878439473/4843947300000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(678364202834773/9970977300000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(825476393291513/10266651300000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(981141920131747/10575674700000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(1145941707113629/10898862900000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(220084212478493/1872849300000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(250918933068869/1931886900000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(94539229145869/664586900000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(954942730509659/6175965900000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(710308223160413/4253541300000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(788591285841467/4396646700000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(104618771181517/545651700000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(57622833373243/282324300000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(17577929749521/81202100000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(1732739709468011/7571801100000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(3786981865123757/15699875700000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(4130163897248723/16287372300000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(4496817363459731/16908473100000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(444446966593901/1596890100000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(5308640210746973/18262197300000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(5758396885633537/19000853700000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(6240855074727487/19785248700000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(281623982185099/859134900000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(152417745340019/448064400000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(879528193073389/2494838900000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(15289608403373/41899800000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(2314980417297463/6135996300000000))]
  · have prod := mul_pos (sub_pos.mpr h) den
    dsimp [trim] at prod ⊢
    nlinarith only [prod,sq_nonneg (a-(200282535690083/514008300000000))]

private theorem corner0 {m b : ℝ} (hm : 0<m) (h : (639173/760500)*m+(73667/486720000)<b) :
    (73667/160000)*m<(19/80+2*m)*(m+b) := by
  have prod := mul_pos (sub_pos.mpr h) (show 0<19/80+2*m by linarith)
  nlinarith only [prod,sq_nonneg (m-(1/320))]

private theorem corner1 {m b : ℝ} (hm : 0<m) (h : (559173/840500)*m+(663003/537920000)<b) :
    (73667/160000)*m<(19/80+2*m)*(m+b) := by
  have prod := mul_pos (sub_pos.mpr h) (show 0<19/80+2*m by linarith)
  nlinarith only [prod,sq_nonneg (m-(3/320))]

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
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen]) <;>
      repeat' first | apply And.intro | linarith
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,Or.inr (corner0 ?_ ?_)⟩ <;> dsimp [n,b,trim,unitOpen,RefinedRowGeometry.unitOpen] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,Or.inr (corner0 ?_ ?_)⟩ <;> dsimp [n,b,trim,unitOpen,RefinedRowGeometry.unitOpen] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,Or.inr (corner1 ?_ ?_)⟩ <;> dsimp [n,b,trim,unitOpen,RefinedRowGeometry.unitOpen] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,Or.inr (corner1 ?_ ?_)⟩ <;> dsimp [n,b,trim,unitOpen,RefinedRowGeometry.unitOpen] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · dsimp [strip,n,b,unitOpen,RefinedRowGeometry.unitOpen,trim]
      refine ⟨?_,?_,?_,Or.inl ?_⟩ <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,Or.inr (corner0 ?_ ?_)⟩ <;> dsimp [n,b,trim,unitOpen,RefinedRowGeometry.unitOpen] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,Or.inr (corner0 ?_ ?_)⟩ <;> dsimp [n,b,trim,unitOpen,RefinedRowGeometry.unitOpen] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,Or.inr (corner1 ?_ ?_)⟩ <;> dsimp [n,b,trim,unitOpen,RefinedRowGeometry.unitOpen] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,Or.inr (corner1 ?_ ?_)⟩ <;> dsimp [n,b,trim,unitOpen,RefinedRowGeometry.unitOpen] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; linarith
  · apply from_zero
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; linarith

def area : ℝ := 109060340218101369990355473501035693/370513931025438720000000000000000000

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
