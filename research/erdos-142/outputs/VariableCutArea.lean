import VariableCutTile
import PlanarTileIntegerBound
import ShiftedCutConstant
import RefinedTileArea

/-! A finite positively trimmed polygon witness for the variable-cut construction. -/
namespace VariableCutArea
open Set MeasureTheory VariableCutGeometry VariableCutTile
open private Strip Strip.mk Strip.region Strip.area Strip.valid covered covered_measurable total inner_volume from RefinedTileArea
noncomputable section

def trim : ℝ := 1/100000000
def finiteTile (p : Pt) : Prop := tile trim trim (scorePatch trim trim) p

private def strips : List Strip := [
  Strip.mk (1/2) (67/112) (-1) (67/112) (-1) (123/112),
  Strip.mk (67/112) (1) (0) (0) (-1) (123/112),
  Strip.mk (418750007/700000000) (111/160) (-1) (768750007/700000000) (0) (1/2),
  Strip.mk (111/160) (1) (-1) (768750007/700000000) (-1) (191/160),
  Strip.mk (30625001/100000000) (45/112) (-2) (150000001/100000000) (-1) (191/160),
  Strip.mk (45/112) (1/2) (-1) (768750007/700000000) (-1) (191/160),
  Strip.mk (3/4) (421221/560000) (-1) (238750001/200000000) (-1/5) (62147/100000),
  Strip.mk (421221/560000) (1) (-1) (238750001/200000000) (-1) (137/112),
  Strip.mk (3/4) (95/112) (-1) (137/112) (0) (1/2),
  Strip.mk (95/112) (1) (-1) (137/112) (-1) (151/112),
  Strip.mk (95/112) (2007/2240) (-1) (151/112) (0) (1/2),
  Strip.mk (2007/2240) (289/320) (-1) (151/112) (-1) (3127/2240),
  Strip.mk (289/320) (213/224) (-1) (151/112) (-2) (515/224),
  Strip.mk (1/4) (141221/560000) (-1) (238750001/200000000) (-1/5) (102147/100000),
  Strip.mk (141221/560000) (1/2) (-1) (238750001/200000000) (-1) (137/112),
  Strip.mk (1/4) (39/112) (-1) (137/112) (0) (1),
  Strip.mk (39/112) (1/2) (-1) (137/112) (-1) (151/112),
  Strip.mk (39/112) (887/2240) (-1) (151/112) (0) (1),
  Strip.mk (887/2240) (129/320) (-1) (151/112) (-1) (3127/2240),
  Strip.mk (129/320) (101/224) (-1) (151/112) (-2) (403/224),
  Strip.mk (63/128) (22349384/44700999) (-18614143/25000000) (4503147/6250000) (-1) (95/112),
  Strip.mk (31/64) (63/128) (-18446981/25000000) (143442537/200000000) (-1) (95/112),
  Strip.mk (61/128) (31/64) (-73092673/100000000) (17846131/25000000) (-1) (95/112),
  Strip.mk (15/32) (61/128) (-7236939/10000000) (71039853/100000000) (-1) (95/112),
  Strip.mk (59/128) (15/32) (-71616547/100000000) (35343489/50000000) (-1) (95/112),
  Strip.mk (29/64) (59/128) (-70832511/100000000) (70325607/100000000) (-1) (95/112),
  Strip.mk (101/224) (29/64) (-8788901/12500000) (140177341/200000000) (-1) (95/112),
  Strip.mk (57/128) (101/224) (-34948013/50000000) (34950909/50000000) (-2) (291/224),
  Strip.mk (7/16) (57/128) (-13832749/20000000) (27830459/40000000) (-2) (291/224),
  Strip.mk (55/128) (7/16) (-68275137/100000000) (34593703/50000000) (-2) (291/224),
  Strip.mk (27/64) (55/128) (-67347559/100000000) (137577727/200000000) (-2) (291/224),
  Strip.mk (53/128) (27/64) (-8297337/12500000) (8547519/12500000) (-2) (291/224),
  Strip.mk (13/32) (53/128) (-65366063/100000000) (8495111/12500000) (-2) (291/224),
  Strip.mk (45/112) (129/320) (-64537979/100000000) (67623801/100000000) (-1) (2007/2240),
  Strip.mk (129/320) (13/32) (-64537979/100000000) (67623801/100000000) (-2) (291/224),
  Strip.mk (51/128) (45/112) (-5202863/5000000) (6680181/8000000) (-1) (2007/2240),
  Strip.mk (25/64) (887/2240) (-50966879/50000000) (33063433/40000000) (0) (1/2),
  Strip.mk (887/2240) (51/128) (-50966879/50000000) (33063433/40000000) (-1) (2007/2240),
  Strip.mk (49/128) (25/64) (-790723/800000) (162900647/200000000) (0) (1/2),
  Strip.mk (3/8) (49/128) (-23899571/25000000) (160418621/200000000) (0) (1/2),
  Strip.mk (47/128) (3/8) (-92197799/100000000) (15786847/20000000) (0) (1/2),
  Strip.mk (23/64) (47/128) (-8862843/10000000) (155247441/200000000) (0) (1/2),
  Strip.mk (45/128) (23/64) (-84878807/100000000) (76276321/100000000) (0) (1/2),
  Strip.mk (11/32) (45/128) (-10117073/12500000) (74890513/100000000) (0) (1/2),
  Strip.mk (43/128) (11/32) (-76788343/100000000) (36732347/50000000) (0) (1/2),
  Strip.mk (21/64) (43/128) (-4526217/6250000) (2879887/4000000) (0) (1/2),
  Strip.mk (41/128) (21/64) (-33907023/50000000) (70486179/100000000) (0) (1/2),
  Strip.mk (5/16) (41/128) (-62954671/100000000) (8616229/12500000) (0) (1/2),
  Strip.mk (49/160) (5/16) (-2333937/4000000) (134977429/200000000) (0) (1/2),
  Strip.mk (39/128) (49/160) (-14548171/50000000) (7315883/12500000) (0) (1/2),
  Strip.mk (19/64) (39/128) (-1373941/5000000) (29018387/50000000) (0) (1/2),
  Strip.mk (14398449/49314494) (19/64) (-24657247/100000000) (114398449/200000000) (0) (1/2)]

def witness : Set Pt := covered false strips

private theorem valid : ∀ t ∈ strips, Strip.valid t := by
  intro t ht
  simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨by norm_num,by rintro x ⟨h₁,h₂⟩; dsimp at *; linarith⟩

set_option maxHeartbeats 80000000 in
private theorem disjoint : strips.Pairwise (fun t u => Disjoint (Strip.region t false) (Strip.region u false)) := by
  simp (config := {maxSteps := 4000000}) [strips,List.pairwise_cons,forall_eq_or_imp]
  repeat' apply And.intro
  all_goals apply disjoint_left.mpr
            rintro p ⟨⟨h₁,h₂⟩,h₃,h₄⟩ ⟨⟨g₁,g₂⟩,g₃,g₄⟩
            dsimp at *; linarith

theorem measurable_witness : MeasurableSet witness := covered_measurable .. 

theorem volume_witness : volume witness = ENNReal.ofReal (731406180719663307115605995189047/2468936004617046720000000000000000) := by
  rw [witness,inner_volume strips valid disjoint]
  norm_num [strips,total,Strip.area,← ENNReal.ofReal_add]

private theorem easyGuard {w : Pt} (hn : 0<n w) (ha : a w<1/2)
    (hg : 33/560<n w ∨ a w<5693/10000-5*(n w)/4) : lowGuard w := by
  rcases hg with hi|lo
  · right; right
    constructor
    · linarith
    · have z : 0<107/560+2*n w := by linarith
      have p := mul_pos (sub_pos.mpr ha) z
      nlinarith only [p,sq_nonneg (n w-57/560)]
  · right; left
    have z : 0<107/560+2*n w := by linarith
    have p := mul_pos (sub_pos.mpr lo) z
    nlinarith only [p,sq_nonneg (n w-80433/1400000)]

private theorem makeStrip {w : Pt} (hw : unitOpen w) (hn : trim<n w)
    (hN : n w<453/1120) (ha : a w<1/2)
    (roof : n w<173/560 ∨ n w<173/560+a w-11/112)
    (guard : 33/560<n w ∨ a w<5693/10000-5*(n w)/4) : strip trim w :=
  ⟨hw,hn,hN,ha,roof,easyGuard (lt_trans (by norm_num [trim]) hn) ha guard⟩

private theorem tangent0 {a n : ℝ} (ha : a<1/2) (line : (7723533/25000000)+(-6385857/25000000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(34922729388499/4470099900000000))]

private theorem tangent1 {a n : ℝ} (ha : a<1/2) (line : (30904613/100000000)+(-6553019/25000000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(107510525558633/4587113300000000))]

private theorem tangent2 {a n : ℝ} (ha : a<1/2) (line : (247411/800000)+(-26907327/100000000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(735747673351289/18835128900000000))]

private theorem tangent3 {a n : ℝ} (ha : a<1/2) (line : (7740079/25000000)+(-2763061/10000000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(105773461466427/1934142700000000))]

private theorem tangent4 {a n : ℝ} (ha : a<1/2) (line : (31007409/100000000)+(-28383453/100000000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1396998606184171/19868417100000000))]

private theorem tangent5 {a n : ℝ} (ha : a<1/2) (line : (31068703/100000000)+(-29167489/100000000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1754606946672423/20417242300000000))]

private theorem tangent6 {a n : ℝ} (ha : a<1/2) (line : (31116133/100000000)+(-3711099/12500000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(83113171315481/865923100000000))]

private theorem tangent7 {a n : ℝ} (ha : a<1/2) (line : (3115761/10000000)+(-15051987/50000000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1093621173488909/10536390900000000))]

private theorem tangent8 {a n : ℝ} (ha : a<1/2) (line : (624771/2000000)+(-6167251/20000000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(505907366170757/4317075700000000))]

private theorem tangent9 {a n : ℝ} (ha : a<1/2) (line : (1253987/4000000)+(-31724863/100000000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(2949421267074041/22207404100000000))]

private theorem tangent10 {a n : ℝ} (ha : a<1/2) (line : (3935021/12500000)+(-32652441/100000000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(376976987896343/2539634300000000))]

private theorem tangent11 {a n : ℝ} (ha : a<1/2) (line : (3953951/12500000)+(-4202663/12500000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(482649613637391/2941864100000000))]

private theorem tangent12 {a n : ℝ} (ha : a<1/2) (line : (31805713/100000000)+(-34633937/100000000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(4356300064937559/24243755900000000))]

private theorem tangent13 {a n : ℝ} (ha : a<1/2) (line : (31959623/100000000)+(-35462021/100000000)*a<n) :
    (1+trim)*(173/560)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(4765209585734147/24823414700000000))]

private theorem tangent14 {a n : ℝ} (ha : a<1/2) (line : (4839453/20000000)+(202863/5000000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(26833985826948367/134319837400000000))]

private theorem tangent15 {a n : ℝ} (ha : a<1/2) (line : (24633407/100000000)+(966879/50000000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(5792037644335479/27458548040000000))]

private theorem tangent16 {a n : ℝ} (ha : a<1/2) (line : (395473/1562500)+(-9277/800000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(32086569687484757/141623476400000000))]

private theorem tangent17 {a n : ℝ} (ha : a<1/2) (line : (26070337/100000000)+(-1100429/25000000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(35398708265374031/146162403800000000))]

private theorem tangent18 {a n : ℝ} (ha : a<1/2) (line : (26920671/100000000)+(-7802201/100000000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(38909858000480821/150923082800000000))]

private theorem tangent19 {a n : ℝ} (ha : a<1/2) (line : (27869011/100000000)+(-1137157/10000000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(42634429967951987/155920199400000000))]

private theorem tangent20 {a n : ℝ} (ha : a<1/2) (line : (5784767/20000000)+(-15121193/100000000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(46588108542946709/161169671600000000))]

private theorem tangent21 {a n : ℝ} (ha : a<1/2) (line : (15047221/50000000)+(-2382927/12500000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(50787989720637831/166688783800000000))]

private theorem tangent22 {a n : ℝ} (ha : a<1/2) (line : (6278209/20000000)+(-23211657/100000000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(11050545707242641/34499264240000000))]

private theorem tangent23 {a n : ℝ} (ha : a<1/2) (line : (16412439/50000000)+(-1723783/6250000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(60002718579877399/178612740600000000))]

private theorem tangent24 {a n : ℝ} (ha : a<1/2) (line : (4301039/12500000)+(-16092977/50000000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(65060275239353363/185060337000000000))]

private theorem tangent25 {a n : ℝ} (ha : a<1/2) (line : (36154993/100000000)+(-37045329/100000000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(70449866069884613/191863462000000000))]

private theorem tangent26 {a n : ℝ} (ha : a<1/2) (line : (9469751/25000000)+(-1666063/4000000)*a<n) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(25202176593124019/66104068800000000))]

private theorem tangent27 {a n : ℝ} (ha : a<1/2) (line : (24603893/50000000)+(-35451829/50000000)*a<n) :
    (1+trim)*(453/1120)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(9655084340350303/24816280300000000))]

private theorem tangent28 {a n : ℝ} (ha : a<1/2) (line : (6230591/12500000)+(-3626059/5000000)*a<n) :
    (1+trim)*(453/1120)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1011330547476163/2538241300000000))]

private theorem tangent29 {a n : ℝ} (ha : a<1/2) (line : (25495601/50000000)+(-75342753/100000000)*a<n) :
    (1+trim)*(453/1120)*(49/80+trim-a)<n*(49/80+trim-a/2) := by
  have den : 0<49/80+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(21837626293024271/52739927100000000))]

private theorem compare {a : ℝ} (ha : a<1/2) :
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a) ≤
    (1+trim)*(173/560)*(49/80+trim-a) ↔ a≤11/56 := by
  have p : 0<1+trim := by norm_num [trim]
  have q : 0<49/80+trim-a := by dsimp [trim]; linarith
  rw [mul_le_mul_iff_left₀ q,mul_le_mul_iff_right₀ p]
  constructor <;> intro h <;> linarith

private theorem compareRev {a : ℝ} (ha : a<1/2) :
    (1+trim)*(173/560)*(49/80+trim-a) ≤
    (1+trim)*(173/560-11/112+a/2)*(49/80+trim-a) ↔ 11/56≤a := by
  have p : 0<1+trim := by norm_num [trim]
  have q : 0<49/80+trim-a := by dsimp [trim]; linarith
  rw [mul_le_mul_iff_left₀ q,mul_le_mul_iff_right₀ p]
  constructor <;> intro h <;> linarith

set_option maxHeartbeats 30000000 in
theorem witness_subset : witness ⊆ {p : Pt | finiteTile p} := by
  intro p h
  change finiteTile p
  simp only [witness,strips,covered,mem_union,notMem_empty,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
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
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent0 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent1 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent2 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent3 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent4 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent5 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent6 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent7 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent8 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent9 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent10 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent11 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent12 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent13 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent13 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent14 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent15 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent15 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent16 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent17 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent18 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent19 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent20 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent21 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent22 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent23 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent24 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent25 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent26 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent27 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inl ht
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent28 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inl ht
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · apply makeStrip
      all_goals dsimp [unitOpen,RefinedRowGeometry.unitOpen,n,a,RefinedRowGeometry.a,trim]
      · repeat' first | apply And.intro | linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent29 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inl ht
    · ext <;> simp [lift,RefinedRowGeometry.lift]

def area : ℝ := 731406180719663307115605995189047/2468936004617046720000000000000000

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
    (by norm_num [trim]) (by norm_num [trim]) (by norm_num [trim])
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
end VariableCutArea
