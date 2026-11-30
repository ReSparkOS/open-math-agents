import SlantCutTile
import PlanarTileIntegerBound
import ShiftedCutConstant
import RefinedTileArea

/-! A finite positively trimmed polygon witness for the paired-slant construction. -/
namespace SlantCutArea
open Set MeasureTheory SlantCutGeometry SlantCutTile
open private Strip Strip.mk Strip.region Strip.area Strip.valid covered covered_measurable total inner_volume from RefinedTileArea
noncomputable section

def trim : ℝ := 1/1000000000
def finiteTile (p : Pt) : Prop := tile trim trim (scorePatch trim trim) p

private def strips : List Strip := [
  Strip.mk (1/2) (67/112) (-1) (67/112) (-1) (123/112),
  Strip.mk (67/112) (1) (0) (0) (-1) (123/112),
  Strip.mk (123126250203/204800000000) (3563/5120) (-1) (7687500007/7000000000) (9/1015) (11407/23200),
  Strip.mk (3563/5120) (1) (-1) (7687500007/7000000000) (-1) (191/160),
  Strip.mk (608203127/2000000000) (408368750009/1024000000000) (-2039/1015) (13598716527/9062500000) (-1) (191/160),
  Strip.mk (408368750009/1024000000000) (1/2) (-1) (7687500007/7000000000) (-1) (191/160),
  Strip.mk (3/4) (17599651339/23349044480) (-1) (2387500001/2000000000) (-72806319/364669375) (9042925893/14586775000),
  Strip.mk (17599651339/23349044480) (1) (-1) (2387500001/2000000000) (-1) (137/112),
  Strip.mk (3/4) (268494083/357892096) (-1) (137/112) (2146696917/184928555) (-243081397459/29588568800),
  Strip.mk (268494083/357892096) (1) (-1) (137/112) (-1) (679047/546100),
  Strip.mk (203254920141/270950727680) (268494083/357892096) (-64891481757/964044445) (605018040943/11865162400) (-1) (5587/4480),
  Strip.mk (268494083/357892096) (1) (-1) (679047/546100) (-1) (5587/4480),
  Strip.mk (3/4) (95/112) (-1) (5587/4480) (0) (1/2),
  Strip.mk (95/112) (1) (-1) (5587/4480) (-1) (151/112),
  Strip.mk (95/112) (2007/2240) (-1) (151/112) (0) (1/2),
  Strip.mk (2007/2240) (9237/10240) (-1) (151/112) (-1) (3127/2240),
  Strip.mk (9237/10240) (311099/327680) (-1) (151/112) (-2039/1015) (748999/324800),
  Strip.mk (1/4) (5925129099/23349044480) (-1) (2387500001/2000000000) (-72806319/364669375) (14880187013/14586775000),
  Strip.mk (5925129099/23349044480) (1/2) (-1) (2387500001/2000000000) (-1) (137/112),
  Strip.mk (1/4) (89548035/357892096) (-1) (137/112) (2146696917/184928555) (-56551359699/29588568800),
  Strip.mk (89548035/357892096) (1/2) (-1) (137/112) (-1) (679047/546100),
  Strip.mk (67779556301/270950727680) (89548035/357892096) (-64891481757/964044445) (2751039547299/154247111200) (-1) (5587/4480),
  Strip.mk (89548035/357892096) (1/2) (-1) (679047/546100) (-1) (5587/4480),
  Strip.mk (1/4) (39/112) (-1) (5587/4480) (0) (1),
  Strip.mk (39/112) (1/2) (-1) (5587/4480) (-1) (151/112),
  Strip.mk (39/112) (887/2240) (-1) (151/112) (0) (1),
  Strip.mk (887/2240) (4117/10240) (-1) (151/112) (-1) (3127/2240),
  Strip.mk (4117/10240) (147259/327680) (-1) (151/112) (-2039/1015) (585159/324800),
  Strip.mk (79/160) (598321963/1196682340) (-74356807/100000000) (1440004873/2000000000) (-1) (95/112),
  Strip.mk (39/80) (79/160) (-5905527/8000000) (1434695067/2000000000) (-1) (95/112),
  Strip.mk (77/160) (39/80) (-732642757/1000000000) (714642917/1000000000) (-1) (95/112),
  Strip.mk (19/40) (77/160) (-90864549/125000000) (1423774397/2000000000) (-1) (95/112),
  Strip.mk (15/32) (19/40) (-721004063/1000000000) (709078941/1000000000) (-1) (95/112),
  Strip.mk (37/80) (15/32) (-714897629/1000000000) (1412433307/2000000000) (-1) (95/112),
  Strip.mk (73/160) (37/80) (-708588501/1000000000) (1406597579/2000000000) (-1) (95/112),
  Strip.mk (9/20) (73/160) (-351033803/500000000) (21885117/31250000) (-1) (95/112),
  Strip.mk (147259/327680) (9/20) (-349200129/500000000) (279467311/400000000) (-1) (95/112),
  Strip.mk (71/160) (147259/327680) (-694995337/1000000000) (348571211/500000000) (-2039/1015) (422759/324800),
  Strip.mk (7/16) (71/160) (-43021977/62500000) (694195383/1000000000) (-2039/1015) (422759/324800),
  Strip.mk (69/160) (7/16) (-681135701/1000000000) (345519271/500000000) (-2039/1015) (422759/324800),
  Strip.mk (17/40) (69/160) (-673666219/1000000000) (687817463/1000000000) (-2039/1015) (422759/324800),
  Strip.mk (67/160) (17/40) (-20810349/31250000) (21391569/31250000) (-2039/1015) (422759/324800),
  Strip.mk (33/80) (67/160) (-41119863/62500000) (340587381/500000000) (-2039/1015) (422759/324800),
  Strip.mk (13/32) (33/80) (-5196901/8000000) (1355498059/2000000000) (-2039/1015) (422759/324800),
  Strip.mk (2/5) (4117/10240) (-25640051/40000000) (42140677/62500000) (-1) (2007/2240),
  Strip.mk (4117/10240) (13/32) (-25640051/40000000) (42140677/62500000) (-2039/1015) (422759/324800),
  Strip.mk (65339/163840) (2/5) (-635715347/1000000000) (1344259653/2000000000) (-1) (2007/2240),
  Strip.mk (63/160) (887/2240) (-205789701/200000000) (828962311/1000000000) (0) (1/2),
  Strip.mk (887/2240) (65339/163840) (-205789701/200000000) (828962311/1000000000) (-1) (2007/2240),
  Strip.mk (31/80) (63/160) (-1006646921/1000000000) (1640376241/2000000000) (0) (1/2),
  Strip.mk (61/160) (31/80) (-196214591/200000000) (101284839/125000000) (0) (1/2),
  Strip.mk (3/8) (61/160) (-238626871/250000000) (200037789/250000000) (0) (1/2),
  Strip.mk (59/160) (3/8) (-926898583/1000000000) (1579596751/2000000000) (0) (1/2),
  Strip.mk (29/80) (59/160) (-898190883/1000000000) (1558425997/2000000000) (0) (1/2),
  Strip.mk (57/160) (29/80) (-434162647/500000000) (1536774683/2000000000) (0) (1/2),
  Strip.mk (7/20) (57/160) (-837238699/1000000000) (151462679/200000000) (0) (1/2),
  Strip.mk (11/32) (7/20) (-804863621/1000000000) (745982807/1000000000) (0) (1/2),
  Strip.mk (27/80) (11/32) (-48195491/62500000) (1468773733/2000000000) (0) (1/2),
  Strip.mk (53/160) (27/80) (-91994259/125000000) (180629121/250000000) (0) (1/2),
  Strip.mk (13/40) (53/160) (-349629681/500000000) (11099409/15625000) (0) (1/2),
  Strip.mk (51/160) (13/40) (-660954759/1000000000) (697914043/1000000000) (0) (1/2),
  Strip.mk (5/16) (51/160) (-310472347/500000000) (685161749/1000000000) (0) (1/2),
  Strip.mk (49/160) (5/16) (-579126397/1000000000) (672094501/1000000000) (0) (1/2),
  Strip.mk (1557/5120) (49/160) (-549959151/1000000000) (1326264867/2000000000) (0) (1/2),
  Strip.mk (3/10) (1557/5120) (-135064941/500000000) (289019637/500000000) (0) (1/2),
  Strip.mk (47/160) (3/10) (-251377469/1000000000) (57242393/100000000) (0) (1/2),
  Strip.mk (327/1120) (47/160) (-236317543/1000000000) (1135966839/2000000000) (0) (1/2),
  Strip.mk (23/80) (327/1120) (74917/10000000) (993596803/2000000000) (0) (1/2),
  Strip.mk (9/32) (23/80) (7697353/1000000000) (993478743/2000000000) (0) (1/2),
  Strip.mk (11/40) (9/32) (7948167/1000000000) (993337673/2000000000) (0) (1/2),
  Strip.mk (43/160) (11/40) (8211443/1000000000) (248298221/500000000) (0) (1/2),
  Strip.mk (21/80) (43/160) (8488019/1000000000) (993044239/2000000000) (0) (1/2),
  Strip.mk (41/160) (21/80) (1097351/125000000) (99289159/200000000) (0) (1/2),
  Strip.mk (1/4) (41/160) (9084801/1000000000) (198546957/400000000) (0) (1/2)]

def witness : Set Pt := covered false strips

private theorem valid : ∀ t ∈ strips, Strip.valid t := by
  intro t ht
  simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨by norm_num,by rintro x ⟨h₁,h₂⟩; dsimp at *; linarith⟩

set_option maxHeartbeats 80000000 in
private theorem disjoint : strips.Pairwise (fun t u => Disjoint (Strip.region t false) (Strip.region u false)) := by
  simp (config := {maxSteps := 4000000}) [strips,List.pairwise_cons,forall_eq_or_imp]
  repeat' apply And.intro
  all_goals apply disjoint_left.mpr
            rintro p ⟨⟨h₁,h₂⟩,h₃,h₄⟩ ⟨⟨g₁,g₂⟩,g₃,g₄⟩
            dsimp at *; linarith

theorem measurable_witness : MeasurableSet witness := covered_measurable .. 

theorem volume_witness : volume witness = ENNReal.ofReal (17861847927463901029561156307448712867975723329817228437867/60292142505394371636713116003818109140992000000000000000000) := by
  rw [witness,inner_volume strips valid disjoint]
  norm_num [strips,total,Strip.area,← ENNReal.ofReal_add]

private theorem guard0 {w : Pt} (hn : 0<n w)
    (line : a w < (13217941907/23349044480)+(-364669375/291863056)*n w) : lowGuard w := by
  right; left
  have z : 0<107/560+2*n w := by linarith
  have p := mul_pos (sub_pos.mpr line) z
  nlinarith only [p,sq_nonneg (n w-(57/1000))]

private theorem guard1 {w : Pt} (hn : 0<n w) (hz : 173/560<107/560+2*n w)
    (line : a w < (11832165507/23316254720)+(-184928555/2331625472)*n w) : lowGuard w := by
  right; right; refine ⟨hz,?_⟩
  have z : 0<107/560+2*n w := by linarith
  have p := mul_pos (sub_pos.mpr line) z
  nlinarith only [p,sq_nonneg (n w-(19/200))]

private theorem guard2 {w : Pt} (hn : 0<n w) (hz : 173/560<107/560+2*n w)
    (line : a w < (19900686927/39954648320)+(964044445/63927437312)*n w) : lowGuard w := by
  right; right; refine ⟨hz,?_⟩
  have z : 0<107/560+2*n w := by linarith
  have p := mul_pos (sub_pos.mpr line) z
  nlinarith only [p,sq_nonneg (n w-(13/125))]

private theorem tangent0 {a n : ℝ} (ha : a<1/2) (line : (308936803/1000000000)+(-25643193/100000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(53423330578981/8547731000000000))]

private theorem tangent1 {a n : ℝ} (ha : a<1/2) (line : (9656381/31250000)+(-2094473/8000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(39271373538223/2094473000000000))]

private theorem tangent2 {a n : ℝ} (ha : a<1/2) (line : (309143077/1000000000)+(-267357243/1000000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(2784971378962831/89119081000000000))]

private theorem tangent3 {a n : ℝ} (ha : a<1/2) (line : (61871601/200000000)+(-34135451/125000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1493426011479201/34135451000000000))]

private theorem tangent4 {a n : ℝ} (ha : a<1/2) (line : (309653819/1000000000)+(-278995937/1000000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(15693521575089687/278995937000000000))]

private theorem tangent5 {a n : ℝ} (ha : a<1/2) (line : (155017839/500000000)+(-285102371/1000000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(19600788648383621/285102371000000000))]

private theorem tangent6 {a n : ℝ} (ha : a<1/2) (line : (155254539/500000000)+(-291411499/1000000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(23677184523442749/291411499000000000))]

private theorem tangent7 {a n : ℝ} (ha : a<1/2) (line : (155539941/500000000)+(-148966197/500000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(13965581235684947/148966197000000000))]

private theorem tangent8 {a n : ℝ} (ha : a<1/2) (line : (311436297/1000000000)+(-150799871/500000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(15170647523456121/150799871000000000))]

private theorem tangent9 {a n : ℝ} (ha : a<1/2) (line : (311789507/1000000000)+(-305004663/1000000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(32590113690160913/305004663000000000))]

private theorem tangent10 {a n : ℝ} (ha : a<1/2) (line : (156269567/500000000)+(-19478023/62500000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(2313015283540523/19478023000000000))]

private theorem tangent11 {a n : ℝ} (ha : a<1/2) (line : (313441383/1000000000)+(-318864299/1000000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(41850939550895549/318864299000000000))]

private theorem tangent12 {a n : ℝ} (ha : a<1/2) (line : (314468707/1000000000)+(-326333781/1000000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(5212275735478059/36259309000000000))]

private theorem tangent13 {a n : ℝ} (ha : a<1/2) (line : (4931707/15625000)+(-10439651/31250000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(815597747212013/5219825500000000))]

private theorem tangent14 {a n : ℝ} (ha : a<1/2) (line : (79232929/250000000)+(-21380137/62500000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(3607898165130137/21380137000000000))]

private theorem tangent15 {a n : ℝ} (ha : a<1/2) (line : (159192717/500000000)+(-2803099/8000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(508061696934349/2803099000000000))]

private theorem tangent16 {a n : ℝ} (ha : a<1/2) (line : (320000389/1000000000)+(-14359949/40000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(2782240136578699/14359949000000000))]

private theorem tangent17 {a n : ℝ} (ha : a<1/2) (line : (160522153/500000000)+(-364284653/1000000000)*a<n) :
    (1+trim)*(173/560)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(4311467333147259/21428509000000000))]

private theorem tangent18 {a n : ℝ} (ha : a<1/2) (line : (241476117/1000000000)+(5789701/200000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(29476533222674230241/142088181207000000000))]

private theorem tangent19 {a n : ℝ} (ha : a<1/2) (line : (6155733/25000000)+(6646921/1000000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(31789168115845459921/145321910887000000000))]

private theorem tangent20 {a n : ℝ} (ha : a<1/2) (line : (251984469/1000000000)+(-3785409/200000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(34463219023248997491/149030135957000000000))]

private theorem tangent21 {a n : ℝ} (ha : a<1/2) (line : (64573707/250000000)+(-11373129/250000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(9316254774744974259/38220532313000000000))]

private theorem tangent22 {a n : ℝ} (ha : a<1/2) (line : (33149771/125000000)+(-73101417/1000000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(40201888918963656431/156885419897000000000))]

private theorem tangent23 {a n : ℝ} (ha : a<1/2) (line : (136367557/500000000)+(-101809117/1000000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(14427219964557715977/53682678799000000000))]

private theorem tangent24 {a n : ℝ} (ha : a<1/2) (line : (280949389/1000000000)+(-65837353/500000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(23256358201148313543/82689273401000000000))]

private theorem tangent25 {a n : ℝ} (ha : a<1/2) (line : (289888091/1000000000)+(-162761301/1000000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(2935531934031909683/9993300181000000000))]

private theorem tangent26 {a n : ℝ} (ha : a<1/2) (line : (299601993/1000000000)+(-195136379/1000000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(53465274946588413421/174580489387000000000))]

private theorem tangent27 {a n : ℝ} (ha : a<1/2) (line : (310145877/1000000000)+(-14304509/62500000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(446927781424984907/1402126369625000000))]

private theorem tangent28 {a n : ℝ} (ha : a<1/2) (line : (20098681/62500000)+(-33005741/125000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(7642449868175564597/23071546749000000000))]

private theorem tangent29 {a n : ℝ} (ha : a<1/2) (line : (33396499/100000000)+(-150370319/500000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(32637877792257156113/94946553471000000000))]

private theorem tangent30 {a n : ℝ} (ha : a<1/2) (line : (347373327/1000000000)+(-339045241/1000000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(69628091609963010911/195447274377000000000))]

private theorem tangent31 {a n : ℝ} (ha : a<1/2) (line : (90469701/250000000)+(-189527653/500000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(37105235322599032043/100624366901000000000))]

private theorem tangent32 {a n : ℝ} (ha : a<1/2) (line : (75512521/200000000)+(-420873603/1000000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(79037847581289060901/207312386867000000000))]

private theorem tangent33 {a n : ℝ} (ha : a<1/2) (line : (97201429/250000000)+(-450040849/1000000000)*a<n) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(82426868657963624071/211541637537000000000))]

private theorem tangent34 {a n : ℝ} (ha : a<1/2) (line : (249224333/500000000)+(-364935059/500000000)*a<n) :
    (1+trim)*(453/1120)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(144477219868841309/364935059000000000))]

private theorem tangent35 {a n : ℝ} (ha : a<1/2) (line : (505970391/1000000000)+(-748622531/1000000000)*a<n) :
    (1+trim)*(453/1120)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(304127903605653781/748622531000000000))]

private theorem tangent36 {a n : ℝ} (ha : a<1/2) (line : (32009331/62500000)+(-763682457/1000000000)*a<n) :
    (1+trim)*(453/1120)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(105460910986592069/254560819000000000))]

private theorem tangent37 {a n : ℝ} (ha : a<1/2) (line : (613588503/1000000000)+(-10074917/10000000)*a<n) :
    (1+trim)*(49/80-a/2)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(6301055775139649/14983398000000000))]

private theorem tangent38 {a n : ℝ} (ha : a<1/2) (line : (9588689/15625000)+(-1007697353/1000000000)*a<n) :
    (1+trim)*(49/80-a/2)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1327793407297691/3078940800000000))]

private theorem tangent39 {a n : ℝ} (ha : a<1/2) (line : (7672323/12500000)+(-1007948167/1000000000)*a<n) :
    (1+trim)*(49/80-a/2)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(7053998702615083/15896332000000000))]

private theorem tangent40 {a n : ℝ} (ha : a<1/2) (line : (613904327/1000000000)+(-1008211443/1000000000)*a<n) :
    (1+trim)*(49/80-a/2)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1498588391878327/3284576800000000))]

private theorem tangent41 {a n : ℝ} (ha : a<1/2) (line : (307016129/500000000)+(-1008488019/1000000000)*a<n) :
    (1+trim)*(49/80-a/2)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1136788258563541/2425148000000000))]

private theorem tangent42 {a n : ℝ} (ha : a<1/2) (line : (307085199/500000000)+(-126097351/125000000)*a<n) :
    (1+trim)*(49/80-a/2)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1689920509292773/3511522800000000))]

private theorem tangent43 {a n : ℝ} (ha : a<1/2) (line : (307159793/500000000)+(-1009084801/1000000000)*a<n) :
    (1+trim)*(49/80-a/2)*(779/1280+trim-a)<n*(779/1280+trim-a/2) := by
  have den : 0<779/1280+trim-a/2 := by dsimp [trim]; linarith
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(8971241401763351/18169600000000000))]

private theorem compare {a : ℝ} (ha : a<1/2) :
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a) ≤
    (1+trim)*(173/560)*(779/1280+trim-a) ↔ a≤16581/81920 := by
  have p : 0<1+trim := by norm_num [trim]
  have q : 0<779/1280+trim-a := by dsimp [trim]; linarith
  rw [mul_le_mul_iff_left₀ q,mul_le_mul_iff_right₀ p]
  constructor <;> intro h <;> linarith

private theorem compareRev {a : ℝ} (ha : a<1/2) :
    (1+trim)*(173/560)*(779/1280+trim-a) ≤
    (1+trim)*(173/560+(a/2-16581/163840)/(1015/1024))*(779/1280+trim-a) ↔ 16581/81920≤a := by
  have p : 0<1+trim := by norm_num [trim]
  have q : 0<779/1280+trim-a := by dsimp [trim]; linarith
  rw [mul_le_mul_iff_left₀ q,mul_le_mul_iff_right₀ p]
  constructor <;> intro h <;> linarith

set_option maxHeartbeats 40000000 in
theorem witness_subset : witness ⊆ {p : Pt | finiteTile p} := by
  intro p h
  change finiteTile p
  simp only [witness,strips,covered,mem_union,notMem_empty,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen,SlantCutOld.tau]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen,SlantCutOld.tau]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen,SlantCutOld.tau]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen,SlantCutOld.tau]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen,SlantCutOld.tau]) <;>
      repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [trim,unitOpen,RefinedRowGeometry.unitOpen,SlantCutOld.tau]) <;>
      repeat' first | apply And.intro | linarith
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · apply guard0 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · apply guard0 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · apply guard1 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · apply guard1 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · apply guard2 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · apply guard2 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · apply guard0 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · apply guard0 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · apply guard1 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · apply guard1 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · apply guard2 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · apply guard2 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent0 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent1 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent2 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent3 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent4 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent5 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent6 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent7 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent8 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent9 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent10 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent11 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent12 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent13 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent14 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent15 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent16 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent16 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent17 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨ht,((compare ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent18 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent18 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent19 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent20 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent21 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent22 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent23 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent24 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent25 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent26 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent27 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent28 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent29 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent30 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent31 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent32 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent33 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inr ⟨((compareRev ha).2 (by dsimp [a,RefinedRowGeometry.a]; linarith)).trans_lt ht,ht⟩)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent34 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inl ht)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent35 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inl ht)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent36 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inr (Or.inl ht)
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent37 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inl ht
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent38 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inl ht
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent39 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inl ht
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent40 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inl ht
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent41 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inl ht
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent42 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inl ht
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · have ha : a (2*p.1-0,2*p.2-0)<1/2 := by dsimp [a,RefinedRowGeometry.a]; linarith
      have ht := tangent43 (n:=n (2*p.1-0,2*p.2-0)) ha (by dsimp [a,RefinedRowGeometry.a,n]; linarith)
      exact Or.inl ht
    · ext <;> simp [lift,RefinedRowGeometry.lift]

def area : ℝ := 17861847927463901029561156307448712867975723329817228437867/60292142505394371636713116003818109140992000000000000000000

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
    (by norm_num [trim])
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
end SlantCutArea
