import ThreeSupportWindow
import ThreeSupportTile

/-! Every rational trapezoid lies inside the positive-trim three-support tile. -/
namespace ThreeSupportInner
open RationalTrapezoidMass ThreeSupportGeometry
noncomputable section
def trim : ℝ := 1/1000000000
abbrev roof := ThreeSupportTile.roof
abbrev patch := ThreeSupportTile.scorePatch trim trim
abbrev finiteTile := ThreeSupportTile.tile trim trim patch

private theorem guard0 {w : Pt} (hn : 0<n w) 
    (line0 : a w<(76602021123/135184905674)+(-1915453125/1485548414)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; left
  have p := mul_pos (sub_pos.mpr line0) z
  nlinarith only [p,sq_nonneg (n w-(1838/34125))]

private theorem guard1 {w : Pt} (hn : 0<n w) (hz : 167/546<53/273+2*n w)
    (line0 : a w<(160242838493026982841/307695728008023222868)+(-193880613249959241/845317934087975887)*n w) (line1 : a w<(123066502587470852769/236618543097569420788)+(-144290277475106001/650050942575740167)*n w) (line2 : a w<(6646301917352335701/12785963635611394228)+(-7656915875989125/35126273724207127)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; right; refine ⟨hz,?_⟩
  have g0 : n w*(771/1274-((1532016631/14691403734)+(47963977/49970761)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line0) z
    nlinarith only [p,sq_nonneg (n w-(83/1000))]
  have g1 : n w*(771/1274-((388181893/3765904898)+(37535697/38427601)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line1) z
    nlinarith only [p,sq_nonneg (n w-(83/1000))]
  have g2 : n w*(771/1274-((62759695/610485414)+(2045125/2076481)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line2) z
    nlinarith only [p,sq_nonneg (n w-(83/1000))]
  simp only [left,min_def]; split_ifs <;> assumption

private theorem guard2 {w : Pt} (hn : 0<n w) (hz : 167/546<53/273+2*n w)
    (line0 : a w<(171908858836309790889/335643212598456753172)+(-120185182025610489/922096737907848223)*n w) (line1 : a w<(132005258332131990801/258110206728524092852)+(-86617633342166529/709093974528912343)*n w) (line2 : a w<(7128561967741853829/13947291171724522612)+(-4514633308747125/38316733988254183)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; right; refine ⟨hz,?_⟩
  have g0 : n w*(771/1274-((1532016631/14691403734)+(47963977/49970761)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line0) z
    nlinarith only [p,sq_nonneg (n w-(91/1000))]
  have g1 : n w*(771/1274-((388181893/3765904898)+(37535697/38427601)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line1) z
    nlinarith only [p,sq_nonneg (n w-(91/1000))]
  have g2 : n w*(771/1274-((62759695/610485414)+(2045125/2076481)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line2) z
    nlinarith only [p,sq_nonneg (n w-(91/1000))]
  simp only [left,min_def]; split_ifs <;> assumption

private theorem guard3 {w : Pt} (hn : 0<n w) (hz : 167/546<53/273+2*n w)
    (line0 : a w<(45580954396243853169/90273413259344290612)+(-13268567470389519/248003882580616183)*n w) (line1 : a w<(34995888319732503321/69420409779994983892)+(-8524477180996359/190715411483502703)*n w) (line2 : a w<(1889739966168324909/3751214183793928852)+(-413276634595875/10305533471961343)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; right; refine ⟨hz,?_⟩
  have g0 : n w*(771/1274-((1532016631/14691403734)+(47963977/49970761)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line0) z
    nlinarith only [p,sq_nonneg (n w-(49/500))]
  have g1 : n w*(771/1274-((388181893/3765904898)+(37535697/38427601)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line1) z
    nlinarith only [p,sq_nonneg (n w-(49/500))]
  have g2 : n w*(771/1274-((62759695/610485414)+(2045125/2076481)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line2) z
    nlinarith only [p,sq_nonneg (n w-(49/500))]
  simp only [left,min_def]; split_ifs <;> assumption

private theorem guard4 {w : Pt} (hn : 0<n w) (hz : 167/546<53/273+2*n w)
    (line0 : a w<(189881468661618379521/379841905592200923508)+(-3636527022807921/1043521718659892647)*n w) (line1 : a w<(145771983195339758889/292099077522088683028)+(4591129432920519/802469993192551327)*n w) (line2 : a w<(7871198564104685181/15783920120127827668)+(454858025605875/43362417912439087)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; right; refine ⟨hz,?_⟩
  have g0 : n w*(771/1274-((1532016631/14691403734)+(47963977/49970761)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line0) z
    nlinarith only [p,sq_nonneg (n w-(103/1000))]
  have g1 : n w*(771/1274-((388181893/3765904898)+(37535697/38427601)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line1) z
    nlinarith only [p,sq_nonneg (n w-(103/1000))]
  have g2 : n w*(771/1274-((62759695/610485414)+(2045125/2076481)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line2) z
    nlinarith only [p,sq_nonneg (n w-(103/1000))]
  simp only [left,min_def]; split_ifs <;> assumption

private theorem roof0 {a : ℝ} (lo : 0≤a) (hi : a≤62759695/305242707) :
    roof (a/2)≤(167/546)+(0)*a := by
  unfold roof ThreeSupportTile.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [ThreeSupportTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

private theorem roof1 {a : ℝ} (lo : 62759695/305242707≤a) (hi : a≤7227985/26532961) :
    roof (a/2)≤(157487509/781646775)+(2076481/4090250)*a := by
  unfold roof ThreeSupportTile.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [ThreeSupportTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

private theorem roof2 {a : ℝ} (lo : 7227985/26532961≤a) (hi : a≤57498373/166817560) :
    roof (a/2)≤(4790022661/23910238989)+(38427601/75071394)*a := by
  unfold roof ThreeSupportTile.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [ThreeSupportTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

private theorem roof3 {a : ℝ} (lo : 57498373/166817560≤a) (hi : a≤12570283890/31831374757) :
    roof (a/2)≤(18076836455/91659160047)+(49970761/95927954)*a := by
  unfold roof ThreeSupportTile.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [ThreeSupportTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

private theorem roof4 {a : ℝ} (lo : 12570283890/31831374757≤a) (hi : a≤116/273) :
    roof (a/2)≤(110/273)+(0)*a := by
  unfold roof ThreeSupportTile.roof
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)

private theorem roof5 {a : ℝ} (lo : 116/273≤a) (hi : a≤1) :
    roof (a/2)≤(8/13)+(-1/2)*a := by
  unfold roof ThreeSupportTile.roof
  exact (min_le_left _ _).trans (by linarith)

private theorem score0 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (305880421/1000000000)+(-256765521/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(4718067208178910631/490678910631000000000))]

private theorem score1 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (153021561/500000000)+(-265191963/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(14618708202781841293/506781841293000000000))]

private theorem score2 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (153192067/500000000)+(-137020059/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(12588718221595332749/261845332749000000000))]

private theorem score3 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (306921331/1000000000)+(-141669303/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(18222214783230038033/270730038033000000000))]

private theorem score4 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (307674429/1000000000)+(-293118511/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(6924924979521353503/80021353503000000000))]

private theorem score5 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (308313511/1000000000)+(-149993483/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(28514242964137546013/286637546013000000000))]

private theorem score6 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (308862307/1000000000)+(-305248327/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(63637624512829552897/583329552897000000000))]

private theorem score7 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (154958859/500000000)+(-15713043/50000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(3753453207752625173/30027625173000000000))]

private theorem score8 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (310714351/1000000000)+(-64075589/200000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(16580931160148450579/122448450579000000000))]

private theorem score9 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (311529061/1000000000)+(-163093657/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(45200823232671978527/311671978527000000000))]

private theorem score10 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (31327863/100000000)+(-337538049/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(105200484694035211639/645035211639000000000))]

private theorem score11 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (314333949/1000000000)+(-21488913/62500000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(7092308405877812743/41065312743000000000))]

private theorem score12 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (157763529/500000000)+(-350535869/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(122380836502874045659/669874045659000000000))]

private theorem score13 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (317125301/1000000000)+(-359000143/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(133696890586549273273/686049273273000000000))]

private theorem score14 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤62759695/305242707) (line : (63613279/200000000)+(-363747991/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(140086992124622410801/695122410801000000000))]

private theorem score15 {a n : ℝ} (ha : a<1/2)
    (lo : 62759695/305242707≤a) (hi : a≤7227985/26532961) (line : (236850377/1000000000)+(31272897/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1604309354965617540618583441/7691866799086738632000000000))]

private theorem score16 {a n : ℝ} (ha : a<1/2)
    (lo : 62759695/305242707≤a) (hi : a≤7227985/26532961) (line : (238272293/1000000000)+(12255559/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1641852279717643643104710691/7744720026572865882000000000))]

private theorem score17 {a n : ℝ} (ha : a<1/2)
    (lo : 62759695/305242707≤a) (hi : a≤7227985/26532961) (line : (242471103/1000000000)+(5146353/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1749864794638402079213539441/7896084087681694632000000000))]

private theorem score18 {a n : ℝ} (ha : a<1/2)
    (lo : 62759695/305242707≤a) (hi : a≤7227985/26532961) (line : (1257973/5000000)+(-8583561/250000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(281754221352744913202112313/1172097557268991626000000000))]

private theorem score19 {a n : ℝ} (ha : a<1/2)
    (lo : 62759695/305242707≤a) (hi : a≤7227985/26532961) (line : (262321913/1000000000)+(-38613489/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(2217103076922919689435114691/8539952572903269882000000000))]

private theorem score20 {a n : ℝ} (ha : a<1/2)
    (lo : 62759695/305242707≤a) (hi : a≤7227985/26532961) (line : (269277239/1000000000)+(-1616383/15625000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(2368323783764155464301643191/8744912347769798382000000000))]

private theorem score21 {a n : ℝ} (ha : a<1/2)
    (lo : 7227985/26532961≤a) (hi : a≤57498373/166817560) (line : (274899243/1000000000)+(-12380813/100000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(809984818476343806112670683/2888280404058901306000000000))]

private theorem score22 {a n : ℝ} (ha : a<1/2)
    (lo : 7227985/26532961≤a) (hi : a≤57498373/166817560) (line : (35982873/125000000)+(-84306163/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(178908548778590779845060407/600209323634306531600000000))]

private theorem score23 {a n : ℝ} (ha : a<1/2)
    (lo : 7227985/26532961≤a) (hi : a≤57498373/166817560) (line : (303839197/1000000000)+(-11025887/50000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(993707950030733561442458503/3131685655388689126000000000))]

private theorem score24 {a n : ℝ} (ha : a<1/2)
    (lo : 7227985/26532961≤a) (hi : a≤57498373/166817560) (line : (40151227/125000000)+(-273695673/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1096566172437799058070987949/3265527454017218572000000000))]

private theorem score25 {a n : ℝ} (ha : a<1/2)
    (lo : 57498373/166817560≤a) (hi : a≤12570283890/31831374757) (line : (526757/1600000)+(-297284593/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof3 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(84794782008176848599582636013/245485960911576760284000000000))]

private theorem score26 {a n : ℝ} (ha : a<1/2)
    (lo : 57498373/166817560≤a) (hi : a≤12570283890/31831374757) (line : (17033427/50000000)+(-329927599/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof3 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(89465296383195359933320998577/251470021934315122848000000000))]

private theorem score27 {a n : ℝ} (ha : a<1/2)
    (lo : 57498373/166817560≤a) (hi : a≤12570283890/31831374757) (line : (72803671/200000000)+(-49226653/125000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof3 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(14099005061169391759496606761/37597346769638624514000000000))]

private theorem score28 {a n : ℝ} (ha : a<1/2)
    (lo : 57498373/166817560≤a) (hi : a≤12570283890/31831374757) (line : (383946027/1000000000)+(-445919179/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof3 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(106300259132224198992969807097/272733403524963931368000000000))]

private theorem score29 {a n : ℝ} (ha : a<1/2)
    (lo : 12570283890/31831374757≤a) (hi : a≤116/273) (line : (7822589/15625000)+(-74151063/100000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof4 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1154946952591891457/2891891457000000000))]

private theorem score30 {a n : ℝ} (ha : a<1/2)
    (lo : 12570283890/31831374757≤a) (hi : a≤116/273) (line : (511396281/1000000000)+(-38397933/50000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof4 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(139811828913149539/338149539000000000))]

private theorem score31 {a n : ℝ} (ha : a<1/2)
    (lo : 12570283890/31831374757≤a) (hi : a≤116/273) (line : (16252111/31250000)+(-788665573/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof4 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(639016281847639910003/1507139910003000000000))]

private theorem score32 {a n : ℝ} (ha : a<1/2)
    (lo : 116/273≤a) (hi : a≤1) (line : (618564439/1000000000)+(-1020470241/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof5 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1615443278225583771/3725583680000000000))]

private theorem score33 {a n : ℝ} (ha : a<1/2)
    (lo : 116/273≤a) (hi : a≤1) (line : (619007571/1000000000)+(-510735411/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof5 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(12361825983853826591/27353825954000000000))]

private theorem score34 {a n : ℝ} (ha : a<1/2)
    (lo : 116/273≤a) (hi : a≤1) (line : (309765011/500000000)+(-511301249/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof5 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(2713429893659116363/5759116235600000000))]

private theorem score35 {a n : ℝ} (ha : a<1/2)
    (lo : 116/273≤a) (hi : a≤1) (line : (620118429/1000000000)+(-1023826061/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof5 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(4961777267284800359/10118133480000000000))]

set_option maxHeartbeats 50000000 in
theorem witness_subset : ThreeSupportWindow.witness ⊆ {p : Pt | finiteTile p} := by
  intro p hp
  change finiteTile p
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [ThreeSupportWindow.cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
  · left; refine ⟨?_,?_,Or.inl ?_⟩
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · have t := ThreeSupportOld.tau₃ (p.1+p.2)
      dsimp [trim]; repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · have t := ThreeSupportOld.tau₃ (p.1+p.2)
      dsimp [trim]; repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · have t := ThreeSupportOld.tau₂ (p.1+p.2)
      dsimp [trim]; repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · have t := ThreeSupportOld.tau₂ (p.1+p.2)
      dsimp [trim]; repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · have t := ThreeSupportOld.tau₁ (p.1+p.2)
      dsimp [trim]; repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · have t := ThreeSupportOld.tau₁ (p.1+p.2)
      dsimp [trim]; repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩
    · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
    · linarith
    · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard0 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard0 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard1 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard2 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard2 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard3 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard3 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard4 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard4 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; right; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; right; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; right; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard0 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard0 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard1 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard2 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard2 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard3 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard3 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard4 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · apply guard4 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; right; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; right; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; right; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · left; dsimp [n]; linarith
    · apply score0 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · left; dsimp [n]; linarith
    · apply score1 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · left; dsimp [n]; linarith
    · apply score2 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · left; dsimp [n]; linarith
    · apply score3 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · left; dsimp [n]; linarith
    · apply score4 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · left; dsimp [n]; linarith
      · left; dsimp [n]; linarith
    · apply score5 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; right; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score6 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; right; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score7 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; right; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score8 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score9 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; right; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score10 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score11 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score12 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score13 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score14 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score15 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score16 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score17 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score18 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score19 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score20 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score21 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score22 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score23 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score24 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score25 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score26 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score27 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score28 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score29 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score30 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score31 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score32 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score33 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score34 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; simp only [left,min_lt_iff]; left; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score35 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]

#print axioms witness_subset
end
end ThreeSupportInner
