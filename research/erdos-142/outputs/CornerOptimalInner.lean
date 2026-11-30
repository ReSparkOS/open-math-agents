import CornerOptimalWindow
import CornerOptimalTile

/-! Every rational trapezoid lies inside the positive-trim lower-corner tile. -/
namespace CornerOptimalInner
open RationalTrapezoidMass CornerOptimalGeometry
noncomputable section
def trim : ℝ := 1/1000000000
abbrev roof := CornerOptimalTile.roof
abbrev patch := CornerOptimalTile.scorePatch trim trim
abbrev finiteTile := CornerOptimalTile.tile trim trim patch

private theorem guard0 {w : Pt} (hn : 0<n w) 
    (line0 : a w<(76602021123/135184905674)+(-1915453125/1485548414)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; left
  have p := mul_pos (sub_pos.mpr line0) z
  nlinarith only [p,sq_nonneg (n w-(1838/34125))]

private theorem guard1 {w : Pt} (hn : 0<n w) (hz : 167/546<53/273+2*n w)
    (line0 : a w<(81526666837139108199315/157540212740107890108416)+(-14913232231156813299/54100347781630456768)*n w) (line1 : a w<(3128767434797209195840208790531/6053892436631982698038056790016)+(-557715137653791130443924579/2078946578513730322128453568)*n w) (line2 : a w<(168970906906705725300707091795/327129258490791971760213764096)+(-29689123604057984548765875/112338344261947792500073408)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; right; refine ⟨hz,?_⟩
  have g0 : n w*(771/1274-((551719262645/7521998711808)+(47963977/49970761)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line0) z
    nlinarith only [p,sq_nonneg (n w-(83/1000))]
  have g1 : n w*(771/1274-((6951286932465174167/96350788406623937536)+(37535697/38427601)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line1) z
    nlinarith only [p,sq_nonneg (n w-(83/1000))]
  have g2 : n w*(771/1274-((1122567068397412853/15619287407093787648)+(2045125/2076481)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line2) z
    nlinarith only [p,sq_nonneg (n w-(83/1000))]
  simp only [left,ThreeSupportGeometry.left,CornerOptimalGeometry.u,min_def]; split_ifs <;> linarith only [g0,g1,g2]

private theorem guard2 {w : Pt} (hn : 0<n w) (hz : 167/546<53/273+2*n w)
    (line0 : a w<(87395068914964550401635/171849324850409857624064)+(-10196724632798493171/59014191226102286272)*n w) (line1 : a w<(3353446225346929632539081170899/6603757287470934695244339390464)+(-373270599016660213146120291/2267773793774359442048193472)*n w) (line2 : a w<(181092343971935014785884523555/356841857914703911569074038784)+(-19639699529682534234397875/122541846811368101500368832)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; right; refine ⟨hz,?_⟩
  have g0 : n w*(771/1274-((551719262645/7521998711808)+(47963977/49970761)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line0) z
    nlinarith only [p,sq_nonneg (n w-(91/1000))]
  have g1 : n w*(771/1274-((6951286932465174167/96350788406623937536)+(37535697/38427601)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line1) z
    nlinarith only [p,sq_nonneg (n w-(91/1000))]
  have g2 : n w*(771/1274-((1122567068397412853/15619287407093787648)+(2045125/2076481)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line2) z
    nlinarith only [p,sq_nonneg (n w-(91/1000))]
  simp only [left,ThreeSupportGeometry.left,CornerOptimalGeometry.u,min_def]; split_ifs <;> linarith only [g0,g1,g2]

private theorem guard3 {w : Pt} (hn : 0<n w) (hz : 167/546<53/273+2*n w)
    (line0 : a w<(23157028096722550667835/46219987588784276793344)+(-5901626255579138739/63488993940637742848)*n w) (line1 : a w<(888437710591278372147340526379/1776123241286754263688182687744)+(-205305760189079819352726819/2439729727042244867703547648)*n w) (line2 : a w<(47974413178480390804089628155/95974926048346363860119742464)+(-10488168628118208604405875/131833689626849400906757888)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; right; refine ⟨hz,?_⟩
  have g0 : n w*(771/1274-((551719262645/7521998711808)+(47963977/49970761)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line0) z
    nlinarith only [p,sq_nonneg (n w-(49/500))]
  have g1 : n w*(771/1274-((6951286932465174167/96350788406623937536)+(37535697/38427601)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line1) z
    nlinarith only [p,sq_nonneg (n w-(49/500))]
  have g2 : n w*(771/1274-((1122567068397412853/15619287407093787648)+(2045125/2076481)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line2) z
    nlinarith only [p,sq_nonneg (n w-(49/500))]
  simp only [left,ThreeSupportGeometry.left,CornerOptimalGeometry.u,min_def]; split_ifs <;> linarith only [g0,g1,g2]

private theorem guard4 {w : Pt} (hn : 0<n w) (hz : 167/546<53/273+2*n w)
    (line0 : a w<(96422110097596177345515/194479055663206872836096)+(-2737610712619128819/66785389994233129408)*n w) (line1 : a w<(3698945954685061085161715688411/7473363553882504089803235485696)+(-81573236729327628838694499/2566402319327782997871990208)*n w) (line2 : a w<(199729473992432480741522068395/403832063982591470513569458176)+(-3746626649008943665885875/138678593400615202786253248)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; right; refine ⟨hz,?_⟩
  have g0 : n w*(771/1274-((551719262645/7521998711808)+(47963977/49970761)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line0) z
    nlinarith only [p,sq_nonneg (n w-(103/1000))]
  have g1 : n w*(771/1274-((6951286932465174167/96350788406623937536)+(37535697/38427601)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line1) z
    nlinarith only [p,sq_nonneg (n w-(103/1000))]
  have g2 : n w*(771/1274-((1122567068397412853/15619287407093787648)+(2045125/2076481)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line2) z
    nlinarith only [p,sq_nonneg (n w-(103/1000))]
  simp only [left,ThreeSupportGeometry.left,CornerOptimalGeometry.u,min_def]; split_ifs <;> linarith only [g0,g1,g2]

private theorem roof0 {a : ℝ} (lo : 0≤a) (hi : a≤1122567068397412853/7809643703546893824) :
    roof (a/2)≤(167/546)+(0)*a := by
  unfold roof CornerOptimalTile.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [CornerOptimalTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

private theorem roof1 {a : ℝ} (lo : 1122567068397412853/7809643703546893824≤a) (hi : a≤142931541476836919/678846593409700352) :
    roof (a/2)≤(46574066486695968911/199984559001322368000)+(2076481/4090250)*a := by
  unfold roof CornerOptimalTile.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [CornerOptimalTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

private theorem roof2 {a : ℝ} (lo : 142931541476836919/678846593409700352≤a) (hi : a≤150882108479074597/533504026967242240) :
    roof (a/2)≤(283850401372366811221/1223488346083533444096)+(38427601/75071394)*a := by
  unfold roof CornerOptimalTile.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [CornerOptimalTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

private theorem roof3 {a : ℝ} (lo : 150882108479074597/533504026967242240≤a) (hi : a≤5427734591163/16297663875584) :
    roof (a/2)≤(21535432811471/93858979888128)+(49970761/95927954)*a := by
  unfold roof CornerOptimalTile.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [CornerOptimalTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

private theorem roof4 {a : ℝ} (lo : 5427734591163/16297663875584≤a) (hi : a≤116/273) :
    roof (a/2)≤(110/273)+(0)*a := by
  unfold roof CornerOptimalTile.roof
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)

private theorem roof5 {a : ℝ} (lo : 116/273≤a) (hi : a≤1) :
    roof (a/2)≤(8/13)+(-1/2)*a := by
  unfold roof CornerOptimalTile.roof
  exact (min_le_left _ _).trans (by linarith)

private theorem score0 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤1122567068397412853/7809643703546893824) (line : (305880421/1000000000)+(-256765521/1000000000)*a<n) :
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
    (lo : 0≤a) (hi : a≤1122567068397412853/7809643703546893824) (line : (153021561/500000000)+(-265191963/1000000000)*a<n) :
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
    (lo : 0≤a) (hi : a≤1122567068397412853/7809643703546893824) (line : (153192067/500000000)+(-137020059/500000000)*a<n) :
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
    (lo : 0≤a) (hi : a≤1122567068397412853/7809643703546893824) (line : (38354861/125000000)+(-8815323/31250000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1091313469455457253/16846082253000000000))]

private theorem score4 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤1122567068397412853/7809643703546893824) (line : (61434543/200000000)+(-143443031/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(20393629924619632241/274119632241000000000))]

private theorem score5 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤1122567068397412853/7809643703546893824) (line : (307674429/1000000000)+(-293118511/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(6924924979521353503/80021353503000000000))]

private theorem score6 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤1122567068397412853/7809643703546893824) (line : (308380451/1000000000)+(-12026229/40000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(2314634675322123619/22982123619000000000))]

private theorem score7 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤1122567068397412853/7809643703546893824) (line : (154468809/500000000)+(-305934767/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(64503452034641339737/584641339737000000000))]

private theorem score8 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤1122567068397412853/7809643703546893824) (line : (154958859/500000000)+(-15713043/50000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(3753453207752625173/30027625173000000000))]

private theorem score9 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤1122567068397412853/7809643703546893824) (line : (155463481/500000000)+(-40241639/125000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(10613294531214272129/76901772129000000000))]

private theorem score10 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤1122567068397412853/7809643703546893824) (line : (311313797/1000000000)+(-64938073/200000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(17692948038396657503/124096657503000000000))]

private theorem score11 {a n : ℝ} (ha : a<1/2)
    (lo : 1122567068397412853/7809643703546893824≤a) (hi : a≤142931541476836919/678846593409700352) (line : (249535283/1000000000)+(52624179/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(51652610520252232368427484768749/347142582006505349455924025390625))]

private theorem score12 {a n : ℝ} (ha : a<1/2)
    (lo : 1122567068397412853/7809643703546893824≤a) (hi : a≤142931541476836919/678846593409700352) (line : (126300941/500000000)+(42701117/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(7272800835413300293926223880307497/45403224704846737435265900250000000))]

private theorem score13 {a n : ℝ} (ha : a<1/2)
    (lo : 1122567068397412853/7809643703546893824≤a) (hi : a≤142931541476836919/678846593409700352) (line : (255450909/1000000000)+(4258543/62500000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(15705012723962167468555731650035369/92492407711806290009952175500000000))]

private theorem score14 {a n : ℝ} (ha : a<1/2)
    (lo : 1122567068397412853/7809643703546893824≤a) (hi : a≤142931541476836919/678846593409700352) (line : (129833701/500000000)+(44218111/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(4949814556330484768721898239411659/27093721689043450627959318000000000))]

private theorem score15 {a n : ℝ} (ha : a<1/2)
    (lo : 1122567068397412853/7809643703546893824≤a) (hi : a≤142931541476836919/678846593409700352) (line : (133331153/500000000)+(7814171/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(39634334112226880291444513657649113/196765647415892630377482726000000000))]

private theorem score16 {a n : ℝ} (ha : a<1/2)
    (lo : 142931541476836919/678846593409700352≤a) (hi : a≤150882108479074597/533504026967242240) (line : (269981169/1000000000)+(-521601/62500000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1369762037381827107475892002701677/6490393783180302792463475900000000))]

private theorem score17 {a n : ℝ} (ha : a<1/2)
    (lo : 142931541476836919/678846593409700352≤a) (hi : a≤150882108479074597/533504026967242240) (line : (135198817/500000000)+(-10314529/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(13785645400098767266959817261598153/65027752701763573159216142000000000))]

private theorem score18 {a n : ℝ} (ha : a<1/2)
    (lo : 142931541476836919/678846593409700352≤a) (hi : a≤150882108479074597/533504026967242240) (line : (137389873/500000000)+(-15262339/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(3673140366991461948271731000530903/16574666405474196349935400250000000))]

private theorem score19 {a n : ℝ} (ha : a<1/2)
    (lo : 142931541476836919/678846593409700352≤a) (hi : a≤150882108479074597/533504026967242240) (line : (284301537/1000000000)+(-71728831/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(3312008860535719586924919742151167/13777956818928523021674764800000000))]

private theorem score20 {a n : ℝ} (ha : a<1/2)
    (lo : 142931541476836919/678846593409700352≤a) (hi : a≤150882108479074597/533504026967242240) (line : (295497159/1000000000)+(-116494081/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(3723136021170496281572278144333717/14340968349402576223857314800000000))]

private theorem score21 {a n : ℝ} (ha : a<1/2)
    (lo : 142931541476836919/678846593409700352≤a) (hi : a≤150882108479074597/533504026967242240) (line : (306319037/1000000000)+(-156890781/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(99967374869219348089350988924577/362171627462119727449542800000000))]

private theorem score22 {a n : ℝ} (ha : a<1/2)
    (lo : 150882108479074597/533504026967242240≤a) (hi : a≤5427734591163/16297663875584) (line : (77873589/250000000)+(-175360771/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof3 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(6373574703011437263119845987/22313509068309688101600000000))]

private theorem score23 {a n : ℝ} (ha : a<1/2)
    (lo : 150882108479074597/533504026967242240≤a) (hi : a≤5427734591163/16297663875584) (line : (321249787/1000000000)+(-26097663/125000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof3 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(17084404566127163696851137493/57315421662325742779500000000))]

private theorem score24 {a n : ℝ} (ha : a<1/2)
    (lo : 150882108479074597/533504026967242240≤a) (hi : a≤5427734591163/16297663875584) (line : (33800643/100000000)+(-514106/1953125)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof3 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(18978309010394910793613940241/59810428361838545527500000000))]

private theorem score25 {a n : ℝ} (ha : a<1/2)
    (lo : 150882108479074597/533504026967242240≤a) (hi : a≤5427734591163/16297663875584) (line : (350255423/1000000000)+(-9408253/31250000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof3 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(4061708304997314923721428621/12308940652616349678300000000))]

private theorem score26 {a n : ℝ} (ha : a<1/2)
    (lo : 5427734591163/16297663875584≤a) (hi : a≤116/273) (line : (232107559/500000000)+(-321597531/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof4 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(208706317455572881741/614572881741000000000))]

private theorem score27 {a n : ℝ} (ha : a<1/2)
    (lo : 5427734591163/16297663875584≤a) (hi : a≤116/273) (line : (59095197/125000000)+(-16694273/25000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof4 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(11350018883852755703/31902755703000000000))]

private theorem score28 {a n : ℝ} (ha : a<1/2)
    (lo : 5427734591163/16297663875584≤a) (hi : a≤116/273) (line : (30258011/62500000)+(-349435099/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof4 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(19262609873866959553/51366959553000000000))]

private theorem score29 {a n : ℝ} (ha : a<1/2)
    (lo : 5427734591163/16297663875584≤a) (hi : a≤116/273) (line : (248474317/500000000)+(-91524211/125000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof4 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(68952052573527767221/174902767221000000000))]

private theorem score30 {a n : ℝ} (ha : a<1/2)
    (lo : 5427734591163/16297663875584≤a) (hi : a≤116/273) (line : (511396281/1000000000)+(-38397933/50000000)*a<n) :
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
    (lo : 5427734591163/16297663875584≤a) (hi : a≤116/273) (line : (16252111/31250000)+(-788665573/1000000000)*a<n) :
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
theorem witness_subset : CornerOptimalWindow.witness ⊆ {p : Pt | finiteTile p} := by
  intro p hp
  change finiteTile p
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [CornerOptimalWindow.cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
  · left; constructor
    · refine ⟨?_,?_,Or.inl ?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · repeat' first | apply And.intro | linarith
    · right; dsimp [CornerOptimalGeometry.u,CornerOptimalGeometry.g]; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inl ?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · repeat' first | apply And.intro | linarith
    · right; dsimp [CornerOptimalGeometry.u,CornerOptimalGeometry.g]; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inl ?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · repeat' first | apply And.intro | linarith
    · right; dsimp [CornerOptimalGeometry.u,CornerOptimalGeometry.g]; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · have t := ThreeSupportOld.tau₃ (p.1+p.2)
        dsimp [trim]; repeat' first | apply And.intro | linarith
    · left; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · have t := ThreeSupportOld.tau₃ (p.1+p.2)
        dsimp [trim]; repeat' first | apply And.intro | linarith
    · left; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · have t := ThreeSupportOld.tau₂ (p.1+p.2)
        dsimp [trim]; repeat' first | apply And.intro | linarith
    · left; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · have t := ThreeSupportOld.tau₂ (p.1+p.2)
        dsimp [trim]; repeat' first | apply And.intro | linarith
    · left; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · have t := ThreeSupportOld.tau₁ (p.1+p.2)
        dsimp [trim]; repeat' first | apply And.intro | linarith
    · left; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · have t := ThreeSupportOld.tau₁ (p.1+p.2)
        dsimp [trim]; repeat' first | apply And.intro | linarith
    · left; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)
    · left; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)
    · left; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)
    · left; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)
    · left; linarith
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
      · apply guard1 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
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
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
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
      · apply guard1 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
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
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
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
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score4 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score5 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score6 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score7 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score8 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score9 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score10 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score11 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score12 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score13 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score14 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score15 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score16 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score17 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score18 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score19 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score20 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score21 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score22 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score23 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score24 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score25 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score26 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score27 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score28 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score29 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score30 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score31 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score32 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score33 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score34 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerOptimalGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score35 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]

#print axioms witness_subset
end
end CornerOptimalInner
