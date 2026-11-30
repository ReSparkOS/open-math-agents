import CornerTradeWindow
import CornerTradeTile

/-! Every rational trapezoid lies inside the positive-trim lower-corner tile. -/
namespace CornerTradeInner
open RationalTrapezoidMass CornerTradeGeometry
noncomputable section
def trim : ℝ := 1/1000000000
abbrev roof := CornerTradeTile.roof
abbrev patch := CornerTradeTile.scorePatch trim trim
abbrev finiteTile := CornerTradeTile.tile trim trim patch

private theorem guard0 {w : Pt} (hn : 0<n w) 
    (line0 : a w<(76602021123/135184905674)+(-1915453125/1485548414)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; left
  have p := mul_pos (sub_pos.mpr line0) z
  nlinarith only [p,sq_nonneg (n w-(1838/34125))]

private theorem guard1 {w : Pt} (hn : 0<n w) (hz : 167/546<53/273+2*n w)
    (line0 : a w<(5112083969010478389843/9846263296256743131776)+(-851427694913758839/3381271736351903548)*n w) (line1 : a w<(196188448709612001162828225219/378368277289498918627378549376)+(-31758036231405487860218919/129934161157108145133028348)*n w) (line2 : a w<(10595290996183364225412412563/20445578655674498235013360256)+(-1688103445579295224818375/7021146516371737031254588)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; right; refine ⟨hz,?_⟩
  have g0 : n w*(771/1274-((41973827573/470124919488)+(47963977/49970761)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line0) z
    nlinarith only [p,sq_nonneg (n w-(83/1000))]
  have g1 : n w*(771/1274-((530413939232248663/6021924275413996096)+(37535697/38427601)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line1) z
    nlinarith only [p,sq_nonneg (n w-(83/1000))]
  have g2 : n w*(771/1274-((85716136838926901/976205462943361728)+(2045125/2076481)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line2) z
    nlinarith only [p,sq_nonneg (n w-(83/1000))]
  simp only [left,ThreeSupportGeometry.left,CornerTradeGeometry.u,min_def]; split_ifs <;> linarith only [g0,g1,g2]

private theorem guard2 {w : Pt} (hn : 0<n w) (hz : 167/546<53/273+2*n w)
    (line0 : a w<(5482226912785365958947/10740582803150616101504)+(-556645970016363831/3688386951631392892)*n w) (line1 : a w<(210360290128175901744439048851/412734830466933418452771211904)+(-20230252566584805529106151/141735862110897465128012092)*n w) (line2 : a w<(11359874014357501379509417827/22302616119668994473067127424)+(-1060014440930829580170375/7658865425710506343773052)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; right; refine ⟨hz,?_⟩
  have g0 : n w*(771/1274-((41973827573/470124919488)+(47963977/49970761)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line0) z
    nlinarith only [p,sq_nonneg (n w-(91/1000))]
  have g1 : n w*(771/1274-((530413939232248663/6021924275413996096)+(37535697/38427601)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line1) z
    nlinarith only [p,sq_nonneg (n w-(91/1000))]
  have g2 : n w*(771/1274-((85716136838926901/976205462943361728)+(2045125/2076481)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line2) z
    nlinarith only [p,sq_nonneg (n w-(91/1000))]
  simp only [left,ThreeSupportGeometry.left,CornerTradeGeometry.u,min_def]; split_ifs <;> linarith only [g0,g1,g2]

private theorem guard3 {w : Pt} (hn : 0<n w) (hz : 167/546<53/273+2*n w)
    (line0 : a w<(1453123251159975963387/2888749224299017299584)+(-288202321440154179/3968062121289858928)*n w) (line1 : a w<(55750582658438017701969595371/111007702580422141480511417984)+(-9732450139861030917019059/152483107940140304231471728)*n w) (line2 : a w<(3010463091640033802854359867/5998432878021647741257483904)+(-488043759583059228295875/8239605601678087556672368)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; right; refine ⟨hz,?_⟩
  have g0 : n w*(771/1274-((41973827573/470124919488)+(47963977/49970761)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line0) z
    nlinarith only [p,sq_nonneg (n w-(49/500))]
  have g1 : n w*(771/1274-((530413939232248663/6021924275413996096)+(37535697/38427601)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line1) z
    nlinarith only [p,sq_nonneg (n w-(49/500))]
  have g2 : n w*(771/1274-((85716136838926901/976205462943361728)+(2045125/2076481)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line2) z
    nlinarith only [p,sq_nonneg (n w-(49/500))]
  simp only [left,ThreeSupportGeometry.left,CornerTradeGeometry.u,min_def]; split_ifs <;> linarith only [g0,g1,g2]

private theorem guard4 {w : Pt} (hn : 0<n w) (hz : 167/546<53/273+2*n w)
    (line0 : a w<(6052049365136865933483/12154940978950429552256)+(-90451350005153559/4174086874639570588)*n w) (line1 : a w<(232170462003068052170066397339/467085222117656505612702217856)+(-1999167423626519009892039/160400144957986437366999388)*n w) (line2 : a w<(12536390167447881561107821803/25239503998911966907098091136)+(-66697385888730169638375/8667412087538450174140828)*n w) : lowGuard w := by
  have z : 0<53/273+2*n w := by linarith
  right; right; refine ⟨hz,?_⟩
  have g0 : n w*(771/1274-((41973827573/470124919488)+(47963977/49970761)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line0) z
    nlinarith only [p,sq_nonneg (n w-(103/1000))]
  have g1 : n w*(771/1274-((530413939232248663/6021924275413996096)+(37535697/38427601)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line1) z
    nlinarith only [p,sq_nonneg (n w-(103/1000))]
  have g2 : n w*(771/1274-((85716136838926901/976205462943361728)+(2045125/2076481)*(53/273+2*n w-167/546))) <
      (771/1274-a w)*(53/273+2*n w) := by
    have p := mul_pos (sub_pos.mpr line2) z
    nlinarith only [p,sq_nonneg (n w-(103/1000))]
  simp only [left,ThreeSupportGeometry.left,CornerTradeGeometry.u,min_def]; split_ifs <;> linarith only [g0,g1,g2]

private theorem roof0 {a : ℝ} (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) :
    roof (a/2)≤(167/546)+(0)*a := by
  unfold roof CornerTradeTile.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [CornerTradeTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

private theorem roof1 {a : ℝ} (lo : 85716136838926901/488102731471680864≤a) (hi : a≤10285386819144823/42427912088106272) :
    roof (a/2)≤(2708655119585346287/12499034937582648000)+(2076481/4090250)*a := by
  unfold roof CornerTradeTile.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [CornerTradeTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

private theorem roof2 {a : ℝ} (lo : 10285386819144823/42427912088106272≤a) (hi : a≤10492795618907897/33344001685452640) :
    roof (a/2)≤(16493189508381647093/76468021630220840256)+(38427601/75071394)*a := by
  unfold roof CornerTradeTile.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [CornerTradeTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

private theorem roof3 {a : ℝ} (lo : 10492795618907897/33344001685452640≤a) (hi : a≤371696031131/1018603992224) :
    roof (a/2)≤(1248576693167/5866186243008)+(49970761/95927954)*a := by
  unfold roof CornerTradeTile.roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [CornerTradeTile.shoulder,max_le_iff]; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

private theorem roof4 {a : ℝ} (lo : 371696031131/1018603992224≤a) (hi : a≤116/273) :
    roof (a/2)≤(110/273)+(0)*a := by
  unfold roof CornerTradeTile.roof
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)

private theorem roof5 {a : ℝ} (lo : 116/273≤a) (hi : a≤1) :
    roof (a/2)≤(8/13)+(-1/2)*a := by
  unfold roof CornerTradeTile.roof
  exact (min_le_left _ _).trans (by linarith)

private theorem score0 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (305880421/1000000000)+(-256765521/1000000000)*a<n) :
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
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (153021561/500000000)+(-265191963/1000000000)*a<n) :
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
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (153192067/500000000)+(-137020059/500000000)*a<n) :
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
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (306921331/1000000000)+(-141669303/500000000)*a<n) :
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
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (307491551/1000000000)+(-18621/64000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(2930909824928731/35584731000000000))]

private theorem score5 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (6158593/20000000)+(-295977623/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(52024901555613237553/565613237553000000000))]

private theorem score6 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (308665201/1000000000)+(-6068273/20000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1226549715516469703/11596469703000000000))]

private theorem score7 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (154724923/500000000)+(-310415101/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(70174392168203258011/593203258011000000000))]

private theorem score8 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (310131883/1000000000)+(-78988607/250000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(19308077551947227977/150947227977000000000))]

private theorem score9 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (31145863/100000000)+(-81425083/250000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(22442788740228333613/155603333613000000000))]

private theorem score10 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (62503307/200000000)+(-332755727/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(98941547519396194297/635896194297000000000))]

private theorem score11 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (156751639/500000000)+(-338906589/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(2183629640217356971/13217356971000000000))]

private theorem score12 {a n : ℝ} (ha : a<1/2)
    (lo : 0≤a) (hi : a≤85716136838926901/488102731471680864) (line : (19657657/62500000)+(-21556829/62500000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(1026016286666264317/5885014317000000000))]

private theorem score13 {a n : ℝ} (ha : a<1/2)
    (lo : 85716136838926901/488102731471680864≤a) (hi : a≤10285386819144823/42427912088106272) (line : (24175623/100000000)+(13901917/200000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(66140490597732270928042594264086601/369433384360703209893206952000000000))]

private theorem score14 {a n : ℝ} (ha : a<1/2)
    (lo : 85716136838926901/488102731471680864≤a) (hi : a≤10285386819144823/42427912088106272) (line : (244596281/1000000000)+(27004553/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(70359154585554369218956911329348851/375487791503524026958469202000000000))]

private theorem score15 {a n : ℝ} (ha : a<1/2)
    (lo : 85716136838926901/488102731471680864≤a) (hi : a≤10285386819144823/42427912088106272) (line : (50006711/200000000)+(13041623/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(11146023714065795042475709504537693/55199355481762547451554886000000000))]

private theorem score16 {a n : ℝ} (ha : a<1/2)
    (lo : 85716136838926901/488102731471680864≤a) (hi : a≤10285386819144823/42427912088106272) (line : (15886647/62500000)+(6019971/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(4916221259777650151969513660052653/23190123535114226344118556000000000))]

private theorem score17 {a n : ℝ} (ha : a<1/2)
    (lo : 85716136838926901/488102731471680864≤a) (hi : a≤10285386819144823/42427912088106272) (line : (258463521/1000000000)+(-13706187/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(89073958515112405170649465111719601/401937035660262955740839952000000000))]

private theorem score18 {a n : ℝ} (ha : a<1/2)
    (lo : 85716136838926901/488102731471680864≤a) (hi : a≤10285386819144823/42427912088106272) (line : (265776171/1000000000)+(-11404199/250000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(98045142567554390625354692783989351/414401154934342308413109702000000000))]

private theorem score19 {a n : ℝ} (ha : a<1/2)
    (lo : 10285386819144823/42427912088106272≤a) (hi : a≤10492795618907897/33344001685452640) (line : (33769361/125000000)+(-1992693/31250000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(6735231535218524874980552211783867/27355621376418234818096687600000000))]

private theorem score20 {a n : ℝ} (ha : a<1/2)
    (lo : 10285386819144823/42427912088106272≤a) (hi : a≤10492795618907897/33344001685452640) (line : (138983629/500000000)+(-94650029/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(36518113291347117120343009776029181/140662362045296043807593284000000000))]

private theorem score21 {a n : ℝ} (ha : a<1/2)
    (lo : 10285386819144823/42427912088106272≤a) (hi : a≤10492795618907897/33344001685452640) (line : (290532809/1000000000)+(-141305053/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(40859369885603111824682747163272349/146530153795938268194836452000000000))]

private theorem score22 {a n : ℝ} (ha : a<1/2)
    (lo : 10285386819144823/42427912088106272≤a) (hi : a≤10492795618907897/33344001685452640) (line : (152427997/500000000)+(-190941503/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(45538081617700887397966641417096249/152772918816081977448660352000000000))]

private theorem score23 {a n : ℝ} (ha : a<1/2)
    (lo : 10285386819144823/42427912088106272≤a) (hi : a≤10492795618907897/33344001685452640) (line : (315727369/1000000000)+(-226622819/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(48937553721564190443715265981174961/157260549808981229012739064000000000))]

private theorem score24 {a n : ℝ} (ha : a<1/2)
    (lo : 10492795618907897/33344001685452640≤a) (hi : a≤371696031131/1018603992224) (line : (64504901/200000000)+(-124052771/500000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof3 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(75860486061425295843976735219/236470539898439609490000000000))]

private theorem score25 {a n : ℝ} (ha : a<1/2)
    (lo : 10492795618907897/33344001685452640≤a) (hi : a≤371696031131/1018603992224) (line : (8448361/25000000)+(-73745289/250000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof3 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(16494672040974196082966304587/49012739742058879441200000000))]

private theorem score26 {a n : ℝ} (ha : a<1/2)
    (lo : 10492795618907897/33344001685452640≤a) (hi : a≤371696031131/1018603992224) (line : (89680991/250000000)+(-355042381/1000000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof3 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(18208428718923568427523855617/51214804316016430471200000000))]

private theorem score27 {a n : ℝ} (ha : a<1/2)
    (lo : 371696031131/1018603992224≤a) (hi : a≤116/273) (line : (95626451/200000000)+(-85333683/125000000)*a<n) :
    (1+trim)*roof (a/2)*(771/1274+trim-a)<n*(771/1274+trim-a/2) := by
  have den : 0<771/1274+trim-a/2 := by dsimp [trim]; linarith
  have den' : 0≤771/1274+trim-a := by dsimp [trim]; linarith
  have rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof4 lo hi)
    (by norm_num [trim] : 0 ≤ 1+trim)) den'
  apply rt.trans_lt
  have prod := mul_pos (sub_pos.mpr line) den
  dsimp [trim] at prod ⊢
  nlinarith only [prod,sq_nonneg (a-(59545325662885168213/163072668213000000000))]

private theorem score28 {a n : ℝ} (ha : a<1/2)
    (lo : 371696031131/1018603992224≤a) (hi : a≤116/273) (line : (30258011/62500000)+(-349435099/500000000)*a<n) :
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
    (lo : 371696031131/1018603992224≤a) (hi : a≤116/273) (line : (248474317/500000000)+(-91524211/125000000)*a<n) :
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
    (lo : 371696031131/1018603992224≤a) (hi : a≤116/273) (line : (511396281/1000000000)+(-38397933/50000000)*a<n) :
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
    (lo : 371696031131/1018603992224≤a) (hi : a≤116/273) (line : (16252111/31250000)+(-788665573/1000000000)*a<n) :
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
theorem witness_subset : CornerTradeWindow.witness ⊆ {p : Pt | finiteTile p} := by
  intro p hp
  change finiteTile p
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [CornerTradeWindow.cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
  · left; constructor
    · refine ⟨?_,?_,Or.inl ?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · repeat' first | apply And.intro | linarith
    · left; dsimp [CornerTradeGeometry.u]; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inl ?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · repeat' first | apply And.intro | linarith
    · left; dsimp [CornerTradeGeometry.u]; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inl ?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · repeat' first | apply And.intro | linarith
    · right; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · have t := ThreeSupportOld.tau₃ (p.1+p.2)
        dsimp [trim]; repeat' first | apply And.intro | linarith
    · right; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · have t := ThreeSupportOld.tau₃ (p.1+p.2)
        dsimp [trim]; repeat' first | apply And.intro | linarith
    · right; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · have t := ThreeSupportOld.tau₂ (p.1+p.2)
        dsimp [trim]; repeat' first | apply And.intro | linarith
    · right; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · have t := ThreeSupportOld.tau₂ (p.1+p.2)
        dsimp [trim]; repeat' first | apply And.intro | linarith
    · right; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · have t := ThreeSupportOld.tau₁ (p.1+p.2)
        dsimp [trim]; repeat' first | apply And.intro | linarith
    · right; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · have t := ThreeSupportOld.tau₁ (p.1+p.2)
        dsimp [trim]; repeat' first | apply And.intro | linarith
    · right; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)
    · right; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)
    · right; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)
    · right; linarith
  · left; constructor
    · refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · linarith
      · dsimp [trim]; refine ⟨?_,?_,?_,?_⟩ <;> first | linarith | (simp only [ThreeSupportOld.tau,min_def]; split_ifs <;> linarith)
    · right; linarith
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
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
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
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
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
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score5 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score6 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; right; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score7 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score8 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score9 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; right; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score10 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score11 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score12 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score13 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score14 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score15 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score16 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score17 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score18 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score19 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score20 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score21 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score22 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score23 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score24 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score25 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score26 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score27 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score28 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score29 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score30 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score31 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score32 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score33 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score34 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · dsimp [unitOpen,RefinedRowGeometry.unitOpen]; repeat' first | apply And.intro | linarith
      · dsimp [trim,n]; linarith
      · dsimp [n]; linarith
      · dsimp [a,RefinedRowGeometry.a]; linarith
      · right; unfold left; apply sub_lt_iff_lt_add.mpr; simp only [ThreeSupportGeometry.left,min_lt_iff]; left; dsimp [CornerTradeGeometry.u]; dsimp [a,RefinedRowGeometry.a,n]; linarith
      · left; dsimp [n]; linarith
    · apply score35 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]

#print axioms witness_subset
end
end CornerTradeInner
