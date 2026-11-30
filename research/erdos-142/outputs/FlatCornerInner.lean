import FlatCornerWindow
import FlatCornerFootprint

/-! Every open trapezoid of the rational window belongs to the same flat-wall tile. -/
namespace FlatCornerInner
open RationalTrapezoidMass FlatCornerGeometry FlatCornerTile
noncomputable section

abbrev trim := FlatCornerGeometry.ε
abbrev finiteTile := FlatCornerTile.tile FlatCornerTile.scorePatch

private theorem roof0 {x : ℝ} (_hl : 0 ≤ x) (_hr : x ≤ 3875000201/50250000000) :
    roof (x/2) ≤ (1/4)+(0)*x := by
  unfold roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [shoulder,max_le_iff,ξ,ε,δ]; constructor <;> linarith

private theorem roof1 {x : ℝ} (_hl : 3875000201/50250000000 ≤ x) (_hr : x ≤ 16437500201/50250000000) :
    roof (x/2) ≤ (21249999799/100500000000)+(1/2)*x := by
  unfold roof
  apply ((min_le_right _ _).trans (min_le_right _ _)).trans
  simp only [shoulder,max_le_iff,ξ,ε,δ]; constructor <;> linarith

private theorem roof2 {x : ℝ} (_hl : 16437500201/50250000000 ≤ x) (_hr : x ≤ 5/12) :
    roof (x/2) ≤ (3/8)+(0)*x := by
  unfold roof
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)

private theorem score0 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤3875000201/50250000000) (lower : (62502841/250000000)+(-217184699/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5090267848445903/651554097000000000))]

private theorem score1 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤3875000201/50250000000) (lower : (62526269/250000000)+(-11158099/50000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(784553879025703/33474297000000000))]

private theorem score2 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤3875000201/50250000000) (lower : (250237779/1000000000)+(-227706679/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(23843355316879963/683120037000000000))]

private theorem score3 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤3875000201/50250000000) (lower : (250361103/1000000000)+(-230883227/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(29587300307350319/692649681000000000))]

private theorem score4 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤3875000201/50250000000) (lower : (125302339/500000000)+(-58970323/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(9674819135589031/176910969000000000))]

private theorem score5 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤3875000201/50250000000) (lower : (62753151/250000000)+(-60607287/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(4230826126892713/60607287000000000))]

private theorem score6 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (215480129/1000000000)+(109097547/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(8131585702988142797/104761857538000000000))]

private theorem score7 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (108234127/500000000)+(20611453/100000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(27426262487108041663/319141959342000000000))]

private theorem score8 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (54667319/250000000)+(91325599/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(33370819253675782199/328574218806000000000))]

private theorem score9 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (55338117/250000000)+(39533023/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(39659871192819101587/338430899418000000000))]

private theorem score10 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (224558869/1000000000)+(132492909/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(15438915399004050007/116245950328000000000))]

private theorem score11 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (228333227/1000000000)+(105664373/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(53366683836227078549/359522922456000000000))]

private theorem score12 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (57873109/250000000)+(42588521/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(58805963956491171487/367758829518000000000))]

private theorem score13 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (58461449/250000000)+(70811963/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(62647600336216409729/373533591276000000000))]

private theorem score14 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (118892873/500000000)+(48134411/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(2750296648844001353/15305998687200000000))]

private theorem score15 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (243575667/1000000000)+(17265091/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(15432009173938113437/79011886764000000000))]

private theorem score16 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (247871703/1000000000)+(-2078147/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(16609372775915834083/80734166118000000000))]

private theorem score17 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (251337039/1000000000)+(-10342669/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(87619457226934494727/410315506278000000000))]

private theorem score18 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (64400779/250000000)+(-12288743/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(95555067865489701859/421760299146000000000))]

private theorem score19 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (265987667/1000000000)+(-16983813/200000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(3200819466988258681/13216286804000000000))]

private theorem score20 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (27539629/100000000)+(-7658971/62500000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(116341114067987499131/451262501874000000000))]

private theorem score21 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (142961007/500000000)+(-162159689/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(204394835927298889/747501112608000000))]

private theorem score22 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (148833671/500000000)+(-10195531/50000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(139898176685277931363/483972069642000000000))]

private theorem score23 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (310745369/1000000000)+(-247952513/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(152854684003073090377/501676910628000000000))]

private theorem score24 {x y : ℝ} (hx : x<1/2)
    (lo : 3875000201/50250000000≤x) (hi : x≤16437500201/50250000000) (lower : (2537397/7812500)+(-292911867/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(55406661114999810023/173250190312000000000))]

private theorem score25 {x y : ℝ} (hx : x<1/2)
    (lo : 16437500201/50250000000≤x) (hi : x≤5/12) (lower : (432174031/1000000000)+(-124289811/200000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(40719792650710189/124289811000000000))]

private theorem score26 {x y : ℝ} (hx : x<1/2)
    (lo : 16437500201/50250000000≤x) (hi : x≤5/12) (lower : (436323839/1000000000)+(-158489009/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(22818172088326139/67923861000000000))]

private theorem score27 {x y : ℝ} (hx : x<1/2)
    (lo : 16437500201/50250000000≤x) (hi : x≤5/12) (lower : (44476059/100000000)+(-10288969/15625000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(339113969677499/964590843750000))]

private theorem score28 {x y : ℝ} (hx : x<1/2)
    (lo : 16437500201/50250000000≤x) (hi : x≤5/12) (lower : (113525741/250000000)+(-342242359/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(377001349660772923/1026727077000000000))]

private theorem score29 {x y : ℝ} (hx : x<1/2)
    (lo : 16437500201/50250000000≤x) (hi : x≤5/12) (lower : (5805503/12500000)+(-178011281/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(204434830934716157/534033843000000000))]

private theorem score30 {x y : ℝ} (hx : x<1/2)
    (lo : 16437500201/50250000000≤x) (hi : x≤5/12) (lower : (237935939/500000000)+(-370652113/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(443045104575543661/1111956339000000000))]

private theorem score31 {x y : ℝ} (hx : x<1/2)
    (lo : 16437500201/50250000000≤x) (hi : x≤5/12) (lower : (97262783/200000000)+(-191771701/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(236718194018434897/575315103000000000))]

set_option maxHeartbeats 50000000 in
theorem witness_subset : FlatCornerWindow.witness ⊆ {p : Pt | finiteTile p} := by
  intro p hp
  change finiteTile p
  obtain ⟨c,hc,h⟩ := mem_window_iff.mp hp
  simp only [FlatCornerWindow.cells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            dsimp at h₁ h₂ h₃ h₄
            push_cast at h₁ h₂ h₃ h₄
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [unitOpen,RefinedRowGeometry.unitOpen,δ,ε,ξ]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [unitOpen,RefinedRowGeometry.unitOpen,δ,ε,ξ]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inl ?_⟩ <;> (try dsimp [unitOpen,RefinedRowGeometry.unitOpen,δ,ε,ξ]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [unitOpen,RefinedRowGeometry.unitOpen,δ,ε,ξ]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;> (try dsimp [unitOpen,RefinedRowGeometry.unitOpen,δ,ε,ξ]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [unitOpen,RefinedRowGeometry.unitOpen,δ,ε,ξ]) <;> repeat' first | apply And.intro | linarith
  · left; refine ⟨?_,?_,Or.inr (Or.inr ?_)⟩ <;> (try dsimp [unitOpen,RefinedRowGeometry.unitOpen,δ,ε,ξ]) <;> repeat' first | apply And.intro | linarith
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-1,2*p.2-0),1,0,⟨?_,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-1),0,1,⟨?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score0 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score1 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score2 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score3 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score4 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score5 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score6 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score7 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score8 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score9 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score10 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score11 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score12 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score13 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score14 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score15 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score16 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score17 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score18 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score19 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score20 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score21 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score22 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score23 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score24 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score25 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score26 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score27 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score28 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score29 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score30 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]
  · right; refine ⟨(2*p.1-0,2*p.2-0),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;> dsimp [unitOpen,RefinedRowGeometry.unitOpen,a,RefinedRowGeometry.a,n,δ,ξ,ε] <;> repeat' first | apply And.intro | linarith
    · apply score31 <;> dsimp [a,RefinedRowGeometry.a,n] <;> linarith
    · ext <;> simp [lift,RefinedRowGeometry.lift]

#print axioms witness_subset
end
end FlatCornerInner
