import RidgeAreaFineModel
namespace RidgeAreaFineModel
noncomputable section
theorem score48 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤537000031/7750000000) (lower : (242637927/1000000000)+(-57847413/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(35491799152243399/597756601000000000))]


theorem score49 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤537000031/7750000000) (lower : (6066737/25000000)+(-115957759/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(217928124655309471/3594690529000000000))]


theorem score50 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤537000031/7750000000) (lower : (242701799/1000000000)+(-232443179/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(445855091794261451/7205738549000000000))]


theorem score51 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤537000031/7750000000) (lower : (242734891/1000000000)+(-116486321/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(32564167984132007/515867993000000000))]


theorem score52 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤537000031/7750000000) (lower : (6069219/25000000)+(-233503917/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(155328757087126191/2412873809000000000))]


theorem score53 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤537000031/7750000000) (lower : (242803411/1000000000)+(-234037011/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(476119053744852659/7255147341000000000))]


theorem score54 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤537000031/7750000000) (lower : (4856777/20000000)+(-234571933/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(486296954228270077/7271729923000000000))]


theorem score55 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤537000031/7750000000) (lower : (242875081/1000000000)+(-235108691/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(496520178711630579/7288369421000000000))]


theorem score56 {x y : ℝ} (hx : x<1/2)
    (lo : 0≤x) (hi : x≤537000031/7750000000) (lower : (242901517/1000000000)+(-235494213/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof0 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(503869332699679397/7300320603000000000))]


theorem score57 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (210497401/1000000000)+(116081993/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(132620641901686689/1904233317200000000))]


theorem score58 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (42118841/200000000)+(230783743/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(3368205719456592159/47691407996000000000))]


theorem score59 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (13170003/62500000)+(114508763/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(687138132869417341/9560182690000000000))]


theorem score60 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (210848541/1000000000)+(113622609/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(3503477035237203609/47910796546000000000))]


theorem score61 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (210979701/1000000000)+(225466793/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(3571566295126941259/48021058896000000000))]


theorem score62 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (26389193/125000000)+(223682221/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(727992004003259559/9626340472000000000))]


theorem score63 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (211250089/1000000000)+(8875659/40000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(3708659770905271543/48242728612000000000))]


theorem score64 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (211389353/1000000000)+(8803781/40000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(59962970711013661/767526024000000000))]


theorem score65 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (42306271/200000000)+(218291343/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(3846983768682063359/48465936796000000000))]


theorem score66 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (211676111/1000000000)+(2164819/10000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(3916611152569877893/48578122262000000000))]


theorem score67 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (5295591/25000000)+(26833271/125000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(3986550903457302509/48690697646000000000))]


theorem score68 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (5299349/25000000)+(53211029/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(270453646356289019/3253577658000000000))]


theorem score69 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (212127089/1000000000)+(52753929/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(825474818846194897/9783405134000000000))]


theorem score70 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (106141523/500000000)+(209180939/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(4198260733117218311/49030781844000000000))]


theorem score71 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (26555231/125000000)+(207339753/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(4269466291003064779/49144935376000000000))]


theorem score72 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (53150879/250000000)+(205492131/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(868198478177702443/9851897588000000000))]


theorem score73 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (212768067/1000000000)+(5090951/25000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(4412840747773558573/49374441582000000000))]


theorem score74 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (212935521/1000000000)+(50444363/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(4485012989658202117/49489798038000000000))]


theorem score75 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (26638237/125000000)+(3123599/15625000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(60766810540565879/661407456400000000))]


theorem score76 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (53319803/250000000)+(198036661/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(185213435457050923/1988869083200000000))]


theorem score77 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (213455487/1000000000)+(196156397/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(4703489915309696707/49838303448000000000))]


theorem score78 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (106817371/500000000)+(24283689/125000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(4776974680192709837/49955290318000000000))]


theorem score79 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (42763399/200000000)+(24046997/125000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(970158363815062121/10014537910000000000))]


theorem score80 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (214002267/1000000000)+(190475757/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(4924943134957497027/50190503128000000000))]


theorem score81 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (107095289/500000000)+(188568823/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(4999430399839267119/50308733036000000000))]


theorem score82 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (107190973/500000000)+(23331893/125000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(163685653281310291/1626689714000000000))]


theorem score83 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (214576393/1000000000)+(184734687/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5149419560601550687/50546449468000000000))]


theorem score84 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (214773939/1000000000)+(9140371/50000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5224925098482060133/50665940022000000000))]


theorem score85 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (214974603/1000000000)+(180873311/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(42406188850897163/406286838240000000))]


theorem score86 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (215178407/1000000000)+(178932327/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5376966954241804367/50906195788000000000))]


theorem score87 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (53846343/250000000)+(44246109/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(43628055560968281/408215720240000000))]


theorem score88 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (215595517/1000000000)+(87514803/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(1106079063999967133/10229632898000000000))]


theorem score89 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (6744027/31250000)+(86533901/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5607634020878203817/51269796338000000000))]


theorem score90 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (216025433/1000000000)+(10693687/62500000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5685224819756137597/51391862558000000000))]


theorem score91 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (216245247/1000000000)+(169123143/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5763169617633634959/51514365196000000000))]


theorem score92 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (216468327/1000000000)+(8357011/50000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5841470325510693733/51637306422000000000))]


theorem score93 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (216694693/1000000000)+(16515019/100000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5920128751387311873/51760688282000000000))]


theorem score94 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (216924369/1000000000)+(8157651/50000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5999146827263487333/51884512822000000000))]


theorem score95 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (1737259/8000000)+(80574337/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(2026175489713072627/17336260758000000000))]

end
end RidgeAreaFineModel
