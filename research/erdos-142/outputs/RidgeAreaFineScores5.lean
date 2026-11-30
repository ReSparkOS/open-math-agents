import RidgeAreaFineModel
namespace RidgeAreaFineModel
noncomputable section
theorem score240 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (299181313/1000000000)+(-22104431/100000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(251463100533070257/850615138000000000))]


theorem score241 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (300228253/1000000000)+(-5614457/25000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(22539894007224146733/75923853422000000000))]


theorem score242 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (150642091/500000000)+(-45625523/200000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(244090364150581591/818751744000000000))]


theorem score243 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (75587291/250000000)+(-231692403/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(22861750675783071107/76364929048000000000))]


theorem score244 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (60684653/200000000)+(-117636367/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(4604787944512218117/15317381914000000000))]


theorem score245 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (304506551/1000000000)+(-238868699/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(4637395265667628151/15361971880000000000))]


theorem score246 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (305599089/1000000000)+(-24248039/100000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(23350865882114215913/77033784242000000000))]


theorem score247 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (153350473/500000000)+(-246107897/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(23515613700889310479/77258689676000000000))]


theorem score248 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (30781219/100000000)+(-124875657/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(189449802213307349/619876652240000000))]


theorem score249 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (308932889/1000000000)+(-253410733/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(7949235343145511549/25903821836000000000))]


theorem score250 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (310063111/1000000000)+(-32135781/125000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(24015061451208652717/77939347438000000000))]


theorem score251 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (311202927/1000000000)+(-52155591/200000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(24183297198979766883/78168233272000000000))]


theorem score252 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (312352407/1000000000)+(-264485947/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(24352418790749871379/78398128776000000000))]


theorem score253 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (15675581/50000000)+(-134105161/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(24522431893518960129/78629040026000000000))]


theorem score254 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (314680639/1000000000)+(-10878047/40000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(24693342190287027243/78860972912000000000))]


theorem score255 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (157929767/500000000)+(-55141721/200000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(24865155415054066583/79093933572000000000))]


theorem score256 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (158524189/500000000)+(-69870677/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(25037877286820072197/79327927958000000000))]


theorem score257 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (63649449/200000000)+(-56654717/200000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(25211513735585037823/79562962332000000000))]


theorem score258 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (319456207/1000000000)+(-143540667/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5077214104269791477/15959808554000000000))]


theorem score259 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (320675339/1000000000)+(-36363257/125000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(274855415108729297/860604038000000000))]


theorem score260 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (64380943/200000000)+(-73686963/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(25737968916873633269/80274366886000000000))]


theorem score261 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (80786103/250000000)+(-298606823/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(25915322479634377067/80513623088000000000))]


theorem score262 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (40549313/125000000)+(-302483073/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(26093620331394049567/80753950588000000000))]


theorem score263 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (325655069/1000000000)+(-598392/1953125)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5254573712430528889/16199071142000000000))]


theorem score264 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (326926183/1000000000)+(-15514391/50000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(26453073271910155253/81237844902000000000))]


theorem score265 {x y : ℝ} (hx : x<1/2)
    (lo : 537000031/7750000000≤x) (hi : x≤2537000031/7750000000) (lower : (82033303/250000000)+(-78496983/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof1 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(26623695202680748309/81467251846000000000))]


theorem score266 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (42816523/100000000)+(-77445763/125000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(786093863286681347/2400818653000000000))]


theorem score267 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (428505433/1000000000)+(-310302009/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(350705916931181969/1068818031000000000))]


theorem score268 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (429119009/1000000000)+(-124494081/200000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(1271162379740683489/3859316511000000000))]


theorem score269 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (4297377/10000000)+(-78043153/125000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(799893543893162257/2419337743000000000))]


theorem score270 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (86072309/200000000)+(-313114263/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(1073786230764485949/3235514051000000000))]


theorem score271 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (430990581/1000000000)+(-628120361/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(6486520472528268809/19471731191000000000))]


theorem score272 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (431624847/1000000000)+(-630020783/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(6530559191469355727/19530644273000000000))]


theorem score273 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (432264383/1000000000)+(-315964921/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(3287417530705087449/9794912551000000000))]


theorem score274 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (108227307/250000000)+(-79230949/125000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(827418707356340581/2456159419000000000))]


theorem score275 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (21677971/50000000)+(-127154817/200000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(1332820901758200673/3941799327000000000))]


theorem score276 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (86843/200000)+(-318854687/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(3354550600365504703/9884495297000000000))]


theorem score277 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (54359501/125000000)+(-319826757/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(36313663143391081/106608919000000000))]


theorem score278 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (87108497/200000000)+(-641606557/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(6799826512110196733/19889803267000000000))]


theorem score279 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (54526809/125000000)+(-321784279/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(3422779164274687351/9975312649000000000))]


theorem score280 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (436892009/1000000000)+(-645539573/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(6891538421988273237/20011726763000000000))]


theorem score281 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (437575139/1000000000)+(-647519657/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(6937768448926890633/20073109367000000000))]


theorem score282 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (438263903/1000000000)+(-129901773/200000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(1396850006973045037/4026954963000000000))]


theorem score283 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (54869793/125000000)+(-651507253/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(7030984854303275157/20196724843000000000))]


theorem score284 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (54957313/125000000)+(-653514879/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(7077974602241038751/20258961249000000000))]


theorem score285 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (440364427/1000000000)+(-655531799/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(7125220968678514231/20321485769000000000))]


theorem score286 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (110269039/250000000)+(-65755807/100000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(717272564611569983/2038430017000000000))]


theorem score287 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (220896867/500000000)+(-21107/32000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(231055691041683/654317000000000))]

end
end RidgeAreaFineModel
