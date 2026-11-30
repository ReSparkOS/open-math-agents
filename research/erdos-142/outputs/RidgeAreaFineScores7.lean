import RidgeAreaFineModel
namespace RidgeAreaFineModel
noncomputable section
theorem score336 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (485145237/1000000000)+(-772207859/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(9919492600061556371/23938443629000000000))]


theorem score337 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (486220569/1000000000)+(-774799019/1000000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(9982801125981230411/24018769589000000000))]


theorem score338 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (487304579/1000000000)+(-388701621/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5023239647450249749/12049750251000000000))]


theorem score339 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (244198667/500000000)+(-390010309/500000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(5055264882659680421/12090319579000000000))]


theorem score340 {x y : ℝ} (hx : x<1/2)
    (lo : 2537000031/7750000000≤x) (hi : x≤13/31) (lower : (244606891/500000000)+(-195492773/250000000)*x<y) :
    (1+ε)*roof (x/2)*(C-x)<y*(C-x/2) := by
  have den : 0<C-x/2 := by dsimp [C,ε]; linarith
  have den' : 0≤C-x := by dsimp [C,ε]; linarith
  have roofbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roof2 lo hi)
    (by norm_num [ε] : 0≤1+ε)) den'
  apply roofbound.trans_lt
  have gap := mul_pos (sub_pos.mpr lower) den
  dsimp [C,ε] at gap ⊢
  nlinarith only [gap,sq_nonneg (x-(2539573310314724037/6060275963000000000))]

end
end RidgeAreaFineModel
