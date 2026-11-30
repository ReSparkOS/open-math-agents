import ReciprocalStripArea
import HorizonCornerBase

/-! Six exact cropped reciprocal sectors in the zero-tag quadrant. -/
namespace HorizonCornerCurves
open Set MeasureTheory ReciprocalStripArea HorizonCornerBase RefinedRowGeometry
noncomputable section

set_option linter.unusedSimpArgs false

def c1 : Cell := ⟨(131/380), (6999809999961981/19000000000000000), (0), (1/2), (-1), (41000000000033/38000000000000), (76999999999943999999999867/722000000000000000000000000), (1499999999981/19000000000000)⟩

theorem mass1 : ENNReal.ofReal (10682614665108933/20000000000000000000 : ℝ) ≤ volume c1.region := by
  apply le_trans _ (c1.rationalBound (449809999961981/16549809999923981) 10 (by norm_num [c1])
    (by norm_num [c1]) (by norm_num [c1]) (by norm_num) (by norm_num) (by norm_num [c1]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c1,series,Finset.sum_range_succ]

theorem include1 (x y : ℝ) (inside : (x,y) ∈ c1.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (131/380) < x at xl
  change x ≤ (6999809999961981/19000000000000000) at xr
  change (-1)*x+(41000000000033/38000000000000)-(76999999999943999999999867/722000000000000000000000000)/(x+(1499999999981/19000000000000))<y at low
  change y<(0)*x+(1/2) at high
  have den : 0<x+(1499999999981/19000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(11/19))
  have root : (1+(1/1000000000000))*((0)*a+(7/19))*((10999999999981/19000000000000)-a) <
      (n-(1/1000000000000))*((10999999999981/19000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(10999999999981/19000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(10999999999981/19000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(0)*a+(7/19) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(0)*a+(7/19) := by
    apply ((min_le_right _ _).trans (min_le_left _ _)).trans
    simp only [HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((10999999999981/19000000000000)-a) < n*((10999999999981/19000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,
        HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [HorizonRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c2 : Cell := ⟨(6999809999962019/19000000000000000), (7499999999999981/19000000000000000), (0), (1/2), (-2000000000001/1000000000000), (13199923999992599923999981/7600000000000000000000000), (170497909999249001520000161503610001083/722000000000000000000000000000000000000), (1499999999981/19000000000000)⟩

theorem mass2 : ENNReal.ofReal (20658760970056469/20000000000000000000 : ℝ) ≤ volume c2.region := by
  apply le_trans _ (c2.rationalBound (250095000018981/8749904999962000) 10 (by norm_num [c2])
    (by norm_num [c2]) (by norm_num [c2]) (by norm_num) (by norm_num) (by norm_num [c2]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c2,series,Finset.sum_range_succ]

theorem include2 (x y : ℝ) (inside : (x,y) ∈ c2.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (6999809999962019/19000000000000000) < x at xl
  change x ≤ (7499999999999981/19000000000000000) at xr
  change (-2000000000001/1000000000000)*x+(13199923999992599923999981/7600000000000000000000000)-(170497909999249001520000161503610001083/722000000000000000000000000000000000000)/(x+(1499999999981/19000000000000))<y at low
  change y<(0)*x+(1/2) at high
  have den : 0<x+(1499999999981/19000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(11/19))
  have root : (1+(1/1000000000000))*((1/2)*a+(2249904999981/9500000000000))*((10999999999981/19000000000000)-a) <
      (n-(1/1000000000000))*((10999999999981/19000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(10999999999981/19000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(10999999999981/19000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(1/2)*a+(2249904999981/9500000000000) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(1/2)*a+(2249904999981/9500000000000) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((10999999999981/19000000000000)-a) < n*((10999999999981/19000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,
        HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [HorizonRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c3 : Cell := ⟨(7500000000000019/19000000000000000), (8249904999980981/19000000000000000), (-1), (17/19), (-2000000000001/1000000000000), (13199923999992599923999981/7600000000000000000000000), (170497909999249001520000161503610001083/722000000000000000000000000000000000000), (1499999999981/19000000000000)⟩

theorem mass3 : ENNReal.ofReal (50543994882017601/25000000000000000000 : ℝ) ≤ volume c3.region := by
  apply le_trans _ (c3.rationalBound (374952499990481/9374952499971500) 10 (by norm_num [c3])
    (by norm_num [c3]) (by norm_num [c3]) (by norm_num) (by norm_num) (by norm_num [c3]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c3,series,Finset.sum_range_succ]

theorem include3 (x y : ℝ) (inside : (x,y) ∈ c3.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (7500000000000019/19000000000000000) < x at xl
  change x ≤ (8249904999980981/19000000000000000) at xr
  change (-2000000000001/1000000000000)*x+(13199923999992599923999981/7600000000000000000000000)-(170497909999249001520000161503610001083/722000000000000000000000000000000000000)/(x+(1499999999981/19000000000000))<y at low
  change y<(-1)*x+(17/19) at high
  have den : 0<x+(1499999999981/19000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(11/19))
  have root : (1+(1/1000000000000))*((1/2)*a+(2249904999981/9500000000000))*((10999999999981/19000000000000)-a) <
      (n-(1/1000000000000))*((10999999999981/19000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(10999999999981/19000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(10999999999981/19000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(1/2)*a+(2249904999981/9500000000000) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(1/2)*a+(2249904999981/9500000000000) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((10999999999981/19000000000000)-a) < n*((10999999999981/19000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,
        HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [HorizonRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c4 : Cell := ⟨(8249904999981019/19000000000000000), (499989999997999/1000000000000000), (-2), (25249904999981/19000000000000), (-2000000000001/1000000000000), (13199923999992599923999981/7600000000000000000000000), (170497909999249001520000161503610001083/722000000000000000000000000000000000000), (1499999999981/19000000000000)⟩

theorem mass4 : ENNReal.ofReal (165131034330559001/100000000000000000000 : ℝ) ≤ volume c4.region := by
  apply le_trans _ (c4.rationalBound (208317499996827/3458285833317500) 10 (by norm_num [c4])
    (by norm_num [c4]) (by norm_num [c4]) (by norm_num) (by norm_num) (by norm_num [c4]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c4,series,Finset.sum_range_succ]

theorem include4 (x y : ℝ) (inside : (x,y) ∈ c4.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (8249904999981019/19000000000000000) < x at xl
  change x ≤ (499989999997999/1000000000000000) at xr
  change (-2000000000001/1000000000000)*x+(13199923999992599923999981/7600000000000000000000000)-(170497909999249001520000161503610001083/722000000000000000000000000000000000000)/(x+(1499999999981/19000000000000))<y at low
  change y<(-2)*x+(25249904999981/19000000000000) at high
  have den : 0<x+(1499999999981/19000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(11/19))
  have root : (1+(1/1000000000000))*((1/2)*a+(2249904999981/9500000000000))*((10999999999981/19000000000000)-a) <
      (n-(1/1000000000000))*((10999999999981/19000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(10999999999981/19000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(10999999999981/19000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(1/2)*a+(2249904999981/9500000000000) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(1/2)*a+(2249904999981/9500000000000) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((10999999999981/19000000000000)-a) < n*((10999999999981/19000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,
        HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [HorizonRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c5 : Cell := ⟨(499989999998001/1000000000000000), (499994999998999/1000000000000000), (-2), (25249904999981/19000000000000), (-1), (9000000000007/9500000000000), (98999999999927999999999829/1444000000000000000000000000), (1499999999981/19000000000000)⟩

theorem mass5 : ENNReal.ofReal (3939563/195312500000000000 : ℝ) ≤ volume c5.region := by
  apply le_trans _ (c5.rationalBound (47500009481/10999857499952500) 10 (by norm_num [c5])
    (by norm_num [c5]) (by norm_num [c5]) (by norm_num) (by norm_num) (by norm_num [c5]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c5,series,Finset.sum_range_succ]

theorem include5 (x y : ℝ) (inside : (x,y) ∈ c5.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (499989999998001/1000000000000000) < x at xl
  change x ≤ (499994999998999/1000000000000000) at xr
  change (-1)*x+(9000000000007/9500000000000)-(98999999999927999999999829/1444000000000000000000000000)/(x+(1499999999981/19000000000000))<y at low
  change y<(-2)*x+(25249904999981/19000000000000) at high
  have den : 0<x+(1499999999981/19000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(11/19))
  have root : (1+(1/1000000000000))*((0)*a+(9/38))*((10999999999981/19000000000000)-a) <
      (n-(1/1000000000000))*((10999999999981/19000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(10999999999981/19000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(10999999999981/19000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(0)*a+(9/38) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(0)*a+(9/38) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((10999999999981/19000000000000)-a) < n*((10999999999981/19000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,
        HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [HorizonRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c6 : Cell := ⟨(499994999999001/1000000000000000), (499999999999999/1000000000000000), (-1), (63/76), (-1), (9000000000007/9500000000000), (98999999999927999999999829/1444000000000000000000000000), (1499999999981/19000000000000)⟩

theorem mass6 : ENNReal.ofReal (255683083/100000000000000000000 : ℝ) ≤ volume c6.region := by
  apply le_trans _ (c6.rationalBound (47500009481/10999952499971500) 10 (by norm_num [c6])
    (by norm_num [c6]) (by norm_num [c6]) (by norm_num) (by norm_num) (by norm_num [c6]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c6,series,Finset.sum_range_succ]

theorem include6 (x y : ℝ) (inside : (x,y) ∈ c6.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (499994999999001/1000000000000000) < x at xl
  change x ≤ (499999999999999/1000000000000000) at xr
  change (-1)*x+(9000000000007/9500000000000)-(98999999999927999999999829/1444000000000000000000000000)/(x+(1499999999981/19000000000000))<y at low
  change y<(-1)*x+(63/76) at high
  have den : 0<x+(1499999999981/19000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(11/19))
  have root : (1+(1/1000000000000))*((0)*a+(9/38))*((10999999999981/19000000000000)-a) <
      (n-(1/1000000000000))*((10999999999981/19000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(10999999999981/19000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(10999999999981/19000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(0)*a+(9/38) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(0)*a+(9/38) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((10999999999981/19000000000000)-a) < n*((10999999999981/19000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,HorizonRidgeParameters.Data.a,RefinedRowGeometry.a,HorizonRidgeParameters.Data.n,
        HorizonRidgeParameters.Data.shoulder,HorizonRidgeParameters.Data.h,HorizonRidgeParameters.Data.H,HorizonRidgeParameters.Data.start,HorizonRidgeParameters.Data.T,HorizonRidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [HorizonRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

end
end HorizonCornerCurves
