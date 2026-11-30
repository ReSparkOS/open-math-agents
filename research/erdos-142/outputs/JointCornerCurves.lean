import ReciprocalStripArea
import JointCornerBase

/-! Six exact cropped reciprocal sectors in the zero-tag quadrant. -/
namespace JointCornerCurves
open Set MeasureTheory ReciprocalStripArea JointCornerBase RefinedRowGeometry
noncomputable section

set_option linter.unusedSimpArgs false

def c1 : Cell := ⟨(1269/4240), (6297799999962775397/18603000000000000000), (0), (1/2), (-1), (571000000000459/530000000000000), (2968199999997827199999994859/28090000000000000000000000000), (4099999999947/53000000000000)⟩

theorem mass1 : ENNReal.ofReal (33073560246539259/100000000000000000000 : ℝ) ≤ volume c1.region := by
  apply le_trans _ (c1.rationalBound (730062499962775397/14743737499925569397) 10 (by norm_num [c1])
    (by norm_num [c1]) (by norm_num [c1]) (by norm_num) (by norm_num) (by norm_num [c1]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c1,series,Finset.sum_range_succ]

theorem include1 (x y : ℝ) (inside : (x,y) ∈ c1.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (1269/4240) < x at xl
  change x ≤ (6297799999962775397/18603000000000000000) at xr
  change (-1)*x+(571000000000459/530000000000000)-(2968199999997827199999994859/28090000000000000000000000000)/(x+(4099999999947/53000000000000))<y at low
  change y<(0)*x+(1/2) at high
  have den : 0<x+(4099999999947/53000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(153/265))
  have root : (1+(1/1000000000000))*((0)*a+(97/265))*((30599999999947/53000000000000)-a) <
      (n-(1/1000000000000))*((30599999999947/53000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(30599999999947/53000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(30599999999947/53000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(0)*a+(97/265) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(0)*a+(97/265) := by
    apply ((min_le_right _ _).trans (min_le_left _ _)).trans
    simp only [JointRidgeParameters.Data.shoulder,JointRidgeParameters.Data.h,JointRidgeParameters.Data.H,JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((30599999999947/53000000000000)-a) < n*((30599999999947/53000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,
        JointRidgeParameters.Data.shoulder,JointRidgeParameters.Data.h,JointRidgeParameters.Data.H,JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [JointRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c2 : Cell := ⟨(6297799999962812603/18603000000000000000), (20899999999999947/53000000000000000), (0), (1/2), (-2000000000001/1000000000000), (12684079999992508599999981397/7441200000000000000000000000), (445116779997966407480000479167700002957877/1971918000000000000000000000000000000000000), (4099999999947/53000000000000)⟩

theorem mass2 : ENNReal.ofReal (104916389014959207/50000000000000000000 : ℝ) ≤ volume c2.region := by
  apply le_trans _ (c2.rationalBound (519050000018584397/8255949999962794000) 10 (by norm_num [c2])
    (by norm_num [c2]) (by norm_num [c2]) (by norm_num) (by norm_num) (by norm_num [c2]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c2,series,Finset.sum_range_succ]

theorem include2 (x y : ℝ) (inside : (x,y) ∈ c2.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (6297799999962812603/18603000000000000000) < x at xl
  change x ≤ (20899999999999947/53000000000000000) at xr
  change (-2000000000001/1000000000000)*x+(12684079999992508599999981397/7441200000000000000000000000)-(445116779997966407480000479167700002957877/1971918000000000000000000000000000000000000)/(x+(4099999999947/53000000000000))<y at low
  change y<(0)*x+(1/2) at high
  have den : 0<x+(4099999999947/53000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(153/265))
  have root : (1+(1/1000000000000))*((1/2)*a+(1902849999981397/9301500000000000))*((30599999999947/53000000000000)-a) <
      (n-(1/1000000000000))*((30599999999947/53000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(30599999999947/53000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(30599999999947/53000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(1/2)*a+(1902849999981397/9301500000000000) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(1/2)*a+(1902849999981397/9301500000000000) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [JointRidgeParameters.Data.shoulder,JointRidgeParameters.Data.h,JointRidgeParameters.Data.H,JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((30599999999947/53000000000000)-a) < n*((30599999999947/53000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,
        JointRidgeParameters.Data.shoulder,JointRidgeParameters.Data.h,JointRidgeParameters.Data.H,JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [JointRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c3 : Cell := ⟨(20900000000000053/53000000000000000), (7799649999981378397/18603000000000000000), (-1), (237/265), (-2000000000001/1000000000000), (12684079999992508599999981397/7441200000000000000000000000), (445116779997966407480000479167700002957877/1971918000000000000000000000000000000000000), (4099999999947/53000000000000)⟩

theorem mass3 : ENNReal.ofReal (156790608668100633/100000000000000000000 : ℝ) ≤ volume c3.region := by
  apply le_trans _ (c3.rationalBound (231874999990679897/9006874999972095500) 10 (by norm_num [c3])
    (by norm_num [c3]) (by norm_num [c3]) (by norm_num) (by norm_num) (by norm_num [c3]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c3,series,Finset.sum_range_succ]

theorem include3 (x y : ℝ) (inside : (x,y) ∈ c3.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (20900000000000053/53000000000000000) < x at xl
  change x ≤ (7799649999981378397/18603000000000000000) at xr
  change (-2000000000001/1000000000000)*x+(12684079999992508599999981397/7441200000000000000000000000)-(445116779997966407480000479167700002957877/1971918000000000000000000000000000000000000)/(x+(4099999999947/53000000000000))<y at low
  change y<(-1)*x+(237/265) at high
  have den : 0<x+(4099999999947/53000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(153/265))
  have root : (1+(1/1000000000000))*((1/2)*a+(1902849999981397/9301500000000000))*((30599999999947/53000000000000)-a) <
      (n-(1/1000000000000))*((30599999999947/53000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(30599999999947/53000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(30599999999947/53000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(1/2)*a+(1902849999981397/9301500000000000) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(1/2)*a+(1902849999981397/9301500000000000) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [JointRidgeParameters.Data.shoulder,JointRidgeParameters.Data.h,JointRidgeParameters.Data.H,JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((30599999999947/53000000000000)-a) < n*((30599999999947/53000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,
        JointRidgeParameters.Data.shoulder,JointRidgeParameters.Data.h,JointRidgeParameters.Data.H,JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [JointRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c4 : Cell := ⟨(7799649999981415603/18603000000000000000), (8789899999962775397/18603000000000000000), (-2), (24437049999981397/18603000000000000), (-2000000000001/1000000000000), (12684079999992508599999981397/7441200000000000000000000000), (445116779997966407480000479167700002957877/1971918000000000000000000000000000000000000), (4099999999947/53000000000000)⟩

theorem mass4 : ENNReal.ofReal (217225357847130827/100000000000000000000 : ℝ) ≤ volume c4.region := by
  apply le_trans _ (c4.rationalBound (495124999990679897/9733874999953492500) 10 (by norm_num [c4])
    (by norm_num [c4]) (by norm_num [c4]) (by norm_num) (by norm_num) (by norm_num [c4]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c4,series,Finset.sum_range_succ]

theorem include4 (x y : ℝ) (inside : (x,y) ∈ c4.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (7799649999981415603/18603000000000000000) < x at xl
  change x ≤ (8789899999962775397/18603000000000000000) at xr
  change (-2000000000001/1000000000000)*x+(12684079999992508599999981397/7441200000000000000000000000)-(445116779997966407480000479167700002957877/1971918000000000000000000000000000000000000)/(x+(4099999999947/53000000000000))<y at low
  change y<(-2)*x+(24437049999981397/18603000000000000) at high
  have den : 0<x+(4099999999947/53000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(153/265))
  have root : (1+(1/1000000000000))*((1/2)*a+(1902849999981397/9301500000000000))*((30599999999947/53000000000000)-a) <
      (n-(1/1000000000000))*((30599999999947/53000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(30599999999947/53000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(30599999999947/53000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(1/2)*a+(1902849999981397/9301500000000000) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(1/2)*a+(1902849999981397/9301500000000000) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [JointRidgeParameters.Data.shoulder,JointRidgeParameters.Data.h,JointRidgeParameters.Data.H,JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((30599999999947/53000000000000)-a) < n*((30599999999947/53000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,
        JointRidgeParameters.Data.shoulder,JointRidgeParameters.Data.h,JointRidgeParameters.Data.H,JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [JointRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c5 : Cell := ⟨(8789899999962812603/18603000000000000000), (9045699999981378397/18603000000000000000), (-2), (24437049999981397/18603000000000000), (-1), (125000000000097/132500000000000), (3763799999997244799999993481/56180000000000000000000000000), (4099999999947/53000000000000)⟩

theorem mass5 : ENNReal.ofReal (3074685423233849/20000000000000000000 : ℝ) ≤ volume c5.region := by
  apply le_trans _ (c5.rationalBound (127900000009282897/10356899999953492500) 10 (by norm_num [c5])
    (by norm_num [c5]) (by norm_num [c5]) (by norm_num) (by norm_num) (by norm_num [c5]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c5,series,Finset.sum_range_succ]

theorem include5 (x y : ℝ) (inside : (x,y) ∈ c5.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (8789899999962812603/18603000000000000000) < x at xl
  change x ≤ (9045699999981378397/18603000000000000000) at xr
  change (-1)*x+(125000000000097/132500000000000)-(3763799999997244799999993481/56180000000000000000000000000)/(x+(4099999999947/53000000000000))<y at low
  change y<(-2)*x+(24437049999981397/18603000000000000) at high
  have den : 0<x+(4099999999947/53000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(153/265))
  have root : (1+(1/1000000000000))*((0)*a+(123/530))*((30599999999947/53000000000000)-a) <
      (n-(1/1000000000000))*((30599999999947/53000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(30599999999947/53000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(30599999999947/53000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(0)*a+(123/530) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(0)*a+(123/530) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [JointRidgeParameters.Data.shoulder,JointRidgeParameters.Data.h,JointRidgeParameters.Data.H,JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((30599999999947/53000000000000)-a) < n*((30599999999947/53000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,
        JointRidgeParameters.Data.shoulder,JointRidgeParameters.Data.h,JointRidgeParameters.Data.H,JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [JointRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c6 : Cell := ⟨(9045699999981415603/18603000000000000000), (499999999999999/1000000000000000), (-1), (877/1060), (-1), (125000000000097/132500000000000), (3763799999997244799999993481/56180000000000000000000000000), (4099999999947/53000000000000)⟩

theorem mass6 : ENNReal.ofReal (1930739598823967/100000000000000000000 : ℝ) ≤ volume c6.region := by
  apply le_trans _ (c6.rationalBound (127900000009282897/10612699999972095500) 10 (by norm_num [c6])
    (by norm_num [c6]) (by norm_num [c6]) (by norm_num) (by norm_num) (by norm_num [c6]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c6,series,Finset.sum_range_succ]

theorem include6 (x y : ℝ) (inside : (x,y) ∈ c6.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (9045699999981415603/18603000000000000000) < x at xl
  change x ≤ (499999999999999/1000000000000000) at xr
  change (-1)*x+(125000000000097/132500000000000)-(3763799999997244799999993481/56180000000000000000000000000)/(x+(4099999999947/53000000000000))<y at low
  change y<(-1)*x+(877/1060) at high
  have den : 0<x+(4099999999947/53000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(153/265))
  have root : (1+(1/1000000000000))*((0)*a+(123/530))*((30599999999947/53000000000000)-a) <
      (n-(1/1000000000000))*((30599999999947/53000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(30599999999947/53000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(30599999999947/53000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(0)*a+(123/530) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(0)*a+(123/530) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [JointRidgeParameters.Data.shoulder,JointRidgeParameters.Data.h,JointRidgeParameters.Data.H,JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((30599999999947/53000000000000)-a) < n*((30599999999947/53000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,JointRidgeParameters.Data.a,RefinedRowGeometry.a,JointRidgeParameters.Data.n,
        JointRidgeParameters.Data.shoulder,JointRidgeParameters.Data.h,JointRidgeParameters.Data.H,JointRidgeParameters.Data.start,JointRidgeParameters.Data.T,JointRidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [JointRidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

end
end JointCornerCurves
