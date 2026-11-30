import ReciprocalStripArea
import RetunedRidgeBase

/-! Seven exact reciprocal sectors in the zero-tag quadrant. -/
namespace RetunedRidgeCurves
open Set MeasureTheory ReciprocalStripArea RetunedRidgeBase RefinedRowGeometry
noncomputable section

set_option linter.unusedSimpArgs false

def c0 : Cell := ⟨(250000000000001/1000000000000000), (185499999999999361/639000000000000000), (0), (1/2), (1/1000000000000), (639000000001010000000000639/1278000000000000000000000000), (370999999999731999999999361/1278000000000000000000000000000000000000), (51499999999361/639000000000000)⟩

theorem mass0 : ENNReal.ofReal (0 : ℝ) ≤ volume c0.region := by
  simp

theorem include0 (x y : ℝ) (inside : (x,y) ∈ c0.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (250000000000001/1000000000000000) < x at xl
  change x ≤ (185499999999999361/639000000000000000) at xr
  change (1/1000000000000)*x+(639000000001010000000000639/1278000000000000000000000000)-(370999999999731999999999361/1278000000000000000000000000000000000000)/(x+(51499999999361/639000000000000))<y at low
  change y<(0)*x+(1/2) at high
  have den : 0<x+(51499999999361/639000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(371/639))
  have root : (1+(1/1000000000000))*((-1/2)*a+(371/639))*((370999999999361/639000000000000)-a) <
      (n-(1/1000000000000))*((370999999999361/639000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(370999999999361/639000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(370999999999361/639000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(-1/2)*a+(371/639) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(-1/2)*a+(371/639) := by
    apply (min_le_left _ _).trans
    simp only [RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((370999999999361/639000000000000)-a) < n*((370999999999361/639000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,
        RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [RidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c1 : Cell := ⟨(185500000000000639/639000000000000000), (84032499999500052151/249849000000000000000), (0), (1/2), (-1), (1381000000001113/1278000000000000), (29308999999978827999999949519/272214000000000000000000000000), (51499999999361/639000000000000)⟩

theorem mass1 : ENNReal.ofReal (7326930579951/25000000000000000 : ℝ) ≤ volume c1.region := by
  apply le_trans _ (c1.rationalBound (1916999999916633717/32805999999833434000) 8 (by norm_num [c1])
    (by norm_num [c1]) (by norm_num [c1]) (by norm_num) (by norm_num) (by norm_num [c1]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c1,series,Finset.sum_range_succ]

theorem include1 (x y : ℝ) (inside : (x,y) ∈ c1.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (185500000000000639/639000000000000000) < x at xl
  change x ≤ (84032499999500052151/249849000000000000000) at xr
  change (-1)*x+(1381000000001113/1278000000000000)-(29308999999978827999999949519/272214000000000000000000000000)/(x+(51499999999361/639000000000000))<y at low
  change y<(0)*x+(1/2) at high
  have den : 0<x+(51499999999361/639000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(371/639))
  have root : (1+(1/1000000000000))*((0)*a+(79/213))*((370999999999361/639000000000000)-a) <
      (n-(1/1000000000000))*((370999999999361/639000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(370999999999361/639000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(370999999999361/639000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(0)*a+(79/213) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(0)*a+(79/213) := by
    apply ((min_le_right _ _).trans (min_le_left _ _)).trans
    simp only [RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((370999999999361/639000000000000)-a) < n*((370999999999361/639000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,
        RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [RidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c2 : Cell := ⟨(84032499999500551849/249849000000000000000), (252499999999999361/639000000000000000), (0), (1/2), (-2000000000001/1000000000000), (18957711111099979199999972239/11104400000000000000000000000), (24342051999889722005000025033464000159653511/106435674000000000000000000000000000000000000), (51499999999361/639000000000000)⟩

theorem mass2 : ENNReal.ofReal (109982868489161/50000000000000000 : ℝ) ≤ volume c2.region := by
  apply le_trans _ (c2.rationalBound (7347500000249599151/111516499999500302000) 8 (by norm_num [c2])
    (by norm_num [c2]) (by norm_num [c2]) (by norm_num) (by norm_num) (by norm_num [c2]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c2,series,Finset.sum_range_succ]

theorem include2 (x y : ℝ) (inside : (x,y) ∈ c2.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (84032499999500551849/249849000000000000000) < x at xl
  change x ≤ (252499999999999361/639000000000000000) at xr
  change (-2000000000001/1000000000000)*x+(18957711111099979199999972239/11104400000000000000000000000)-(24342051999889722005000025033464000159653511/106435674000000000000000000000000000000000000)/(x+(51499999999361/639000000000000))<y at low
  change y<(0)*x+(1/2) at high
  have den : 0<x+(51499999999361/639000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(371/639))
  have root : (1+(1/1000000000000))*((1/2)*a+(25887499999750151/124924500000000000))*((370999999999361/639000000000000)-a) <
      (n-(1/1000000000000))*((370999999999361/639000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(370999999999361/639000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(370999999999361/639000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(1/2)*a+(25887499999750151/124924500000000000) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(1/2)*a+(25887499999750151/124924500000000000) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((370999999999361/639000000000000)-a) < n*((370999999999361/639000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,
        RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [RidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c3 : Cell := ⟨(252500000000000639/639000000000000000), (104478499999749901151/249849000000000000000), (-1), (572/639), (-2000000000001/1000000000000), (18957711111099979199999972239/11104400000000000000000000000), (24342051999889722005000025033464000159653511/106435674000000000000000000000000000000000000), (51499999999361/639000000000000)⟩

theorem mass3 : ENNReal.ofReal (147404923740851/100000000000000000 : ℝ) ≤ volume c3.region := by
  apply le_trans _ (c3.rationalBound (2875499999874825651/121739499999625226500) 8 (by norm_num [c3])
    (by norm_num [c3]) (by norm_num [c3]) (by norm_num) (by norm_num) (by norm_num [c3]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c3,series,Finset.sum_range_succ]

theorem include3 (x y : ℝ) (inside : (x,y) ∈ c3.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (252500000000000639/639000000000000000) < x at xl
  change x ≤ (104478499999749901151/249849000000000000000) at xr
  change (-2000000000001/1000000000000)*x+(18957711111099979199999972239/11104400000000000000000000000)-(24342051999889722005000025033464000159653511/106435674000000000000000000000000000000000000)/(x+(51499999999361/639000000000000))<y at low
  change y<(-1)*x+(572/639) at high
  have den : 0<x+(51499999999361/639000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(371/639))
  have root : (1+(1/1000000000000))*((1/2)*a+(25887499999750151/124924500000000000))*((370999999999361/639000000000000)-a) <
      (n-(1/1000000000000))*((370999999999361/639000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(370999999999361/639000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(370999999999361/639000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(1/2)*a+(25887499999750151/124924500000000000) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(1/2)*a+(25887499999750151/124924500000000000) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((370999999999361/639000000000000)-a) < n*((370999999999361/639000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,
        RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [RidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c4 : Cell := ⟨(104478499999750400849/249849000000000000000), (116289999999500052151/249849000000000000000), (-2), (328130499999750151/249849000000000000), (-2000000000001/1000000000000), (18957711111099979199999972239/11104400000000000000000000000), (24342051999889722005000025033464000159653511/106435674000000000000000000000000000000000000), (51499999999361/639000000000000)⟩

theorem mass4 : ENNReal.ofReal (2610821324317/1250000000000000 : ℝ) ≤ volume c4.region := by
  apply le_trans _ (c4.rationalBound (5905749999874825651/130520749999375377500) 8 (by norm_num [c4])
    (by norm_num [c4]) (by norm_num [c4]) (by norm_num) (by norm_num) (by norm_num [c4]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c4,series,Finset.sum_range_succ]

theorem include4 (x y : ℝ) (inside : (x,y) ∈ c4.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (104478499999750400849/249849000000000000000) < x at xl
  change x ≤ (116289999999500052151/249849000000000000000) at xr
  change (-2000000000001/1000000000000)*x+(18957711111099979199999972239/11104400000000000000000000000)-(24342051999889722005000025033464000159653511/106435674000000000000000000000000000000000000)/(x+(51499999999361/639000000000000))<y at low
  change y<(-2)*x+(328130499999750151/249849000000000000) at high
  have den : 0<x+(51499999999361/639000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(371/639))
  have root : (1+(1/1000000000000))*((1/2)*a+(25887499999750151/124924500000000000))*((370999999999361/639000000000000)-a) <
      (n-(1/1000000000000))*((370999999999361/639000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(370999999999361/639000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(370999999999361/639000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(1/2)*a+(25887499999750151/124924500000000000) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(1/2)*a+(25887499999750151/124924500000000000) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((370999999999361/639000000000000)-a) < n*((370999999999361/639000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,
        RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [RidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c5 : Cell := ⟨(116289999999500551849/249849000000000000000), (120607249999749901151/249849000000000000000), (-2), (328130499999750151/249849000000000000), (-1), (304000000000237/319500000000000), (38212999999972395999999934183/544428000000000000000000000000), (51499999999361/639000000000000)⟩

theorem mass5 : ENNReal.ofReal (24707963836213/100000000000000000 : ℝ) ≤ volume c5.region := by
  apply le_trans _ (c5.rationalBound (2158625000124674651/138585124999375377500) 8 (by norm_num [c5])
    (by norm_num [c5]) (by norm_num [c5]) (by norm_num) (by norm_num) (by norm_num [c5]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c5,series,Finset.sum_range_succ]

theorem include5 (x y : ℝ) (inside : (x,y) ∈ c5.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (116289999999500551849/249849000000000000000) < x at xl
  change x ≤ (120607249999749901151/249849000000000000000) at xr
  change (-1)*x+(304000000000237/319500000000000)-(38212999999972395999999934183/544428000000000000000000000000)/(x+(51499999999361/639000000000000))<y at low
  change y<(-2)*x+(328130499999750151/249849000000000000) at high
  have den : 0<x+(51499999999361/639000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(371/639))
  have root : (1+(1/1000000000000))*((0)*a+(103/426))*((370999999999361/639000000000000)-a) <
      (n-(1/1000000000000))*((370999999999361/639000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(370999999999361/639000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(370999999999361/639000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(0)*a+(103/426) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(0)*a+(103/426) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((370999999999361/639000000000000)-a) < n*((370999999999361/639000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,
        RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [RidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

def c6 : Cell := ⟨(120607249999750400849/249849000000000000000), (499999999999999/1000000000000000), (-1), (2123/2556), (-1), (304000000000237/319500000000000), (38212999999972395999999934183/544428000000000000000000000000), (51499999999361/639000000000000)⟩

theorem mass6 : ENNReal.ofReal (792901823017/25000000000000000 : ℝ) ≤ volume c6.region := by
  apply le_trans _ (c6.rationalBound (2158625000124674651/142902374999625226500) 8 (by norm_num [c6])
    (by norm_num [c6]) (by norm_num [c6]) (by norm_num) (by norm_num) (by norm_num [c6]))
  apply ENNReal.ofReal_le_ofReal
  norm_num [c6,series,Finset.sum_range_succ]

theorem include6 (x y : ℝ) (inside : (x,y) ∈ c6.region) :
    params.tile params.scorePatch (x,y) ∧ x<1/2 ∧ y<1/2 := by
  rcases inside with ⟨⟨xl,xr⟩,low,high⟩
  change (120607249999750400849/249849000000000000000) < x at xl
  change x ≤ (499999999999999/1000000000000000) at xr
  change (-1)*x+(304000000000237/319500000000000)-(38212999999972395999999934183/544428000000000000000000000000)/(x+(51499999999361/639000000000000))<y at low
  change y<(-1)*x+(2123/2556) at high
  have den : 0<x+(51499999999361/639000000000000) := by linarith only [xl]
  have mt := mul_lt_mul_of_pos_right low den
  rw [sub_mul,div_mul_cancel₀ _ den.ne'] at mt
  let a : ℝ := 1-2*x
  let n : ℝ := 2*x+2*y-(2-(371/639))
  have root : (1+(1/1000000000000))*((0)*a+(103/426))*((370999999999361/639000000000000)-a) <
      (n-(1/1000000000000))*((370999999999361/639000000000000)-a/2) := by
    dsimp [a,n]
    nlinarith only [mt]
  have dpos : 0<(370999999999361/639000000000000)-a/2 := by dsimp [a]; linarith only [xl]
  have apos : 0≤(370999999999361/639000000000000)-a := by dsimp [a]; linarith only [xl]
  have fpos : 0≤(0)*a+(103/426) := by dsimp [a]; linarith only [xl,xr]
  have nn : (1/1000000000000)<n := by
    by_contra! hn
    have npos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) dpos.le
    have lhs := mul_nonneg (mul_nonneg (show 0≤(1:ℝ)+(1/1000000000000) by norm_num) fpos) apos
    linarith
  have roofbound : params.roof (a/2)≤(0)*a+(103/426) := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    simp only [RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params,max_le_iff]
    dsimp [a]
    constructor <;> linarith only [xl,xr]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left roofbound (show 0≤(1:ℝ)+(1/1000000000000) by norm_num)) apos
  have hroot : (1+(1/1000000000000))*params.roof (a/2)*((370999999999361/639000000000000)-a) < n*((370999999999361/639000000000000)-a/2) := by
    have ee := mul_nonneg (show 0≤(1/1000000000000 : ℝ) by norm_num) dpos.le
    nlinarith only [root,hs,ee]
  refine ⟨Or.inr ⟨(2*x,2*y),0,0,⟨?_,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;>
      (try dsimp [RefinedRowGeometry.unitOpen,RidgeParameters.Data.a,RefinedRowGeometry.a,RidgeParameters.Data.n,
        RidgeParameters.Data.shoulder,RidgeParameters.Data.h,RidgeParameters.Data.H,RidgeParameters.Data.start,RidgeParameters.Data.T,RidgeParameters.Data.V,params]) <;>
      dsimp [a,n] at nn <;> repeat' first | apply And.intro | linarith only [xl,xr,nn,high]
  · change (1+(1/1000000000000))*params.roof (a/2)*(params.C-a)<n*(params.C-a/2)
    convert hroot using 1 <;> norm_num [RidgeParameters.Data.C,params]
  · ext <;> simp [RefinedRowGeometry.lift]
  · linarith only [xr]
  · linarith only [xl,xr,high]

end
end RetunedRidgeCurves
