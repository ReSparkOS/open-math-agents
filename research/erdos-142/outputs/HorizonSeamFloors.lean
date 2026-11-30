import HorizonCornerMass


/-! Exact supporting planes for every old cell after the tilted bottom cut. -/
namespace HorizonSeamSupport
open RefinedRowGeometry (Pt lift)
open HorizonCornerBase (params)

noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false

def Cell : Fin 12 → Pt → Prop
  | 0,p => ((1/2 : ℝ) ≤ p.1 ∧ p.1 ≤ (1 : ℝ)) ∧ ((0 : ℝ) ≤ p.2 ∧ p.2 ≤ (11/19 : ℝ)) ∧ ((11/19 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (41/38 : ℝ)) ∧ ((2199981/1900000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (79/38 : ℝ))
  | 1,p => ((11000000000057/19000000000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (1 : ℝ)) ∧ ((1500000000019/19000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (249999999999/500000000000 : ℝ)) ∧ ((20500000000019/19000000000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (23/19 : ℝ)) ∧ ((7875000000019/4750000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (42/19 : ℝ))
  | 2,p => ((5499999999981/19000000000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (1/2 : ℝ)) ∧ ((11000000000019/19000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (17500000000019/19000000000000 : ℝ)) ∧ ((20500000000019/19000000000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (23/19 : ℝ)) ∧ ((1499999999999/1000000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (65/38 : ℝ))
  | 3,p => ((3/4 : ℝ) ≤ p.1 ∧ p.1 ≤ (1 : ℝ)) ∧ ((8000000000019/38000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((46000000000019/38000000000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (101/76 : ℝ)) ∧ ((74500000000019/38000000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (177/76 : ℝ))
  | 4,p => ((63/76 : ℝ) ≤ p.1 ∧ p.1 ≤ (999994999999/1000000000000 : ℝ)) ∧ ((6250095000019/19000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((101/76 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (53/38 : ℝ)) ∧ ((41/19 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (44249904999981/19000000000000 : ℝ))
  | 5,p => ((1/4 : ℝ) ≤ p.1 ∧ p.1 ≤ (1/2 : ℝ)) ∧ ((27000000000019/38000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1 : ℝ)) ∧ ((46000000000019/38000000000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (101/76 : ℝ)) ∧ ((2999800000001/2000000000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (139/76 : ℝ))
  | 6,p => ((25/76 : ℝ) ≤ p.1 ∧ p.1 ≤ (499994999999/1000000000000 : ℝ)) ∧ ((15750095000019/19000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1 : ℝ)) ∧ ((101/76 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (53/38 : ℝ)) ∧ ((63/38 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (34749904999981/19000000000000 : ℝ))
  | 7,p => ((131/380 : ℝ) ≤ p.1 ∧ p.1 ≤ (1/2 : ℝ)) ∧ ((8/25 : ℝ) ≤ p.2 ∧ p.2 ≤ (46/95 : ℝ)) ∧ ((41/50 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (63/76 : ℝ)) ∧ ((2213/1900 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (101/76 : ℝ))
  | 8,p => ((131/380 : ℝ) ≤ p.1 ∧ p.1 ≤ (499994999999/1000000000000 : ℝ)) ∧ ((6250095000019/19000000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((63/76 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (17/19 : ℝ)) ∧ ((223/190 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (25249904999981/19000000000000 : ℝ))
  | 9,p => ((1500000019/3800000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (321/760 : ℝ)) ∧ ((1795000019/3800000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((3400000019/3800000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (138995820000019/152000000000000 : ℝ)) ∧ ((2450000019/1900000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (100995820000019/76000000000000 : ℝ))
  | 10,p => ((1500000019/3800000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (321/760 : ℝ)) ∧ ((3695000019/3800000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1 : ℝ)) ∧ ((5300000019/3800000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (214995820000019/152000000000000 : ℝ)) ∧ ((3400000019/1900000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (138995820000019/76000000000000 : ℝ))
  | 11,p => ((3400000019/3800000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (701/760 : ℝ)) ∧ ((1795000019/3800000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (1/2 : ℝ)) ∧ ((5300000019/3800000000 : ℝ) ≤ (p.1+p.2) ∧ (p.1+p.2) ≤ (214995820000019/152000000000000 : ℝ)) ∧ ((4350000019/1900000000 : ℝ) ≤ (2*p.1+p.2) ∧ (2*p.1+p.2) ≤ (176995820000019/76000000000000 : ℝ))

private theorem quadratic_min {a b c l r x : ℝ} (conc : a≤0) (left : l≤x) (right : x≤r)
    (hl : 0<a*l^2+b*l+c) (hr : 0<a*r^2+b*r+c) : 0<a*x^2+b*x+c := by
  by_cases h : 0≤a*(x+l)+b
  · have t := mul_nonneg (sub_nonneg.mpr left) h
    nlinarith only [t,hl]
  · have t := mul_nonpos_of_nonpos_of_nonneg conc (sub_nonneg.mpr (left.trans right))
    have g : a*(x+r)+b≤0 := by nlinarith only [t,not_le.mp h]
    have w := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr right) g
    nlinarith only [w,hr]

private theorem curve_floor (c : ReciprocalStripArea.Cell) {p : Pt} (mem : p∈c.region)
    (conc : c.m+1≤0) (den : 0<c.l+c.p)
    (l : 0<(c.m+1)*c.l^2+((c.m+1)*c.p+c.b-41/50)*c.l+(c.b-41/50)*c.p-c.g)
    (r : 0<(c.m+1)*c.r^2+((c.m+1)*c.p+c.b-41/50)*c.r+(c.b-41/50)*c.p-c.g) :
    41/50<p.1+p.2 := by
  obtain ⟨⟨xl,xr⟩,yl,_⟩ := mem
  have t := quadratic_min (a:=c.m+1) (b:=(c.m+1)*c.p+c.b-41/50) (c:=(c.b-41/50)*c.p-c.g) conc xl.le xr (by linarith only [l]) (by linarith only [r])
  have positive : 0<p.1+c.p := by linarith only [xl,den]
  have div : c.g/(p.1+c.p)<(c.m+1)*p.1+c.b-41/50 := (div_lt_iff₀ positive).2 (by nlinarith only [t])
  change c.m*p.1+c.b-c.g/(p.1+c.p)<p.2 at yl
  linarith only [yl,div]

theorem low_or {p : Pt} (hp : p∈HorizonCornerMass.oldWitness) :
    1/2<p.1 ∨ 1/2<p.2 ∨ 41/50<p.1+p.2 := by
  rcases hp with hb|hc
  · rcases HorizonCornerBase.base_half p hb with x|y
    · exact Or.inl x
    · exact Or.inr (Or.inl y)
  · apply Or.inr ∘ Or.inr
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hc
    apply curve_floor (HorizonCornerMass.sector i) hi
    all_goals fin_cases i <;>
      norm_num [HorizonCornerMass.sector,HorizonCornerCurves.c1,HorizonCornerCurves.c2,
        HorizonCornerCurves.c3,HorizonCornerCurves.c4,HorizonCornerCurves.c5,HorizonCornerCurves.c6]


#print axioms low_or
end
end HorizonSeamSupport
