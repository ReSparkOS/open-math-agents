import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import ShiftedCutConstant

/-! Signed area lower bound for an open physical cell with a reciprocal floor.
The rational truncation is uniform in its shape, including empty vertical slices. -/
namespace ReciprocalStripArea
open Set MeasureTheory Real
noncomputable section

structure Cell where
  l : ℝ
  r : ℝ
  u : ℝ
  v : ℝ
  m : ℝ
  b : ℝ
  g : ℝ
  p : ℝ

def Cell.lo (c : Cell) (x : ℝ) := c.m*x+c.b-c.g/(x+c.p)
def Cell.hi (c : Cell) (x : ℝ) := c.u*x+c.v
def Cell.region (c : Cell) := regionBetween c.lo c.hi (Ioc c.l c.r)
def Cell.F (c : Cell) (x : ℝ) :=
  (c.u-c.m)/2*x^2+(c.v-c.b)*x+c.g*log (x+c.p)

theorem Cell.meas (c : Cell) : MeasurableSet c.region := by
  unfold Cell.region Cell.lo Cell.hi
  exact measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioc

theorem Cell.deriv (c : Cell) {x : ℝ} (hx : 0<x+c.p) :
    HasDerivAt c.F (c.hi x-c.lo x) x := by
  have a := (((hasDerivAt_id x).pow 2).const_mul ((c.u-c.m)/2)).add
    ((hasDerivAt_id x).const_mul (c.v-c.b))
  have d := (((hasDerivAt_id x).add_const c.p).log hx.ne').const_mul c.g
  have hd := a.add d
  change HasDerivAt c.F _ x at hd
  convert hd using 1
  simp [Cell.hi,Cell.lo,div_eq_mul_inv]
  ring

theorem Cell.volumeLower (c : Cell) (hlr : c.l≤c.r) (hp : 0<c.l+c.p) :
    ENNReal.ofReal (c.F c.r-c.F c.l) ≤ volume c.region := by
  have ca : ContinuousOn c.lo (Icc c.l c.r) := by
    unfold Cell.lo
    fun_prop (disch := intro x hx; exact (show 0<x+c.p by linarith [hx.1]).ne')
  have cb : Continuous c.hi := by unfold Cell.hi; fun_prop
  have ha : IntegrableOn c.lo (Ioc c.l c.r) volume := ca.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb : IntegrableOn c.hi (Ioc c.l c.r) volume := cb.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let cut (x : ℝ) := min (c.lo x) (c.hi x)
  have cc : ContinuousOn cut (Icc c.l c.r) := by exact ca.inf cb.continuousOn
  have hc : IntegrableOn cut (Ioc c.l c.r) volume := cc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have eqn : c.region = regionBetween cut c.hi (Ioc c.l c.r) := by
    ext ⟨x,y⟩
    change (_ ∧ c.lo x < y ∧ y < c.hi x) ↔ (_ ∧ min (c.lo x) (c.hi x) < y ∧ y < c.hi x)
    simp only [min_lt_iff]
    grind
  have integ : (∫ x in Ioc c.l c.r, (c.hi-c.lo) x) = c.F c.r-c.F c.l := by
    rw [← intervalIntegral.integral_of_le hlr]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le hlr]
      exact fun x hx => c.deriv (by linarith [hx.1])
    · exact (cb.continuousOn.sub ca).intervalIntegrable_of_Icc hlr
  rw [←integ,eqn]
  change _ ≤ (volume.prod volume) _
  rw [volume_regionBetween_eq_integral hc hb measurableSet_Ioc (fun x _ => min_le_right _ _)]
  apply ENNReal.ofReal_le_ofReal
  apply setIntegral_mono_on (hb.sub ha) (hb.sub hc) measurableSet_Ioc
  intro x _
  exact sub_le_sub_left (min_le_left _ _) _

def series (y : ℝ) (d : ℕ) := 2*∑ i ∈ Finset.range d, y^(2*i+1)/(2*i+1)

theorem Cell.rationalBound (c : Cell) (y : ℝ) (d : ℕ) (hlr : c.l≤c.r)
    (hp : 0<c.l+c.p) (hg : 0≤c.g) (hy : 0≤y) (hy' : y<1)
    (eq : (1+y)/(1-y)=(c.r+c.p)/(c.l+c.p)) :
    ENNReal.ofReal ((c.u-c.m)/2*(c.r^2-c.l^2)+(c.v-c.b)*(c.r-c.l)+
      c.g*series y d) ≤ volume c.region := by
  apply le_trans _ (c.volumeLower hlr hp)
  apply ENNReal.ofReal_le_ofReal
  have h := Real.sum_range_le_log_div (x:=y) hy hy' d
  rw [eq,Real.log_div (by linarith : c.r+c.p ≠ 0) hp.ne'] at h
  have cser : series y d ≤ log (c.r+c.p)-log (c.l+c.p) := by
    unfold series
    linarith only [h]
  have use := mul_le_mul_of_nonneg_left cser hg
  unfold Cell.F
  linarith

end
end ReciprocalStripArea

