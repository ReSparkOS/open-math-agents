import ParametricSlantOld

/-! One parameter box covers both the original flat wall and its improved
nearby displacement. The original height theorem applies uniformly. -/
namespace HorizonRidgeParameters
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open RefinedTileHeight (chord)
noncomputable section

structure Data where
  L : ℝ
  e : ℝ
  δ : ℝ
  Llo : 577/1000≤L
  Lhi : L≤7/12
  epos : 0<e
  ehi : e≤1/100000000
  δlo : 11/250≤δ
  δhi : δ≤2/25

namespace Data
variable (f : Data)

def T : ℝ := f.L-1/2
def h : ℝ := 3*f.L-3/2
def D : ℝ := 2-3*f.L
def V : ℝ := 1-3*f.L/2
def H : ℝ := f.h+f.V
def K : ℝ := (f.H-f.D)/2
def start : ℝ := f.T+2*f.e-f.δ
def C0 : ℝ := f.L-2*f.e
def C : ℝ := f.L-f.e
def n (w : Pt) : ℝ := w.1+w.2-(2-f.L)
abbrev a := RefinedRowGeometry.a
def b (w : Pt) : ℝ := 1-w.2

def P (p : Pt) : Prop := unitOpen p ∧ p.1+p.2<(3-f.L)/2 ∧
 ((1/2<p.1 ∧ f.L<p.1+p.2 ∧ p.1+p.2<f.L+1/2 ∧ f.δ<p.1-1/2+(p.1+p.2-f.L)) ∨
  (1/2<p.1 ∧ p.2<1/2-2*f.e ∧ f.L+1/2+f.e<p.1+p.2) ∨
  (p.1<1/2 ∧ 1/2<p.2 ∧ f.L+1/2+f.e<p.1+p.2 ∧ 3/2+f.e-2*f.e<2*p.1+p.2))

def strip (w : Pt) : Prop := unitOpen w ∧ f.e<f.n w ∧ f.n w<f.H ∧ a w<1/2 ∧
  (f.n w<f.h ∨ f.n w-f.h+f.start<a w)
def Q (patch : Pt → Prop) (w : Pt) (i j : ℤ) : Prop :=
  f.strip w ∧ ((i=1 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=0 ∧ j=0 ∧ patch w))
def tile (patch : Pt → Prop) (p : Pt) : Prop :=
  f.P p ∨ ∃ w i j, f.Q patch w i j ∧ p=lift w i j
def shoulder (x : ℝ) : ℝ := max f.h (f.h+x-f.start)
def roof (x : ℝ) : ℝ := min (f.L-x) (min f.H (f.shoulder x))
def scorePatch (w : Pt) : Prop :=
  (1+f.e)*f.roof (a w/2)*(f.C-a w)<f.n w*(f.C-a w/2)

theorem measurable_P : MeasurableSet {p : Pt | f.P p} := by
  simp only [P,RefinedRowGeometry.unitOpen,Set.ofPred_and,Set.ofPred_or]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.union
  all_goals apply measurableSet_lt <;> fun_prop
theorem measurable_strip : MeasurableSet {w : Pt | f.strip w} := by
  simp only [strip,unitOpen,n,a,RefinedRowGeometry.a,Set.ofPred_and,Set.ofPred_or]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.union
  all_goals apply measurableSet_lt <;> fun_prop
theorem measurable_scorePatch : MeasurableSet {w : Pt | f.scorePatch w} := by
  unfold scorePatch roof shoulder n a RefinedRowGeometry.a
  apply measurableSet_lt <;> fun_prop

def oldFrame : ParametricSlantOld.Frame where
  A:=f.L
  B:=f.L+1/2
  c:=(3-f.L)/2
  tau:=fun _ => 2*f.e
  modulus:=1
  modulusPos:=by norm_num
  half:=rfl
  noCarry:=by linarith only [f.Llo]
  wallNonneg:=by intro s _ _; linarith only [f.epos]
  wallCap:=by intro s _ hs; linarith only [hs,f.Llo,f.ehi]
  wallSteps:=by intro s t _ st _; constructor <;> linarith only [st]

theorem toFrame {p : Pt} (h : f.P p) : ParametricSlantOld.P f.oldFrame f.e p := by
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with h|h|h
  · exact Or.inl ⟨h.1,h.2.1,h.2.2.1⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by simpa only [oldFrame,one_mul] using h))
theorem old_bounds (p : Pt) (hp : f.P p) : 0≤ParametricSlantOld.oldHeight f.e p ∧
    ParametricSlantOld.oldHeight f.e p≤ParametricSlantOld.M f.e :=
  ParametricSlantOld.old_bounds p (f.toFrame hp)
theorem old_gain {p q r : Pt} (hp : f.P p) (hq : f.P q) (hr : f.P r) (row : ModRow p q r) :
    chord p r ≤ ParametricSlantOld.oldHeight f.e p+ParametricSlantOld.oldHeight f.e r-
      2*ParametricSlantOld.oldHeight f.e q :=
  ParametricSlantOld.old_gain f.epos (by linarith only [f.ehi]) (f.toFrame hp)
    (f.toFrame hq) (f.toFrame hr) row

theorem lower_guard {t x : ℝ} (tp : 0≤t) (tm : t≤f.K) (xm : x≤1/2) :
    t*(f.C0-(f.start+f.D+2*t-f.h))≤(f.D+2*t)*(f.C0-x) := by
  have dl : 1/4≤f.D := by dsimp [D]; linarith only [f.Lhi]
  have cl : 769/10000≤f.C0-1/2 := by dsimp [C0]; linarith only [f.Llo,f.ehi]
  have kl : t≤1/16 := by dsimp [K,H,h,V,D] at tm; linarith only [tm,f.Lhi]
  have rate : f.C0-(f.start+f.D-f.h)-2*(f.C0-1/2)≤5/12 := by
    dsimp [C0,start,T,D,h]
    linarith only [f.Lhi,f.δhi]
  have const := mul_le_mul cl dl (by norm_num : 0≤(1/4:ℝ))
    (by linarith only [cl] : 0≤f.C0-1/2)
  have rt := mul_le_mul_of_nonneg_right rate tp
  have w := mul_nonneg (by linarith only [tp,dl] : 0≤f.D+2*t) (sub_nonneg.mpr xm)
  nlinarith only [const,rt,w,sq_nonneg (t-1/16),kl]

end Data

def improved : Data where
  L:=18/31
  e:=1/1000000000
  δ:=23/500
  Llo:=by norm_num
  Lhi:=by norm_num
  epos:=by norm_num
  ehi:=by norm_num
  δlo:=by norm_num
  δhi:=by norm_num

#print axioms Data.old_gain
#print axioms Data.lower_guard
#print axioms Data.measurable_scorePatch
end
end HorizonRidgeParameters
