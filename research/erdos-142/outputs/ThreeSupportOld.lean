import ParametricSlantOld

/-! The three support lines at 1/48, 3/32 and 1/6 at the 13/42, 8/13 cut. -/
namespace ThreeSupportOld
open RefinedRowGeometry (Pt unitOpen ModRow)
open RefinedTileHeight (chord)

noncomputable section

def tau (s : ℝ) : ℝ :=
  min ((1/98)*(25188265/49970761+2*(98332416/49970761)*(31/26-s)))
    (min ((1/98)*(21039761/38427601+2*(43703296/38427601)*(31/26-s)))
      ((1/98)*(1241125/2076481+2*(1536444/2076481)*(31/26-s))))

theorem tau₁ (s : ℝ) : tau s ≤ (1/98)*(25188265/49970761+2*(98332416/49970761)*(31/26-s)) := min_le_left _ _
theorem tau₂ (s : ℝ) : tau s ≤ (1/98)*(21039761/38427601+2*(43703296/38427601)*(31/26-s)) :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem tau₃ (s : ℝ) : tau s ≤ (1/98)*(1241125/2076481+2*(1536444/2076481)*(31/26-s)) :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem measurable_tau : Measurable tau := by unfold tau; fun_prop

theorem tau_nonneg (s : ℝ) (_lo : 23/21<s) (hi : s<31/26) : 0≤tau s := by
  unfold tau
  refine le_min ?_ (le_min ?_ ?_) <;> linarith

private def lineFrame1 : ParametricSlantOld.Frame where
  A := 25/42
  B := 23/21
  c := 31/26
  tau := fun s => (1/98)*(25188265/49970761+2*(98332416/49970761)*(31/26-s))
  modulus := 1
  modulusPos := by norm_num
  half := by norm_num
  noCarry := by norm_num
  wallNonneg := by intro s _ hi; linarith only [hi]
  wallCap := by intro s _ hi; linarith only [hi]
  wallSteps := by intro s t _ st _; constructor <;> linarith only [st]

private def lineFrame2 : ParametricSlantOld.Frame where
  A := 25/42
  B := 23/21
  c := 31/26
  tau := fun s => (1/98)*(21039761/38427601+2*(43703296/38427601)*(31/26-s))
  modulus := 1
  modulusPos := by norm_num
  half := by norm_num
  noCarry := by norm_num
  wallNonneg := by intro s _ hi; linarith only [hi]
  wallCap := by intro s _ hi; linarith only [hi]
  wallSteps := by intro s t _ st _; constructor <;> linarith only [st]

private def lineFrame3 : ParametricSlantOld.Frame where
  A := 25/42
  B := 23/21
  c := 31/26
  tau := fun s => (1/98)*(1241125/2076481+2*(1536444/2076481)*(31/26-s))
  modulus := 1
  modulusPos := by norm_num
  half := by norm_num
  noCarry := by norm_num
  wallNonneg := by intro s _ hi; linarith only [hi]
  wallCap := by intro s _ hi; linarith only [hi]
  wallSteps := by intro s t _ st _; constructor <;> linarith only [st]

def frame : ParametricSlantOld.Frame :=
  ParametricSlantOld.minFrame lineFrame1
    (ParametricSlantOld.minFrame lineFrame2 lineFrame3 rfl rfl rfl) rfl rfl rfl

def oldCases (ε : ℝ) (p : Pt) : Prop :=
  (1/2<p.1 ∧ 25/42<p.1+p.2 ∧ p.1+p.2<23/21) ∨
  (1/2<p.1 ∧ p.2<1/2-tau (p.1+p.2) ∧ 23/21+ε<p.1+p.2) ∨
  (p.1<1/2 ∧ 1/2<p.2 ∧ 23/21+ε<p.1+p.2 ∧ 3/2+ε-tau (p.1+p.2)<2*p.1+p.2)

def P (ε : ℝ) (p : Pt) : Prop :=
  unitOpen p ∧ p.1+p.2<31/26 ∧ oldCases ε p

theorem toFrame {ε : ℝ} {p : Pt} (hp : P ε p) : ParametricSlantOld.P frame ε p := by
  simpa only [P,oldCases,ParametricSlantOld.P,ParametricSlantOld.oldCases,(show frame.A=(25/42:ℝ) from rfl),
    (show frame.B=(23/21:ℝ) from rfl),(show frame.c=(31/26:ℝ) from rfl),
    (show frame.tau=tau from rfl),(show frame.modulus=(1:ℝ) from rfl),one_mul] using hp

theorem unit {ε : ℝ} {p : Pt} (hp : P ε p) : unitOpen p := hp.1

abbrev oldHeight := ParametricSlantOld.oldHeight
abbrev M := ParametricSlantOld.M

theorem old_bounds {ε : ℝ} (p : Pt) (hp : P ε p) :
    0≤oldHeight ε p ∧ oldHeight ε p≤M ε :=
  ParametricSlantOld.old_bounds p (toFrame hp)

theorem old_gain {ε : ℝ} (ep : 0<ε) (eu : ε<1/48) {x y z : Pt} (px : P ε x)
    (py : P ε y) (pz : P ε z) (row : ModRow x y z) :
    chord x z ≤ oldHeight ε x+oldHeight ε z-2*oldHeight ε y :=
  ParametricSlantOld.old_gain ep eu (toFrame px) (toFrame py) (toFrame pz) row

theorem measurable_oldHeight (ε : ℝ) : Measurable (oldHeight ε) :=
  ParametricSlantOld.measurable_oldHeight ε

#print axioms old_gain
#print axioms old_bounds
#print axioms measurable_tau
end
end ThreeSupportOld
