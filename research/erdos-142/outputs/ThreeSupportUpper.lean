import ThreeSupportOld
import ParametricSlantMixed

/-! The physical upper-odd rank test for all three support lines. -/
namespace ThreeSupportUpper
open RefinedRowGeometry (Pt unitOpen ModRow lift)
noncomputable section

def a (w : Pt) : ℝ := 1-w.1
def n (w : Pt) : ℝ := w.1+w.2-18/13

private def U (r : ℝ) : ℝ := min (25188265/49970761+(98332416/49970761)*r) (min (21039761/38427601+(43703296/38427601)*r) (1241125/2076481+(1536444/2076481)*r))

private theorem half (r : ℝ) (hr : 0≤r) : 1/2≤U r := by
  unfold U
  exact le_min (by linarith only [hr]) (le_min (by linarith only [hr]) (by linarith only [hr]))

private theorem major (r : ℝ) (hr : 0≤r) :
    ((8/13:ℝ)-1/2-1/98)+r≤(2*(8/13-1/2-1/98)+r)*U r := by
  have h1 : ((8/13:ℝ)-1/2-1/98)+r≤(2*(8/13-1/2-1/98)+r)*(25188265/49970761+(98332416/49970761)*r) := by
    apply ParametricSlantUpper.tangent_majorizes (t:=(1/48:ℝ)) <;> first | exact hr | norm_num
  have h2 : ((8/13:ℝ)-1/2-1/98)+r≤(2*(8/13-1/2-1/98)+r)*(21039761/38427601+(43703296/38427601)*r) := by
    apply ParametricSlantUpper.tangent_majorizes (t:=(3/32:ℝ)) <;> first | exact hr | norm_num
  have h3 : ((8/13:ℝ)-1/2-1/98)+r≤(2*(8/13-1/2-1/98)+r)*(1241125/2076481+(1536444/2076481)*r) := by
    apply ParametricSlantUpper.tangent_majorizes (t:=(1/6:ℝ)) <;> first | exact hr | norm_num
  simp only [U,min_def]
  split_ifs <;> assumption

private theorem wall (s : ℝ) : (1/98)*U (2*(31/26-s)) ≤ ThreeSupportOld.tau s := by
  let r := 2*(31/26-s)
  have ht₁ : U r ≤ (25188265/49970761+(98332416/49970761)*r) := min_le_left _ _
  have ht₂ : U r ≤ (21039761/38427601+(43703296/38427601)*r) := (min_le_right _ _).trans (min_le_left _ _)
  have ht₃ : U r ≤ (1241125/2076481+(1536444/2076481)*r) := (min_le_right _ _).trans (min_le_right _ _)
  unfold r at ht₁ ht₂ ht₃
  unfold ThreeSupportOld.tau
  refine le_min ?_ (le_min ?_ ?_)
  all_goals linarith only [ht₁,ht₂,ht₃]

/-- Only the strip box, odd endpoint tag, upper old level and physical row
remain as inputs. The proof covers every pair of middle tags. -/
theorem root {ε : ℝ} {p e m : Pt} {i j u v : ℤ} (ep : 0≤ε) (hp : ThreeSupportOld.P ε p)
    (upper : 23/21<p.1+p.2) (eu : unitOpen e) (mu : unitOpen m)
    (ea : a e<1/2) (ma : a m<1/2)
    (en : 0≤n e) (mn : 0≤n m) (mN : n m≤1/2)
    (odd : (i=1 ∧ j=0) ∨ (i=0 ∧ j=1))
    (row : ModRow p (lift m u v) (lift e i j)) :
    n m*(771/1274-a e)≤n e*(771/1274-a m) := by
  have eqn (w : Pt) : ParametricSlantMixed.level (8/13) w=n w := by
    unfold ParametricSlantMixed.level n; ring
  have gain := ParametricSlantMixed.upper_root (F:=ThreeSupportOld.frame) (L:=8/13) (ξ:=1/98)
    (by change 2*(31/26:ℝ)=3-8/13; norm_num) (by change 1≤(23/21:ℝ); norm_num)
    (by norm_num) (by norm_num) ep (ThreeSupportOld.toFrame hp) upper eu mu ea ma
    (by rwa [eqn]) (by rwa [eqn]) (by rwa [eqn]) odd row half major (wall _)
  rw [eqn,eqn,show (8/13:ℝ)-1/98=771/1274 by norm_num] at gain
  exact gain

#print axioms root
end
end ThreeSupportUpper
