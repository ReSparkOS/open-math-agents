import ZeroTagExtension
import PlanarTileIntegerBound

/-! A single endpoint test permits all zero-tag points passing it to be added
at once, without any subdivision of the plane. -/
namespace FullZeroTagSheet
open RefinedRowGeometry
open RefinedPerspectiveRank (rank)
open SevenScoreReturns (score)
open MeasureTheory Set
noncomputable section

def edge (a : ℝ) := min (a/2) (1/6)
def eligible (w : Pt) := (5/2)*score (1/3) (edge (a w)) ≤ score (n w) (a w)

private theorem rank_mono {x y d e : ℝ} (hx : 0≤x) (hxy : x≤y) (hd : 0<d) (he : 0<e)
    (rat : x/d≤y/e) : rank x d≤rank y e := by
  have id (u v : ℝ) (hv : 0 < v) : rank u v = u*(u/v)^9999 := by
    unfold rank
    rw [show 10000=9999+1 by decide,pow_succ]
    field_simp
  rw [id _ _ hd,id _ _ he]
  exact mul_le_mul hxy (pow_le_pow_left₀ (div_nonneg hx hd.le) rat _)
    (pow_nonneg (div_nonneg hx hd.le) _) (hx.trans hxy)

theorem score_envelope {m A a : ℝ} (hm : 0≤m) (mh : m≤1/3) (am : 0≤A)
    (simplex : A+m≤1/2) (half : 2*A≤a) :
    score m A ≤ score (1/3) (edge a) := by
  let v := edge a
  have av : 0≤v := le_min (by linarith) (by norm_num)
  have vh : v≤1/6 := min_le_right _ _
  have dm : 0 < 9/16-A := by linarith
  have de : 0 < 9/16-v := by linarith
  have tm : 0 < 1/50+(1/2-A-m) := by linarith
  have te : 0 < 1/50+(1/2-v-1/3) := by linarith
  have ratios :
      m/(9/16-A) ≤ (1/3)/(9/16-v) ∧
      ((7/50)*m)/(1/50+(1/2-A-m)) ≤ ((7/50)*(1/3))/(1/50+(1/2-v-1/3)) := by
    rw [div_le_div_iff₀ dm de,div_le_div_iff₀ tm te]
    by_cases small : A≤v
    · constructor
      · exact mul_le_mul mh (by linarith) de.le (by norm_num)
      · exact mul_le_mul (by linarith) (by linarith) te.le (by norm_num)
    · have vfix : v=1/6 := by
        dsimp [v,edge]; apply min_eq_right
        by_contra! bad
        have : v=a/2 := min_eq_left bad.le
        linarith
      rw [vfix]
      constructor <;> linarith
  unfold score
  exact max_le_max (rank_mono hm mh dm de ratios.1)
    (rank_mono (by positivity) (by linarith) tm te ratios.2)

theorem safe : ZeroTagExtension.safe eligible := by
  intro e m he ep mp hr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := SevenRowGeometry.parameters mp
  exact le_trans (mul_le_mul_of_nonneg_left (score_envelope (by linarith) h₂ h₃ h₄ hr)
    (by norm_num : (0:ℝ)≤5/2)) he

/-- Full area from any family of measurable eligible physical points. -/
theorem eventual_bound {T : Pt → Prop} {θ : ℝ} (meas : MeasurableSet {p | T p})
    (inc : ∀ p, T p → ZeroTagExtension.tile eligible p)
    (hθ : 0<θ) (ht : θ<1) (area : θ≤volume.real {p | T p}) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient θ+ε)*Real.sqrt (Real.logb 2 N)) ≤
        (rothNumberNat N : ℝ) := by
  let M : ℝ := 100000000000000
  have hm : 0≤M := by norm_num [M]
  obtain ⟨B,hb⟩ := ZeroTagExtension.bounded (E:=eligible) hm RefinedOldHeight.old_bounds
  exact PlanarTileIntegerBound.eventual_lower_bound meas
    (fun p hp => ZeroTagExtension.physical_unit (inc p hp))
    (SevenTileHeight.height_measurable RefinedOldHeight.measurable_oldHeight M)
    (fun p hp => hb p (inc p hp))
    (fun x y z hx hy hz => ZeroTagExtension.gain safe hm RefinedOldHeight.old_bounds
      RefinedOldHeight.old_gain (inc x hx) (inc y hy) (inc z hz)) hθ ht area ε he

#print axioms score_envelope
#print axioms eventual_bound
end
end FullZeroTagSheet
