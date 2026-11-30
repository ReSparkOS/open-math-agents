import RidgeChainEndpoints

namespace HorizonRidgeParameters.Data
noncomputable section
variable {f : HorizonRidgeParameters.Data}

def position (f : HorizonRidgeParameters.Data) (x : ℝ) :=
  (x-f.lowerTurn+72*f.e)/(f.upperTurn-x+72*f.e)

theorem turn_factor {x y : ℝ} (xl : f.lowerTurn<x) (yu : y<f.upperTurn)
    (xu : x<f.upperTurn) (advance : (x-f.lowerTurn)*(f.upperTurn-x)+f.e < y-x) :
    (73/72)*f.position x ≤ f.position y := by
  let N (t : ℝ) := t-f.lowerTurn+72*f.e
  let D (t : ℝ) := f.upperTurn-t+72*f.e
  have dx : 0<D x := by dsimp [D]; linarith only [xu,f.epos]
  have dy : 0<D y := by dsimp [D]; linarith only [yu,f.epos]
  have nx : 0<N x := by dsimp [N]; linarith only [xl,f.epos]
  have lt : x<y := by linarith only [advance,mul_pos (sub_pos.mpr xl) (sub_pos.mpr xu),f.epos]
  have ny : N x ≤ N y := by dsimp [N]; linarith only [lt]
  have dd : D y ≤ D x := by dsimp [D]; linarith only [lt]
  change (73/72)*(N x/D x) ≤ N y/D y
  rw [←mul_div_assoc,div_le_div_iff₀ dx dy]
  rcases le_total (x-f.lowerTurn) (f.upperTurn-x) with low|high
  · have step : (73/72)*N x ≤ N y := by
      have room : (1/72:ℝ) ≤ f.upperTurn-x := by linarith only [low,turn_gap (f:=f)]
      dsimp [N]
      nlinarith only [advance,mul_nonneg (sub_nonneg.mpr xl.le) (sub_nonneg.mpr room)]
    exact (mul_le_mul_of_nonneg_right step dy.le).trans (mul_le_mul_of_nonneg_left dd (nx.le.trans ny))
  · have step : (73/72)*D y ≤ D x := by
      have room : (1/72:ℝ) ≤ x-f.lowerTurn := by linarith only [high,turn_gap (f:=f)]
      have scaled : D y ≤ (71/72)*D x := by
        dsimp [D]
        nlinarith only [advance,mul_nonneg (sub_nonneg.mpr room) (sub_nonneg.mpr xu.le)]
      linarith only [scaled,dx]
    calc
      (73/72)*N x*D y = N x*((73/72)*D y) := by ring
      _ ≤ N x*D x := mul_le_mul_of_nonneg_left step nx.le
      _ ≤ N y*D x := mul_le_mul_of_nonneg_right ny dx.le

private theorem position_bounds {x : ℝ} (lo : f.lowerTurn < x) (hi : x < f.upperTurn) :
    72*f.e/(1+72*f.e) ≤ f.position x ∧ f.position x ≤ (1+72*f.e)/(72*f.e) := by
  have width : f.upperTurn-f.lowerTurn ≤ 1 := by
    dsimp [upperTurn,lowerTurn,H,h,V,C]; linarith only [f.Llo,f.ehi]
  have den : 0 < f.upperTurn-x+72*f.e := by linarith only [hi,f.epos]
  have ep := f.epos
  unfold position
  constructor
  · apply div_le_div₀ (by positivity) (by linarith only [lo]) den (by linarith only [width,lo])
  · apply div_le_div₀ (by linarith only [lo,f.epos]) (by linarith only [hi,width])
      (by positivity) (by linarith only [hi])

/-- The number of consecutive turns obeying the geometric transition inequality
is logarithmic in the reciprocal trim. This power-form bound avoids rounding logs. -/
theorem length_certificate (v : ℕ → ℝ) (n : ℕ)
    (inside : ∀ j≤n, f.lowerTurn < v j ∧ v j < f.upperTurn)
    (adv : ∀ j<n, (v j-f.lowerTurn)*(f.upperTurn-v j)+f.e < v (j+1)-v j) :
    (73/72:ℝ)^n*(72*f.e)^2 ≤ (1+72*f.e)^2 := by
  have chain : ∀ i≤n, (73/72:ℝ)^i*f.position (v 0) ≤ f.position (v i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro H
      have hi : i<n := by omega
      have a := inside i hi.le
      have b := inside (i+1) H
      have step := turn_factor a.1 b.2 a.2 (adv i hi)
      calc
        (73/72:ℝ)^(i+1)*f.position (v 0) = (73/72)*((73/72)^i*f.position (v 0)) := by rw [pow_succ]; ring
        _ ≤ (73/72)*f.position (v i) := mul_le_mul_of_nonneg_left (ih hi.le) (by norm_num)
        _ ≤ _ := step
  obtain ⟨a,b⟩ := inside 0 (Nat.zero_le _)
  obtain ⟨c,d⟩ := inside n le_rfl
  have h := ((mul_le_mul_of_nonneg_left (position_bounds a b).1
    (by positivity : 0≤(73/72:ℝ)^n)).trans (chain n le_rfl)).trans (position_bounds c d).2
  have ep := f.epos
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)] at h
  nlinarith only [h]

#print axioms turn_factor
#print axioms length_certificate
end
end HorizonRidgeParameters.Data
