import ShiftedCutGeometry
import PlanarTileIntegerBound

/-! Passage from positive margins at the shifted cut to their limiting
coefficient. Every point in the open limiting tile survives all small trims. -/
namespace ShiftedCutExhaustion
open ShiftedCutGeometry Set MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section

def trim (j : ℕ) : ℝ := (1 / ((j:ℝ)+1))/100

theorem trim_pos (j : ℕ) : 0 < trim j := by unfold trim; positivity

theorem trim_small (j : ℕ) : trim j ≤ 1/100 := by
  have h : 1/((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  unfold trim
  linarith

theorem trim_zero : Tendsto trim atTop (𝓝 0) := by
  change Tendsto (fun j : ℕ => (1/((j:ℝ)+1))/100) atTop (𝓝 0)
  simpa using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const (100:ℝ)

def passes (s : ℝ) (w : Pt) : Prop :=
  (1+s)*(1/4)*(43/96+s-a w) < n w*(43/96+s-a w/2)

def footprint (s : ℝ) (p : Pt) : Prop :=
  P s p ∨ ∃ w i j, Q s (passes s) w i j ∧ p=lift w i j

/-- The limiting physical curved sheet in ordinary coordinates is contained
in the zero-margin footprint used for the exhaustion. -/
theorem sheet_inside {x y : ℝ} (xlo : 29/96<x) (xhi : x<1/2)
    (ylow : 197/192-x-(43/768)/(x-5/96)<y) (yhi : y<1/2) (xyhi : y<173/192-x) :
    footprint 0 (x,y) := by
  have den : 0<x-5/96 := by linarith
  have inv : (197/192-x-y)*(x-5/96)<43/768 :=
    (lt_div_iff₀ den).mp (by linarith)
  have score : (1/4:ℝ)*(43/96-(1-2*x)) <
      (2*x+2*y-149/96)*(43/96-(1-2*x)/2) := by nlinarith only [inv]
  have npos : 0<2*x+2*y-149/96 := by
    by_contra! bad
    have q := mul_nonpos_of_nonpos_of_nonneg bad (show 0≤43/96-(1-2*x)/2 by linarith)
    linarith
  refine Or.inr ⟨(2*x,2*y),0,0,⟨⟨?_,?_,?_⟩,Or.inr (Or.inr ⟨rfl,rfl,?_⟩)⟩,?_⟩
  · change 0<2*x ∧ 2*x<1 ∧ 0<2*y ∧ 2*y<1
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · exact npos
  · change 2*x+2*y-149/96<1/4
    linarith
  · simpa [passes,a,RefinedRowGeometry.a,n] using score
  · ext <;> simp [lift,RefinedRowGeometry.lift]

private theorem old_persists {p : Pt} (h : P 0 p) : ∀ᶠ j in atTop, P (trim j) p := by
  obtain ⟨unit,cut,hs⟩ := h
  rcases hs with h | ⟨x,y,s⟩ | ⟨x,y,s,b⟩
  · exact .of_forall fun _ => ⟨unit,cut,Or.inl h⟩
  · filter_upwards [trim_zero.eventually_lt_const (show 0 < p.1+p.2-221/192 by linarith)] with j hj
    exact ⟨unit,cut,Or.inr (Or.inl ⟨x,y,by linarith⟩)⟩
  · filter_upwards [trim_zero.eventually_lt_const (show 0 < p.1+p.2-221/192 by linarith),
      trim_zero.eventually_lt_const (show 0 < 2*p.1+p.2-3/2 by linarith)] with j hj hj'
    exact ⟨unit,cut,Or.inr (Or.inr ⟨x,y,by linarith,by linarith⟩)⟩

theorem persists {p : Pt} (h : footprint 0 p) : ∀ᶠ j in atTop, footprint (trim j) p := by
  rcases h with ho | ⟨w,i,l,⟨⟨box,low,high⟩,tags⟩,rfl⟩
  · exact (old_persists ho).mono fun _ hj => Or.inl hj
  have strip_live : ∀ᶠ j in atTop, strip (trim j) w :=
    (trim_zero.eventually_lt_const low).mono fun _ hj => ⟨box,hj,high⟩
  rcases tags with hi | hi | ⟨hi,hl,score⟩
  · exact strip_live.mono fun j hs => Or.inr ⟨w,i,l,⟨hs,Or.inl hi⟩,rfl⟩
  · exact strip_live.mono fun j hs => Or.inr ⟨w,i,l,⟨hs,Or.inr (Or.inl hi)⟩,rfl⟩
  · let f := fun s : ℝ => n w*(43/96+s-a w/2) - (1+s)*(1/4)*(43/96+s-a w)
    have cont : Continuous f := by dsimp [f]; fun_prop
    have pos : 0 < f 0 := sub_pos.mpr score
    have stable := (cont.continuousAt.tendsto.comp trim_zero).eventually_const_lt pos
    filter_upwards [strip_live,stable] with j hs hj
    exact Or.inr ⟨w,i,l,⟨hs,Or.inr (Or.inr ⟨hi,hl,sub_pos.mp hj⟩)⟩,rfl⟩

/-- No measurability is needed for this direction of continuity from below. -/
theorem approximate_mass {r : ℝ≥0∞} (hr : r < volume {p | footprint 0 p}) :
    ∃ j, r < volume {p | footprint (trim j) p} := by
  let tail := fun k : ℕ => {p : Pt | ∀ j ≥ k, footprint (trim j) p}
  have mono : Monotone tail := fun _ _ h _ hp j hj => hp j (h.trans hj)
  have cover : {p | footprint 0 p} ⊆ ⋃ k, tail k := by
    intro p hp
    obtain ⟨k,hk⟩ := eventually_atTop.1 (persists hp)
    exact mem_iUnion.2 ⟨k,hk⟩
  have upper := hr.trans_le (measure_mono cover)
  rw [mono.measure_iUnion] at upper
  obtain ⟨k,hk⟩ := lt_iSup_iff.mp upper
  exact ⟨k,hk.trans_le (measure_mono fun p hp => hp k le_rfl)⟩

theorem finite_mass (s : ℝ) :
    volume {p | footprint s p} ≠ ⊤ := by
  have box : {p | footprint s p} ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
    intro p hp
    have inside : unitOpen p := by
      rcases hp with ho | ⟨w,i,j,h,rfl⟩
      · exact ho.1
      · exact Q_lift_unit h
    exact ⟨⟨inside.1.le,inside.2.1.le⟩,⟨inside.2.2.1.le,inside.2.2.2.le⟩⟩
  exact ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne (measure_mono box)

/-- Lower bounds with exponents arbitrarily close to a limiting tile
density give the corresponding exponent with every positive error. -/
theorem integer_limit {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (area : ENNReal.ofReal θ ≤ volume {p | footprint 0 p})
    (finite : ∀ j (r : ℝ), 0<r → r<1 → r ≤ volume.real {p | footprint (trim j) p} →
      ∀ e : ℝ, 0<e → ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^
        (-(SevenCoefficient.coefficient r+e)*Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ))
    (ε : ℝ) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^
      (-(SevenCoefficient.coefficient θ+ε)*Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  have converge : Tendsto (fun j => θ-trim j) atTop (𝓝 θ) := by
    simpa using tendsto_const_nhds.sub trim_zero
  have cont : ContinuousAt SevenCoefficient.coefficient θ := by
    unfold SevenCoefficient.coefficient Real.logb
    fun_prop (disch := positivity)
  have near := (cont.tendsto.comp converge).eventually_lt_const (show
    SevenCoefficient.coefficient θ < SevenCoefficient.coefficient θ+ε by linarith)
  obtain ⟨j,hj,hpos⟩ := (near.and (converge.eventually_const_lt hθ)).exists
  let r := θ-trim j
  have hlow : r < θ := sub_lt_self _ (trim_pos j)
  obtain ⟨k,hk⟩ := approximate_mass (((ENNReal.ofReal_lt_ofReal_iff hθ).2 hlow).trans_le area)
  have m := ENNReal.toReal_mono (finite_mass (trim k)) hk.le
  rw [ENNReal.toReal_ofReal hpos.le] at m
  have gap : 0 < SevenCoefficient.coefficient θ+ε-SevenCoefficient.coefficient r :=
    sub_pos.mpr hj
  have total : SevenCoefficient.coefficient r +
      (SevenCoefficient.coefficient θ+ε-SevenCoefficient.coefficient r) =
      SevenCoefficient.coefficient θ+ε := by ring
  simpa only [total] using finite k r hpos (hlow.trans hθ1) m _ gap

end
#print axioms persists
#print axioms approximate_mass
#print axioms integer_limit
end ShiftedCutExhaustion
